"""
Flag-and-poll signal helpers extending ``rpython.rlib.rsignal``.

RPython signal handlers cannot safely allocate or acquire the GIL, so
signaling a running loop uses ``pypysig_setflag`` + ``pypysig_poll``: the C
handler only sets a flag, and normal code polls it at safe boundaries.

:data:`STATUS_SIGNAL` selects the platform's conventional on-demand status
signal: ``SIGINFO`` on macOS/BSD (sent by Ctrl-T) and ``SIGUSR1`` on Linux.
"""

from __future__ import absolute_import

from rpython.rlib import rsignal as _rsignal


# Both names are auto-imported from the host `signal` module by
# `rsignal.setup()`, so this resolves to a constant at translation time.
if hasattr(_rsignal, "SIGINFO"):
    STATUS_SIGNAL = _rsignal.SIGINFO
elif hasattr(_rsignal, "SIGUSR1"):
    STATUS_SIGNAL = _rsignal.SIGUSR1
else:
    STATUS_SIGNAL = -1


class _PendingSignals(object):
    """Buffered pending signals drained from ``pypysig_poll``.

    Stored on a prebuilt instance because RPython forbids mutating module
    globals. Buffering prevents polling one signal from silently discarding
    another pending signal flag.
    """

    _attrs_ = ['fired']

    def __init__(self):
        self.fired = {}


_pending = _PendingSignals()


def install_flag(signum=STATUS_SIGNAL):
    """
    Install a flag-setting signal handler for ``signum``.

    Idempotent (``pypysig_setflag`` overwrites any prior handler for the
    same signum). No-op when ``signum < 0``.
    """
    if signum >= 0:
        _rsignal.pypysig_setflag(signum)


def poll_flag(signum=STATUS_SIGNAL):
    """
    Drain pending signals into the internal pending buffer and return ``True``
    if ``signum`` fired (clearing ``signum`` without discarding other signals).
    """
    if signum < 0:
        return False
    fired = _pending.fired
    while True:
        sig = _rsignal.pypysig_poll()
        if sig == -1:
            break
        fired[sig] = True
    if fired and signum in fired:
        del fired[signum]
        return True
    return False
