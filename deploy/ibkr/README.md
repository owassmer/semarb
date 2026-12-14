# The desk's IB Gateway

IBKR's session for the desk runs on the desk host itself (probe-2), not on anyone's machine: IB
Gateway 10.53, logged in by IBC 3.24.2, with its API on 127.0.0.1:4001. capture's brokerage worker
dials it and redials by itself after any drop, so nothing here needs a capture restart.

## What runs

| Unit | What it is |
|---|---|
| `semarb-ibgateway-display` | Xvfb on `:41`, the gateway's screen (no window manager) |
| `semarb-ibgateway` | IBC starting IB Gateway as the `ibgateway` user; live mode; API port 4001 |
| `semarb-ibgateway-socket` | socat from the unix socket capture's `sources.json` names to 127.0.0.1:4001; it goes once `sources.json` names `127.0.0.1:4001` |

All three are at `OOMScoreAdjust=-900`, so the kernel takes every process the desk can restart
before them, and the host plan (`deploy/hosts/ashburn.json`, applied by `release.py`) gives them
CPUs 6,14. `semarb-ibgateway` has `Restart=no`: every start outside the gateway's own daily
restart (11:45 PM New York, which needs no code) is a full login, and a login that fails must not
text codes to Owen's phone in a loop. These units are not part of a release (`trees` ships
`deploy/systemd` only), so no release ever restarts the gateway.

IBC's configuration is `/etc/semarb/ibc/config.ini` (0600, owner `ibgateway`); this directory's
`ibc-config.ini.template` is the same file without the login. The settings that matter:
`ExistingSessionDetectedAction=primary` (this login takes the session over from any other),
`ReadOnlyApi=no`, `ReloginAfterSecondFactorAuthenticationTimeout=no` and `--on2fatimeout=exit`
(a code nobody enters ends the attempt instead of texting another).

## The second factor

Owen's IBKR second factor is SMS, which IBC cannot read, so every full login needs his code typed
in. Full logins happen after a reboot, a gateway crash, a login to the same IBKR user elsewhere,
and the weekly re-authentication after IBKR's Sunday 01:00 ET reset. When one happens:

1. IBKR texts Owen a code (IBC has already entered the username and password).
2. Owen sends the code to whoever is on the desk.
3. `sudo semarb-ib-code NNNNNN` on the desk host types it into the gateway's dialog and waits for
   IBC to report the login complete. It refuses, typing nothing, if no code dialog is open or if
   the dialog is not the size it was measured on.

A code expires about 3 minutes after IBKR sends it. If it expires, the gateway exits; start it
again with `sudo systemctl start semarb-ibgateway`, which sends a new code. If Owen moves the
second factor to IBKR Mobile (IB Key), IBC completes the login itself and he only approves it on
the phone, and none of this is needed.

## Install on a new host

1. Install the gateway as the `ibgateway` user (home `/opt/ibgateway`): IB Gateway 10.53 (stable,
   Linux x64 standalone installer, unattended, into `/opt/ibgateway/ibgateway`, with
   `/opt/ibgateway/Jts/ibgateway/1053` linked to it) and IBC 3.24.2 (`IBCLinux-3.24.2.zip` from
   IbcAlpha/IBC's releases, checksum checked, into `/opt/ibc`). Packages: `xvfb`, `xdotool`,
   `socat`, `x11-apps` (xwd) and `imagemagick` (to read the screen when something needs looking at).
2. `sudo sh deploy/ibkr/install.sh` writes the units, the helpers and the configuration, enables
   the units and starts nothing.
3. `sudo semarb-ib-login` writes the login into IBC's configuration, prompting with echo off.
4. At a time the integrator picks: `sudo systemctl start semarb-ibgateway`, then
   `sudo semarb-ib-code NNNNNN` when the code arrives.

To see the gateway's screen: `sudo -u ibgateway env DISPLAY=:41 xwd -root -silent | convert xwd:- png:- > shot.png`.
