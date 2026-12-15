#!/bin/sh
# Install the desk's IB Gateway units and helpers on this host, as root: sudo sh install.sh
# It writes the units, the two helpers, and IBC's configuration only where none exists (the
# existing one holds the login). It enables the units and starts and restarts nothing: every
# gateway start is a full login that needs Owen's SMS code, so a start is a decision, made by
# hand (sudo systemctl start semarb-ibgateway, then sudo semarb-ib-code NNNNNN).
# IB Gateway 10.53 is installed at /opt/ibgateway/ibgateway (Jts/ibgateway/1053 links to it) and
# IBC 3.24.2 at /opt/ibc, both owned by the ibgateway user; see README.md for installing them.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
[ "$(id -u)" = 0 ] || { echo "run as root: sudo sh $0" >&2; exit 1; }
id ibgateway >/dev/null 2>&1 || { echo "no ibgateway user: install the gateway first (README.md)" >&2; exit 1; }
# capture dials the gateway at 127.0.0.1:4001 itself (sources.json's broker gateway), so the
# socat forwarder it once dialed through is retired wherever it is still installed.
if [ -e /etc/systemd/system/semarb-ibgateway-socket.service ]; then
    systemctl disable --now semarb-ibgateway-socket || true
    rm -rf /etc/systemd/system/semarb-ibgateway-socket.service /etc/systemd/system/semarb-ibgateway-socket.service.d
fi
for unit in semarb-ibgateway-display semarb-ibgateway; do
    install -m 0644 "$here/$unit.service" "/etc/systemd/system/$unit.service"
    # OOMScoreAdjust is in the unit itself now; the drop-in that carried it goes.
    rm -f "/etc/systemd/system/$unit.service.d/oom.conf"
done
install -m 0755 "$here/semarb-ib-login" /usr/local/sbin/semarb-ib-login
install -m 0755 "$here/semarb-ib-code" /usr/local/sbin/semarb-ib-code
install -d -m 0755 /etc/semarb/ibc
if [ ! -e /etc/semarb/ibc/config.ini ]; then
    install -m 0600 -o ibgateway -g ibgateway "$here/ibc-config.ini.template" /etc/semarb/ibc/config.ini
    echo "wrote /etc/semarb/ibc/config.ini from the template: set the login with sudo semarb-ib-login"
fi
systemctl daemon-reload
# The display has no [Install]: the gateway pulls it in (Requires=).
systemctl enable semarb-ibgateway
for unit in semarb-ibgateway-display semarb-ibgateway; do
    echo "$unit: $(systemctl is-active "$unit") (OOMScoreAdjust $(systemctl show -p OOMScoreAdjust --value "$unit"))"
done
