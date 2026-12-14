#!/bin/sh
# First contact on one pool, by hand, through the capture that writes TAPE (its order socket is
# TAPE/submissions; order_send takes the tape directory and nothing else locates it).
#
#   first_contact.sh TAPE ORIGIN REGISTRY CODE REST ASK MILLIS
#
# Two orders, one lot each, a buy of CODE (the listing as its venue declares it, REGISTRY CODE):
#   1. a resting buy at REST, a price below the best bid, then its cancel: admission, the wire,
#      the venue's acknowledgement, the cancel and the reconciliation of an order that never
#      filled;
#   2. a marketable buy at ASK, the best ask, immediate or cancel: the first fill, its fee against
#      the declared terms, and its postings.
# MILLIS is how long from now each order may still be sent. Read REST and ASK from the tape at
# send time with `quotes TAPE BLOBS ORIGIN`: nothing here assumes a price.
#
# Every reply is printed as capture gives it. An order capture refuses is not sent; the reply
# names the refusal, and the reading it was refused on is on the tape.
set -eu
[ "$#" -eq 7 ] || { echo "usage: first_contact.sh TAPE ORIGIN REGISTRY CODE REST ASK MILLIS" >&2; exit 2; }
TAPE=$1 ORIGIN=$2 REGISTRY=$3 CODE=$4 REST=$5 ASK=$6 MILLIS=$7
SEND=${ORDER_SEND:-/opt/semarb/current/order_send}
ID=$(date -u +%Y%m%dT%H%M%SZ)

echo "1. resting buy of $CODE at $REST (client id fc-rest-$ID)"
"$SEND" "$TAPE" enter "$ORIGIN" "$REGISTRY" "$CODE" buy-long 1 "$REST" "fc-rest-$ID" "$MILLIS"
echo "   its cancel (client id fc-cancel-$ID)"
"$SEND" "$TAPE" cancel "$ORIGIN" "fc-rest-$ID" "fc-cancel-$ID" "$MILLIS"

echo "2. marketable buy of $CODE at $ASK, immediate or cancel (client id fc-take-$ID)"
"$SEND" "$TAPE" enter "$ORIGIN" "$REGISTRY" "$CODE" buy-long 1 "$ASK" "fc-take-$ID" "$MILLIS" immediate
