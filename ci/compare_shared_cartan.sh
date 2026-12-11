#!/bin/sh
# Run the shared E8 basis comparison against a gororoba-open checkout.
set -eu
PYTHON=${PYTHON:-python3}
: "${GOROROBA_OPEN:?set GOROROBA_OPEN to the gororoba-open checkout}"
exec opam exec --switch=rocq-9.3 -- "$PYTHON" -I -B "$(dirname "$0")/compare_shared_cartan.py"
