set -eu
cd "$(dirname "$0")"
p=$PWD
cd ../CollatzSections
lp=$(lake env printenv LEAN_PATH)
d=$(mktemp -d)
LEAN_PATH="$lp:$d" lean -R "$p" -o "$d/LogBridge.olean" "$p/LogBridge.lean"
LEAN_PATH="$lp:$d" lean -R "$p" "$p/Endpoint.lean"
