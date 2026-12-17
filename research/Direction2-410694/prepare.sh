#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
dest=${1:?Provide a new absolute checkout path}
[[ $dest == /* && ! -e $dest ]]
sha256sum -c source.sha256
sha256sum -c archive.sha256
git clone --no-checkout https://github.com/anotb/collatz-density-local.git "$dest"
git -C "$dest" checkout --detach 11411b546e6fe269463730e0ff381ae435297b89
cp -r src/. "$dest/"
tar xzf D2-410694-generated.tar.gz -C "$dest"
(cd "$dest"; sha256sum --quiet -c -) <generated.sha256
cat >>"$dest/lakefile.toml" <<'TOML'

[[lean_lib]]
name = "Direction2"
globs = ["Direction2.+"]

[[lean_lib]]
name = "Solution410694"

[[lean_lib]]
name = "Audit410694"
TOML
echo "Prepared $dest. No compilation started."
