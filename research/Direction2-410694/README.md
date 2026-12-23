# Direction2 · An explicit two-clock count at exponent 410694

**RC2 research prerelease, updated 23 December 2026. Linux Nanoda and Windows Lean (`leanchecker`) accepted the full export on separate hosts. Clean third-party rebuild remains untested.**

[Statement](src/Solution410694.lean) · [Audit](src/Audit410694.lean) · [Generated Lean sources](https://github.com/aaddbda/collatz-explicit-density-e146/releases/download/d2-410694-rc2/D2-410694-generated.tar.gz)

For each natural number N the proposed bound counts at least ⌊N / 2^410694⌋ odd starts n strictly between N/3 and N reaching 1 within **both** ⌊10.42818 ln n⌋ ordinary steps and ⌊3.47606 ln n⌋ accelerated steps. The same starts meet both deadlines. The conclusion is a counting bound and leaves the full Collatz conjecture open.

The exponent decreases by 4112 relative to [Banthia's pinned 414806 source](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89). The [upstream overview](https://github.com/anotb/collatz-density) also reports a calculation at 180300 pending Lean verification. We make no priority or record claim. [R130](../FirstEntries/) concerns prescribed targets and first entries.

## Review path

1. [SIMD checker](src/Direction2/SimdK2Core.lean) and [soundness](src/Direction2/SimdK2Sound.lean) use K = 2, T = 3, g = 113/125 and H ratio 58. The certificate is supplied as Lean data. Reviewers can skip GPU search.
2. Nine generated data modules feed 81 check modules of 243 strips each. [FullProof](src/Direction2/FullProof.lean) combines them into Direction2.Full.principal. The [bridge](src/Level/Count/Tree/Direction2Bridge.lean) supplies the upstream capacity bound.
3. Inspect [profile](src/Level/Count/Transform/RelaxProfile410694.lean), [finish](src/Level/Count/Main/FinishGain410694.lean), [all sizes](src/Level/Count/AllSizes410694.lean) and the final statement. This overlay adapts Rahil Banthia's proof using work by Kenny Lau and Axiom Math. See [upstream notices](NOTICE). AI tools assisted development and packaging.

## Evidence and limits

The [81 shard logs](evidence/shards.log) record successful compilation with cached dependencies. [FullProof](evidence/FullProof.log) and [four axiom queries](evidence/Audit410694.log) report only subsets of propext, Classical.choice and Quot.sound. The [export audit](evidence/audit.log) compares two theorem types and three selected definitions. The [separate specification](spec/Challenge410694.lean) uses placeholder proofs. It is excluded from the solution build. A digest comparison alone cannot verify the full dependency closure.

On 19 December 2026 Nanoda accepted the full solution export in 17 h 17 min 59 s with 38 workers. The [log](evidence/nanoda/D2.log) records successful input and executable checks before and after replay. The [exit code](evidence/nanoda/D2.exit) is zero. The [configuration](evidence/nanoda/D2.json) uses a relative input path here for portability. Check the records with `(cd evidence/nanoda && sha256sum -c SHA256SUMS)`. This run did not compare the challenge or establish Lean kernel acceptance. No full Leck acceptance is claimed in this snapshot.

On 22–23 December 2026 Windows Lean `4.35.0-rc2` (`leanchecker.exe`, SHA-256 `344dbe9cc1c826e2a5a58e1337bb51079cdc6317931cffcc8579e8560815de85`, matching [windows.sha256](../FirstEntries/evidence/split/windows.sha256)) accepted the same `Solution410694.ndjson` export in `77,350.734 s` (`21 h 29 min 11 s`; peak RAM `5.959 GiB`, `kernel.exit = 0`) on an Intel Core i9-14900K host (`127.77 GiB` RAM). See the [receipt summary](evidence/leanchecker/SUMMARY.txt), [kernel log](evidence/leanchecker/kernel.log), [metrics](evidence/leanchecker/metrics.json), [statement and axiom audit](evidence/leanchecker/statement_audit.log), and [checksums](evidence/leanchecker/SHA256SUMS). The structural audit verified only `[propext, Quot.sound, Classical.choice]` and identical alpha-equivalent type DAG hashes against `Challenge410694.ndjson` for both `CollatzLocal.localized_positive_density_410694` and `CollatzLocal.Narrow.FinishGain410694.denominator_410694`. Tool and NDJSON SHA-256 digests passed before and after replay. No full Leck acceptance is claimed in this snapshot, and a clean third-party rebuild remains untested. Repository evidence checks do not establish this theorem.

## Check the RC2 downloads

Download all [release assets](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/d2-410694-rc2) into a new directory. Run these integrity checks in Bash with Zstandard installed.

```bash
set -e
sha256sum -c SHA256SUMS
zstd -d *.ndjson.zst
sha256sum -c proof.sha256
```

For a separate expensive replay, compare the SHA-256 of the Linux executable with tool.sha, then run `nanoda_bin D2.json` from that directory. D2.json selects 38 workers. The recorded peak RSS was about 68 GiB. The [source reference](evidence/nanoda/commit) identifies the RC1 overlay preserved in RC2. The Banthia tree is `1abfd410e8e794e02c829166249d39a7a6fca525`. Both projects use the same [Lean toolchain and Nanoda 0.4.17 build pin](../FirstEntries/EXPORTS.md#provenance). See the [export summary](evidence/nanoda/export-summary.txt).

## Reconstruct on a separate verification host

From this directory, download the linked release asset and run the following in a clean environment with Git, GNU tar, sha256sum and Elan. The prepared tree uses Lean 4.35.0-rc2. The [assembly test](evidence/prepare.log) fetched the pinned tree and checked 90 generated modules in 14.42 seconds. Full compilation from this checkout remains untested.

~~~bash
bash prepare.sh "$HOME/d2-410694-review"
cd "$HOME/d2-410694-review"
lake exe cache get
lake build Solution410694 Audit410694
~~~

Run leanexport inside the Lake environment (use the command below for a stock installation). Verify the theorem statement separately against the specification. Record tool versions, actual export hashes, axiom dependencies and complete exit logs. Replays can be expensive.

~~~bash
lake env leanexport Solution410694 -- CollatzLocal.localized_positive_density_410694 CollatzLocal.Narrow.FinishGain410694.denominator_410694 > Solution410694.ndjson
leanchecker --from-export Solution410694.ndjson
leck-kernel --jobs 12 --stats Solution410694.ndjson
~~~

Reference SHA256 fingerprints for the archived run (RC2 includes both exports):

~~~text
1386499163a7a64d7096d5e3bdfebbda2bdf8b91a690c008333f8a75b6ba525c  Solution410694.ndjson
3aa57a02a1ce5f3123186f2cab8053abfc3f5493ffe96db0001e9ebae3178898  Challenge410694.ndjson
45976b121761fe029ceb93c952dc0bc0982f47ee9ff840109b24a4a1391aa2ba  m16_k2_t3_09040_codes.bin
~~~
