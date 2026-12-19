# R130 solution replay · 18 December 2026

Nanoda accepted the complete Solution130 export in 6 h 50 min 59 s with 38 workers. The wrapper recorded exit code 0 and printed VERIFIED after checking both the input and the executable before and after replay. In the original log, 成功 means the SHA-256 check succeeded.

- [Execution log](R130.log) and [exit code](R130.exit)
- [Export audit](export-summary.txt), [export hashes](proof.sha256) and [checker hash](tool.sha)
- [Axiom report](Solution130.log) and [frozen source manifest](../../SOURCE-SHA256)

The file `commit` identifies the RC2 source revision. RC3 preserves the proof inputs. The archived configuration replaces the server path with a relative filename for portability. No other setting changed. The wrapper uses the same directory for the linked input and checker. The wrapper's VERIFIED line records its exit and hash checks.

For an exact replay, copy the files here to a fresh directory, add matching `nanoda_bin` and `Solution130.ndjson`, and move the archived R130.exit and R130.log aside. Run `bash go.serial.sh R130 1-19,21-39` on a host with that CPU set or substitute an available CPU list. The original run reached 60,689,696 KiB peak RSS. See [VERIFY.md](../../VERIFY.md) for regeneration. RC4 supplies the [exports and tool provenance](../../EXPORTS.md) separately.

The Challenge hash identifies the companion export. Nanoda read only Solution130. A successful Lean comparator run matching all three statements remains unconfirmed. The run gives no independent replay result for separate upstream patches.
