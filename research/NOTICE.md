# Source provenance and review boundaries

The analytical development comes from [Axiom Math](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) under the [Apache License 2.0](CollatzSections/LICENSE). Original author headers identify the upstream work. The changes listed below belong to the fork. See the [R70 attribution](CollatzSections/NOTICE.md) for adaptations and AI assistance.

## Review the changes in four parts

The [review-r70 branch](https://github.com/aaddbda/collatz-explicit-density-e146/tree/review-r70) starts at 7dbce04. Both 71814ee and f7f06cf resolve to Git tree `c2024bf728784716c0e238c8298a9b3f8388a8ca`, verified with `git rev-parse 71814ee^{tree} f7f06cf^{tree}` in a clone containing both commits. The main branch preserves the original snapshot. The first group keeps the pinned analytical sources available offline. Reviewers can skip it after verifying the hashes.

| Commit | Files | Scope |
|---|---:|---|
| [e1f2424](https://github.com/aaddbda/collatz-explicit-density-e146/commit/e1f2424e0aa7425b1f08f0feb1ae69d30bda183b) | 1049 | Archive the unmodified Axiom Math inputs at c2e1f71 |
| [f44bfce](https://github.com/aaddbda/collatz-explicit-density-e146/commit/f44bfce95ba18be59d0b6edc9330f1d25cf1974d) | 24 | Add the inverse path proofs, statements and project metadata |
| [ef85a8a](https://github.com/aaddbda/collatz-explicit-density-e146/commit/ef85a8a9f1cf8f12b1cf163ad88bd543db4d423b) | 2 | Add the inverse sections manuscript and PDF |
| [71814ee](https://github.com/aaddbda/collatz-explicit-density-e146/commit/71814eebe973bf870f2ec6e6da77110cef126094) | 27 | Add reproduction scripts, comparison logs and proof guide |

## Reproduce the manifest

The [manifest](manifest.tsv) gives Git blob IDs for all 1,102 archived R70 paths and every E135 change relative to c2e1f71. The 1,049 upstream inputs match in both content and file mode. The 53 review paths include adapted and new work. From the paper repository root, with a clone of the proof fork at $FORK, run

```bash
python3 research/manifest.py "$FORK" | diff -u research/manifest.tsv -
bash research/CollatzSections/scripts/check-base.sh "$FORK"
git diff --exit-code f7f06cf 71814ee
```

Fetch the review branch first if the last commit is absent. Subsequent review documents live outside CollatzSections to preserve its checksums.

## E135 files changed by the fork

Relative to c2e1f71, e135-v1 has 81 modified and 8 added paths across the project. Within CollatzPosDens/ there are 78 modified and 2 added files. Each link opens the exact review version. See the [aggregate diff](https://github.com/aaddbda/CollatzPositiveDensity/compare/c2e1f71...e135-v1) for the changes themselves.

| Status | File |
|---|---|
| added | [Challenge/E135.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/Challenge/E135.lean) |
| added | [Challenge/E136.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/Challenge/E136.lean) |
| modified | [CollatzPosDens.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens.lean) |
| modified | [CollatzPosDens/Case3/C3CrossingTransfer.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3CrossingTransfer.lean) |
| modified | [CollatzPosDens/Case3/C3EntryLarge.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3EntryLarge.lean) |
| modified | [CollatzPosDens/Case3/C3EstarMass.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3EstarMass.lean) |
| modified | [CollatzPosDens/Case3/C3FutureMass.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3FutureMass.lean) |
| added | [CollatzPosDens/Case3/C3H17BridgeValues.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3H17BridgeValues.lean) |
| modified | [CollatzPosDens/Case3/C3H17CrossingCost.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3H17CrossingCost.lean) |
| modified | [CollatzPosDens/Case3/C3H17RowCost.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3H17RowCost.lean) |
| modified | [CollatzPosDens/Case3/C3H17TableBound.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3H17TableBound.lean) |
| modified | [CollatzPosDens/Case3/C3NeartopPaid.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3NeartopPaid.lean) |
| modified | [CollatzPosDens/Case3/C3StageDiscount.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3StageDiscount.lean) |
| modified | [CollatzPosDens/Case3/C3StageHold.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3StageHold.lean) |
| modified | [CollatzPosDens/Case3/C3StageMassBound.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3StageMassBound.lean) |
| modified | [CollatzPosDens/Case3/C3StageTimesB.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3StageTimesB.lean) |
| modified | [CollatzPosDens/Case3/C3StageTrace.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3StageTrace.lean) |
| added | [CollatzPosDens/Case3/C3WhiteBridge.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Case3/C3WhiteBridge.lean) |
| modified | [CollatzPosDens/Definitions.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Definitions.lean) |
| modified | [CollatzPosDens/FirstCrossing/FcCapSumProp.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/FirstCrossing/FcCapSumProp.lean) |
| modified | [CollatzPosDens/FirstCrossing/LevelLateLower.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/FirstCrossing/LevelLateLower.lean) |
| modified | [CollatzPosDens/Main/EndpointJoint.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Main/EndpointJoint.lean) |
| modified | [CollatzPosDens/Main/EndpointNotThreeDvd.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Main/EndpointNotThreeDvd.lean) |
| modified | [CollatzPosDens/Main/EndpointTower.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Main/EndpointTower.lean) |
| modified | [CollatzPosDens/Main/Main.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Main/Main.lean) |
| modified | [CollatzPosDens/Main/MainJoint.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Main/MainJoint.lean) |
| modified | [CollatzPosDens/Mixing/MxProfilePower.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Mixing/MxProfilePower.lean) |
| modified | [CollatzPosDens/Recipe/Nstar.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/Nstar.lean) |
| modified | [CollatzPosDens/Recipe/NstarGate.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/NstarGate.lean) |
| modified | [CollatzPosDens/Recipe/NstarTail.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/NstarTail.lean) |
| modified | [CollatzPosDens/Recipe/PhBootPowerLower.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhBootPowerLower.lean) |
| modified | [CollatzPosDens/Recipe/PhBootUUpper.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhBootUUpper.lean) |
| modified | [CollatzPosDens/Recipe/PhBootVUpper.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhBootVUpper.lean) |
| modified | [CollatzPosDens/Recipe/PhEjGeometric.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhEjGeometric.lean) |
| modified | [CollatzPosDens/Recipe/PhEjSplit.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhEjSplit.lean) |
| modified | [CollatzPosDens/Recipe/PhEndpointDensityLe.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhEndpointDensityLe.lean) |
| modified | [CollatzPosDens/Recipe/PhH0Large.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhH0Large.lean) |
| modified | [CollatzPosDens/Recipe/PhHhist.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhHhist.lean) |
| modified | [CollatzPosDens/Recipe/PhQstarPower.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhQstarPower.lean) |
| modified | [CollatzPosDens/Recipe/PhQstarValue.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhQstarValue.lean) |
| modified | [CollatzPosDens/Recipe/PhTailMainRatio.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhTailMainRatio.lean) |
| modified | [CollatzPosDens/Recipe/PhTailMainStart.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhTailMainStart.lean) |
| modified | [CollatzPosDens/Recipe/TowerConstant.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/TowerConstant.lean) |
| modified | [CollatzPosDens/Recipe/TowerExp.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/TowerExp.lean) |
| modified | [CollatzPosDens/Seed/HistogramBound.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Seed/HistogramBound.lean) |
| modified | [CollatzPosDens/Seed/PairingSharp.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Seed/PairingSharp.lean) |
| modified | [CollatzPosDens/Seed/S05HistFiberBound.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Seed/S05HistFiberBound.lean) |
| modified | [CollatzPosDens/Seed/S05WidthSumBound.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Seed/S05WidthSumBound.lean) |
| modified | [CollatzPosDens/Terminal/LengthRemoved.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Terminal/LengthRemoved.lean) |
| modified | [CollatzPosDens/Terminal/Overlap.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Terminal/Overlap.lean) |
| modified | [CollatzPosDens/Terminal/S06UnfilteredError.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Terminal/S06UnfilteredError.lean) |
| modified | [CollatzPosDens/Terminal/ShiftCount.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Terminal/ShiftCount.lean) |
| modified | [CollatzPosDens/Transfer/S02Aexp.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02Aexp.lean) |
| modified | [CollatzPosDens/Transfer/S02AiPos.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02AiPos.lean) |
| modified | [CollatzPosDens/Transfer/S02Amix.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02Amix.lean) |
| modified | [CollatzPosDens/Transfer/S02BudgetPlus.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02BudgetPlus.lean) |
| modified | [CollatzPosDens/Transfer/S02Cont.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02Cont.lean) |
| modified | [CollatzPosDens/Transfer/S02ContLem.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02ContLem.lean) |
| modified | [CollatzPosDens/Transfer/S02DFHead.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02DFHead.lean) |
| modified | [CollatzPosDens/Transfer/S02Dsc.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02Dsc.lean) |
| modified | [CollatzPosDens/Transfer/S02DstarEq.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02DstarEq.lean) |
| modified | [CollatzPosDens/Transfer/S02EpieceValue.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02EpieceValue.lean) |
| modified | [CollatzPosDens/Transfer/S02Eta.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02Eta.lean) |
| modified | [CollatzPosDens/Transfer/S02FarS.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02FarS.lean) |
| modified | [CollatzPosDens/Transfer/S02HSchedule.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02HSchedule.lean) |
| modified | [CollatzPosDens/Transfer/S02K.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02K.lean) |
| modified | [CollatzPosDens/Transfer/S02KLower.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02KLower.lean) |
| modified | [CollatzPosDens/Transfer/S02Log2Bstar.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02Log2Bstar.lean) |
| modified | [CollatzPosDens/Transfer/S02OmegaFar.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02OmegaFar.lean) |
| modified | [CollatzPosDens/Transfer/S02PBits.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02PBits.lean) |
| modified | [CollatzPosDens/Transfer/S02PW.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02PW.lean) |
| modified | [CollatzPosDens/Transfer/S02PiAd.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02PiAd.lean) |
| modified | [CollatzPosDens/Transfer/S02PiAdPlus.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02PiAdPlus.lean) |
| modified | [CollatzPosDens/Transfer/S02ROmega.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02ROmega.lean) |
| modified | [CollatzPosDens/Transfer/S02ROmegaValue.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02ROmegaValue.lean) |
| modified | [CollatzPosDens/Transfer/S02S.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02S.lean) |
| modified | [CollatzPosDens/Transfer/S02SMono.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02SMono.lean) |
| modified | [CollatzPosDens/Transfer/S02ScheduleValues.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02ScheduleValues.lean) |
| modified | [CollatzPosDens/Transfer/S02Split.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02Split.lean) |
| modified | [CollatzPosDens/Transfer/S02StageRate.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02StageRate.lean) |
| modified | [CollatzPosDens/Transfer/S02VLower.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02VLower.lean) |
| modified | [CollatzPosDens/Transfer/S02WidthGate.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02WidthGate.lean) |
| modified | [CollatzPosDens/Transfer/S02Xwc.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Transfer/S02Xwc.lean) |
| added | [Comparator/comparator_e135.json](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/Comparator/comparator_e135.json) |
| added | [Comparator/comparator_e136.json](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/Comparator/comparator_e136.json) |
| modified | [README.md](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/README.md) |
| added | [Solution/E135.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/Solution/E135.lean) |
| added | [Solution/E136.lean](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/Solution/E136.lean) |
| modified | [formalization.yaml](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/formalization.yaml) |
