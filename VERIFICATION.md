# What the checks establish

Start with the [numbered index](lean/INDEX.md), [theorem correspondence](lean/THEOREM_MAPPING.md) and [definition correspondence](lean/DEFINITION_MAPPING.md). REV3 in source comments identifies the mathematical text accompanying this project. Types can be read directly in [the recorded statements](lean/verification/statements.txt). The 28 numbered results are the unit of comparison. This excludes, for example, the optional Appendix E argument, unnumbered variants, prose, priority claims and independent certification of the translation itself.

## Prior checks on the fixed proof sources

* The implementation review classified 28/28 as FULL. A separate AI technical review compared all 28 with the manuscript and returned **PASS WITH MINOR ISSUES**. It rebuilt the project from source without project build artifacts, using cached dependencies. All six recorded verification outputs matched byte for byte. Its independent check of all nine Git dependencies, including nonignored untracked files, found no changes.
* There are 193 library modules under `CoveringTheory/`, plus the aggregate and regression modules. The 1,414 explicit declarations comprise 1,006 library theorems, 302 definitions, eight abbreviations, 97 test theorems and one test helper. The regression module also has 15 runtime guards. The API probe has 175 checks. A printed test list is meaningful only after successful compilation.
* [Axiom reports](lean/verification/axioms.txt) and the separate logical dependency traversal found only subsets of `propext`, `Classical.choice` and `Quot.sound`. There is no dependence on `sorry`, `admit`, `native_decide` or custom mathematical axioms. The [selected project dependency report](lean/verification/dependencies.txt) covers 2.3, 3.1, 4.1 and 5.1. It has a narrower scope than the separate traversal.
* [Inspect.lean](lean/Inspect.lean) enumerated 4,360 entries with 4,344 distinct names. The extra encounters were duplicate generated equations. The compiler generated 585 unsafe `axiomInfo` entries, 1,566 unsafe definitions and three partial recursors for `words`, `ratProject` and `ratListDim`. These were enumerated and excluded from logical replay. The walk from **all safe, nonpartial project declarations**, through types and bodies including imports, reached 42,944 names. No unsafe or partial record was reachable. A raw count of axiom records would include compiler support code.
* Using the same Lean kernel, `Lean.Environment.replay` rechecked 2,190 safe project declarations, including generated helpers, in a fresh imported environment free of project modules. The review compared types and values after replay. [Summary](lean/verification/replay.tsv). It trusted the toolchain, dependency configurations, imported binaries, operating system and hardware. It did not independently recheck Mathlib, reconstruct the cache from source, use another kernel, or verify native code generation.

**Appendix C.** Termination does not ensure practical performance. For instance a full word table with 69 entries already allows 2⁶⁹ subsets in the integer-subgroup procedure. C.4 gives reductions relative to specified oracles. No general unconditional threshold equality decision follows.

## Repeat in a clean copy

Use LF line endings, Bash, Git, Python 3.10+, standard Unix tools and elan. Use Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and all nine exact Git revisions in [the lockfile](lean/lake-manifest.json). Do not update the lock. The first Lake invocation may fetch dependencies. The cache command requires network access unless the pinned packages and artifacts are already available.

```sh
cd lean
python3 test_pins.py
lean --version
lake --version
lake exe cache get
bash verify.sh
python3 compare.py
bash replay.sh
python3 audit.py pins
```

If using a verified cached package tree under `.lake/packages`, omit the cache command. To attempt a cold source build use fresh packages without compiled artifacts and run `lake build` in place of cache retrieval. Inspect the actual cache policy of your setup before describing any run as cold. The wrapper checks pins before its own `lake build`, then runs the API, regression, dependency, type and axiom clients. Read outputs in `out/`. The separate replay script requires the resulting regression module. It checks the recorded summary after a successful traversal and replay. It does not reproduce every exploratory test from the earlier review.

## Checks on this copy

The proof and test sources, compiler and dependency pins, and verification wrapper match the prior project byte for byte. The dependency check in [audit.py](lean/audit.py) now uses `git status --porcelain -uall` in place of `-uno`. This also rejects nonignored untracked files. Ignored files and caches remain outside that test. A disposable Git fixture passed the clean, untracked rejection, restored-clean and tracked rejection cases.

The source inventory and allowlist were rechecked against archived axiom output. Five archived outputs plus a regenerated inventory were tested against [the earlier six hashes](lean/verification/baseline.sha256). [compare.py](lean/compare.py) accepts precisely the new audit script digest in the inventory, substituting the previous digest for this one line before comparison. The five other outputs must match literally. The retained logs are historical. **Lean and Lake were unavailable during packaging. A fresh build, regression, API, type, axiom and replay run on the candidate is pending.** No external kernel run or full cold rebuild is claimed.

The paper was rebuilt twice in separate directories with Tectonic 0.17.0. Both PDFs matched. All 29 bibliography keys were cited. The assembled result index matched 28 labels in the compiled document and 181 distinct entry points in the archived type and axiom outputs. These are consistency checks.

## Preliminary GitHub draft preparation (16 December 2026)

The release-preparation revision adjusts only disclosure and manuscript-status text, the document date, the deterministic PDF build date, this verification note and the resulting PDF and checksum manifest. It does not alter mathematical statements, proof sources or any Lean files. Tectonic 0.17.0 rebuilt the revised 34-page manuscript twice with identical PDF bytes. The build checker again found 29 citations, 28 numbered result groups and 181 distinct entry points from the archived Lean outputs. Comparing every page against the preceding candidate, extracted text and rendered page images changed only on pages 1 and 31; both changed pages were visually inspected. The remaining 32 pages were identical in rendered appearance and extracted text. No fresh Lean run, human mathematical review, or further full-text literature comparison was performed in this preparation step.

## Public-draft disclosure refinement (16 December 2026)

The README and AI-assistance disclosures now identify the four model names reported by the project owner. Obsolete visibility-approval wording and an unavailable internal ledger reference were removed or replaced; the theorem mapping identifies an AI reviewer. No mathematical statements, proof source files, Lean code, dependency pins or archived verification outputs changed. Two Tectonic 0.17.0 rebuilds produced byte-identical 34-page PDFs; the build checker found 29 citations, 28 numbered result groups and 181 distinct archived entry points. Relative to the preceding candidate, extracted text and rendered page images changed only on page 31, which was visually inspected. No fresh Lean run, new mathematical or human review, or further full-text literature comparison was performed.

## Author and license metadata (16 December 2026)

The author name, affiliation and ORCID supplied by the project owner are now included in the manuscript, PDF author metadata, README, disclosure and active citation metadata. The citation file passed validation against the Citation File Format 1.2.0 schema. The MIT and CC BY 4.0 license texts are identical to those in the first research repository; LICENSING.md specifies their scope and the limits of licensable rights. The AI contribution disclosure, unreviewed status, outstanding independent verification and three outstanding full-text comparisons remain. Two Tectonic 0.17.0 builds of the final 34-page manuscript produced identical bytes; the build checker found 29 citations, 28 numbered result groups and 181 distinct archived entry points. Only pages 1 and 31 changed in extracted text and rendered appearance relative to the preceding candidate; both were visually inspected. Mathematical proof sources, Lean code, environment pins and archived verification outputs are unchanged. No fresh Lean run, new mathematical review or full-text literature comparison was performed.
