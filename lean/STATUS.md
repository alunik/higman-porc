Counting groups of prime-power order
Lean verification record · 15 December 2026

[Theorem 1](Porc.lean) · [Theorem 25 and the leading term](Porc/Approximation.lean) · [Section 14](notes/approximation.tex) · [Build instructions](README.md)

The clean Auckland build compiled 181 of 181 project modules. At 22:26:49 UTC Lean's default kernel accepted the export of the eight named results and their transitive dependencies. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

What the new declarations prove

- `Porc.Approx.mem_errors_iff` expands the progression filter into explicit quantifiers. Both the rational polynomial and the modulus may depend on the requested real error exponent.
- `Porc.Approx.theorem25` proves that the set of exponents is nonempty and has the stated greatest lower bound for all sufficiently large $n$. It gives the eventual cubic formulas and least period three. The result requires no convention for an unbounded set of exponents at small $n$.
- `Porc.Approx.leading_term` estimates the group count at all sufficiently large primes for each sufficiently large $n$.
- `Porc.Approx.leading_comparison` connects the quadratic saving to the first failure of a rational formula among the Laurent coefficients. One positive integer $J$ has all three properties in the declaration. It is the first such index, gives the quadratic coefficient in the error exponent and gives the saving $2Jn^2/9+O(n)$.

The proof neither computes $J$ nor identifies a numerical cutoff. It does not assert attainment of the infimum. Internal AI reviews compared the statements with the paper. This record makes no claim of independent human review.

Evidence for this build

1. The [source manifest](receipts/replay-8491d75a4ac9/config.json) records the dependency graph and file hashes. The 165 earlier files are unchanged. Sixteen new modules add 1,397 lines. Of 60,363 source lines, 45,558 belong to this project, 66 to the earlier Higman degree lemma and 14,739 to the vendored Chebotarev sources. These counts exclude external packages.
2. The [build log](receipts/replay-8491d75a4ac9/report.log) records Lean 4.36.0-rc1, commit `c9afcddf514a6772bd4d649f7cfc04eff0b9f15e`, and mathlib `2cabef97b63d3275776b8b060d802de6a6fa1055`. The [driver](tools/run_remote.py) checked the compiler digest, dependency revisions and tracked trees. It reused the external package caches and rebuilt every local module, including Chebotarev, into an empty project object directory. Earlier project objects were excluded from the import path.
3. The compiler used `lean -j2 -o` with up to twelve simultaneous jobs on CPU pairs within the 32-core allocation. [Lake parsed the configuration](receipts/replay-8491d75a4ac9/lake-config.log). The direct build used the corresponding per-library options. The log contains 848 axiom reports. The supplied open statement is preserved as [text](notes/target.txt) outside the import graph.
4. The [replay driver](tools/kernel_remote.py) compared all compiled project hashes with the build log and recorded the build log digest. It exported the four original and four additional declarations together. The [export audit](receipts/replay-8491d75a4ac9/export.log) found proof terms for all eight and 79,114 theorem records overall, including library results. The 993,886,523-byte export has SHA-256 `54444b2f08f0c3299dbfa1bc85bbc677da1bab235aca6dfcfeefc1b832b34c88`.
5. The [kernel log](receipts/replay-8491d75a4ac9/kernel.log) records `leanchecker --from-export Porc.jsonl` on CPUs 0–7. This replay starts in an empty environment and checks the exported terms separately from elaboration. It uses the same Lean kernel implementation as the compiler. The [file audit](tools/audit.py) links these records to the supplied sources, checks the original counting definitions and direct negation, and checks the reported axioms.

The released logs omit the host name and local directory prefixes. [Transcript hashes](receipts/replay-8491d75a4ac9/transcripts.json) list the original and distributed digests. The kernel log cites the original build report digest. The audit checks the distributed files and that recorded reference. Reproducing the original transcript digests requires the unredacted logs. All Lean sources, recorded module digests, proof export digest and theorem reports are unchanged.
