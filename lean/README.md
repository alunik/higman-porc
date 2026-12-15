Counting groups of prime-power order
Nilradical · Lean formalization · 15 December 2026

[Theorem 1](Porc.lean) · [Theorem 25 and the leading term](Porc/Approximation.lean) · [Section 14](notes/approximation.tex) · [Verification record](STATUS.md)

Let $a_n(p)$ be the number of isomorphism classes of groups of order $p^n$. In [the definition](Porc/Statement.lean) we take the cardinality of the quotient of group laws on a fixed finite set by isomorphism. The proof of [Theorem 1](Porc.lean) shows that for all sufficiently large $n$, no rational function agrees with $a_n(p)$ at every sufficiently large prime $p\equiv1\bmod M$, for any positive $M$. In particular, only finitely many $n$ can admit a PORC formula.

How small can the error be?

For each $n$ let $E_n$ be the infimum of the real numbers $t$ such that
$$
|a_n(p)-P(p)|\le C p^t
$$
for every sufficiently large prime $p\equiv1\bmod M$. We choose $P\in\mathbb Q[X]$, $M>0$, $C\ge0$ and the prime cutoff after fixing $n$ and $t$. They are fixed as $p$ varies.

[Theorem 25](Porc/Approximation.lean) proves that for all sufficiently large $n$ the set of such $t$ is nonempty, has a greatest lower bound $E_n$ and satisfies
$$
E_n=\frac{2n^3}{27}-\frac{(2J+4)n^2}{9}+b_r n+c_r,\qquad r=n\bmod 3.
$$
Here $J$ is a fixed positive integer and the coefficients $b_r,c_r$ are real. Three is the least positive period for an eventual description by polynomial branches, even allowing arbitrary real polynomials.

The four public declarations are in the namespace `Porc.Approx`.

- `mem_errors_iff` spells out the quantifiers in the definition of the admissible exponents.
- `theorem25` proves the greatest lower bound, the formula and minimality of the period.
- `leading_term` gives $a_n(p)=p^{g_n}+O_n(p^{g_n-1})$ for every sufficiently large $n$ as $p$ runs through all large primes. Here $g_n$ is `peak n (n/3+1)`, using natural number division.
- `leading_comparison` gives $g_n-E_n=2Jn^2/9+O(n)$ with the same $J$ as in the cubic formula. [FirstLayer](Porc/ApproxFirst.lean) identifies $J$ as the first index with a coefficient that has no rational formula on any such progression. The definition requires a Laurent representation to exist and makes the characterization independent of its choice.

The proof gives neither a numerical value of $J$ nor an effective cutoff. It leaves open whether the infimum is attained and whether the constant terms are rational. It identifies no particular failing $n$ for the group count. The example at length 78 concerns an auxiliary weighted count.

Reading the proof

1. [GroupCount](Porc/GroupCount.lean) and [GroupHistogram](Porc/GroupHistogram.lean) express the count using groups with a marked automorphism. [RowAssembly](Porc/RowAssembly.lean) and [Extraction](Porc/Extraction.lean) recover multiplicity data under a hypothetical rational formula. [ProfileCover](Porc/ProfileCover.lean) bounds the omitted terms.
2. The proof of [Theorem 1](Porc.lean) recovers a count of cube roots of two from these data. [Classify](Porc/Classify.lean) computes the selected mass and [Arithmetic](Porc/Arithmetic.lean) proves the obstruction using Chebotarev.
3. For [Theorem 25](Porc/ApproxTheorem.lean) the first failing coefficient determines the scale of the error. [ApproxRow](Porc/ApproxRow.lean) isolates the first row that cannot be recovered. [ApproxFit](Porc/ApproxFit.lean) and [ApproxScale](Porc/ApproxScale.lean) transfer the infimum past the smaller terms. [ApproxPeriod](Porc/ApproxPeriod.lean) proves minimality of the period.
4. [ApproxAll](Porc/ApproxAll.lean) supplies an estimate over all large primes. [ApproxPeak](Porc/ApproxPeak.lean) locates the unique maximum and [ApproxLeading](Porc/ApproxLeading.lean) bounds the sum away from it. Section 2 of the paper describes differences in the intermediate proofs.

Reproduction

The pinned versions are Lean `v4.36.0-rc1` and mathlib `2cabef97b63d3275776b8b060d802de6a6fa1055`. The following Lake commands describe how to check the proof from source with the pinned toolchain. [STATUS.md](STATUS.md) describes the direct compiler invocation used for the recorded build.

```sh
lake exe cache get
lake build Porc.Approximation
lake env lean Porc/Approximation.lean
lake env leanexport Porc.Approximation -- Porc.eventual_failure Porc.finitely_many_PORC Porc.disproof OMA.S_higman_porc_conjecture.not_main Porc.Approx.mem_errors_iff Porc.Approx.theorem25 Porc.Approx.leading_term Porc.Approx.leading_comparison > Porc.jsonl
lake env leanchecker --from-export Porc.jsonl
python3 tools/export_audit.py Porc.jsonl
```

For file integrity and consistency of the recorded evidence run `shasum -a 256 -c SHA256SUMS` and `python3 tools/audit.py`. These read the files and logs without running Lean. The distribution omits compiled objects and the large proof export.

Sources and credit

- [The Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/6db4091b4a841f3f7428758db8169c64db43c46b/statements/higman-porc-conjecture.lean) credits @tushargupta-hy. A copy is kept as text in `notes/target.txt`. Its open theorem is outside the import graph. The copied definitions and the literal negation of its conclusion are checked against that text.
- [Higman, Enumerating p-Groups II](https://doi.org/10.1112/plms/s3-10.1.566) is the original source for the question.
- [Paper/Degree.lean](Paper/Degree.lean) is reused unchanged from the earlier [unitriangular Higman project](https://github.com/alunik/higman). The common denominator argument adapts that project's `Paper/RationalTail.lean`.
- The 14 files in `CebotarevDensity/` are unchanged from [Chris Birkbeck's AINTLIB Chebotarev project](https://github.com/CBirkbeck/AINTLIB/tree/2931529d8d72c086f2b5f58c33d25352dc301b16/projects/Chebotarev). See [LICENSE-AINTLIB](LICENSE-AINTLIB).
- The omitted-group argument draws on the Sims method and on [Su and Xia, Proposition 3.5](https://arxiv.org/pdf/2610.11092#page=12). The Lean development proves the necessary bounds internally.
