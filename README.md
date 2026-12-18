[Counting groups of prime-power order](Higman-PORC.pdf)

[Nilradical](https://nilradical.ai/results/higman-porc/) · Research draft · 15 December 2026

[Paper](Higman-PORC.pdf) · [Lean proof of Theorem 1](lean/Porc.lean) · [Lean proof of Theorem 25](lean/Porc/Approximation.lean) · [Verification record](lean/STATUS.md)

For each prime $p$, let $a_n(p)$ count the groups of order $p^n$ up to isomorphism. Higman asked whether, for each $n$, one can choose a modulus and give a polynomial formula in $p$ for each residue class of $p$. This is the PORC conjecture.

We prove that only finitely many $n$ admit such formulas. For all sufficiently large $n$, even a rational function over $\mathbb Q$ gives the wrong count at infinitely many primes $p\equiv1\bmod M$, for every positive $M$. The proof gives no numerical cutoff or individual counterexample.

The disproof of Higman’s PORC conjecture passed the [human statement acceptance gate](acceptance.json). The decision was confirmed on 18 December 2026.

How well can a polynomial approximate the count?

For each $n$, take the infimum $E_n$ of all real $t$ such that $a_n(p)=P(p)+O(p^t)$ on primes $p\equiv1\bmod M$. Both $P\in\mathbb Q[X]$ and $M$ can depend on $n$ and $t$. For all sufficiently large $n$, Theorem 25 gives

$$
E_n=\frac{2n^3}{27}-\frac{(2J+4)n^2}{9}+b_r n+c_r,\qquad r=n\bmod 3.
$$

Three is the least possible period. Section 14 identifies the positive integer $J$ as the first index where a coefficient in the expansion has no rational formula on any such progression. Its value and the question of attainment remain open.

Checking the results

- [Lean instructions](lean/README.md) give the toolchain, pinned dependencies and kernel replay commands. The [verification record](lean/STATUS.md) describes the clean build of all 181 files, the exported proofs and their axioms. The [Lean archive](https://github.com/alunik/higman-porc/releases/download/v1.0/higman-porc-lean.zip) contains the same tree as `lean/`. Its SHA-256 is `5f4f5c1e0bc566df9b76d2439efb283144152fa309705f7cba5dc0ea92f37e64`.
- Run `python3 -B checks/identities.py` with Python 3 and SymPy, and `python3 -B checks/recovery.py` with Python 3. These programs test the incidence construction, expansions and finite sums described in Section 2. The arguments use no data from the tests. The [incidence and expansion log](checks/identities.log) and [recovery log](checks/recovery.log) preserve the original file hashes. Machine names have been removed.
- To rebuild the paper, run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` three times from `paper/`. To check the distributed files, run `shasum -a 256 -c SHA256SUMS` from the repository root before building.

Section 2 describes how Nilradical used AI agents in Codex, what carried over from the [unitriangular class number problem](https://nilradical.ai/results/higman/) and where the paper and the formalization take different routes. See [sources and credit](lean/README.md) for the Lean statement, Chris Birkbeck’s Chebotarev formalization and the other mathematical inputs. We thank the Lean and mathlib communities and the University of Auckland for computing support.
