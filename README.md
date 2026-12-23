# The Kourovka Notebook: Coprime-Order Commutators in Alternating Groups (`18.117`) & Non-Transitive $\mathrm{Aut}(F_2)$-Orbits on $A_5$ Quotients (`21.81`) (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over 100% stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of two finite-group and free-group quotient theorems from [*The Kourovka Notebook*](https://arxiv.org/abs/1401.0300v51), aligned character-for-character with [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e67fd72ee1f47cc0f1056536be90f642ba124d55) commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`.

## Verified Public Theorems (`comparator.json`)

1. **`Kourovka.Problem18_117.kourovka_18_117.variants.alternating`** (Shumyatsky 2015, Theorem 3.1; upstream `Kourovka.«18.117»`):
   Proves that for every $n \ge 5$ and every $g \in A_n$ (`alternatingGroup (Fin n)`), there exist $x, y \in A_n$ such that $g = ⁅x, y⁆$ and $\gcd(\mathrm{ord}(x), \mathrm{ord}(y)) = 1$. The proof in `Kourovka18117Proofs.lean` witnesses coprimality via auxiliary factors $x \in A_n$ of **odd order** and $y \in A_n$ of **order dividing $4$**.
2. **`Kourovka.Problem21_81.kourovka_21_81.variants.rank_two`** (Neumann–Neumann 1951; Chen–Lubotzky–Tiep 2023; upstream `Kourovka.«21.81»`):
   Proves that $\mathrm{Aut}(F_2)$ (`MulAut (FreeGroup (Fin 2))`) does not act transitively on $\mathcal{N}_2(A_5)$ (`NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5))`): there exist $N_1, N_2 \in \mathcal{N}_2(A_5)$ such that $N_1.\mathrm{map}\ \varphi \ne N_2$ for every $\varphi \in \mathrm{Aut}(F_2)$.

## Proof Architecture (`Kourovka18117Proofs.lean` & `Kourovka2181Proofs.lean`)

- **Block-Wise Disjoint-Support Factorization for $A_n$ (`Kourovka18117Proofs.lean`):**
  Decomposes any even permutation $g \in A_n$ ($n \ge 5$) via `Equiv.Perm.cycleFactorsFinset` into odd cycles and an even number of even cycles, pairs even cycles of lengths $\ge 4$ via odd-order local blocks (`evenPairBlock` on `2k + 2m + 2` points with `y^4 = 1`), pairs remaining transpositions into Klein-$4$ blocks (`fourBlock` on $4$ points), handles a residual $(2k + 2, 2)$ block (`sixEvenTwoBlock`, including $(4, 2)$ on $6$ points via an order-$5$ cycle $x$ and an even order-$4$ permutation $y$), and resolves the isolated $3$-cycle and double-transposition exceptions using $2$ fixed points when $n \ge 5$, tracking `y`-parity globally and flipping parity when needed by adding a disjoint transposition outside $\mathrm{support}(x) \cup \mathrm{support}(y)$ ($n \ge 7$) or replacing an odd-cycle dihedral involution by an odd-parity involution when necessary.
- **Nielsen's Rank-2 Commutator-Conjugacy Theorem from Scratch (`Kourovka2181Proofs.lean`):**
  By Gaschütz's Lemma (1955), every finite extension of $A_5$ receives the exact same number of epimorphic lifts from all $19$ kernels in $\mathcal{N}_2(A_5)$, so finite `Hom`-counting invariants cannot separate the two $\mathrm{Aut}(F_2)$-orbits (`9` vs `10` kernels). Instead, we formalize Nielsen's rank-$2$ commutator theorem directly on `FreeGroup (Fin 2)` (`commutator_conj_of_closure_eq_top`): minimizing `(u.norm + v.norm, min u.norm v.norm)` over the elementary Nielsen + conjugation orbit of any generating pair `(φ (of 0), φ (of 1))` forces cyclically reduced words with $< 1/2$ one-sided and $< 1$ two-sided boundary cancellation (`two_sided_lcp_lt_of_min`), ruling out `v.norm ≥ 2` by the `3 > 2` norm-$1$ letter pigeonhole (`of 0`, `(of 0)⁻¹`, `of 1`) and forcing `⁅φ (of 0), φ (of 1)⁆` to be conjugate to `⁅of 0, of 1⁆^{±1}`. Because $[a_1, b_1]^3 = 1$ for $a_1 = (2\ 3\ 4), b_1 = (0\ 1\ 2)$ whereas $[a_1, b_2]^3 \ne 1$ (order $5$) for $b_2 = (0\ 2)(1\ 3)$, no $\varphi \in \mathrm{Aut}(F_2)$ maps $\ker f_1$ to $\ker f_2$.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
