# Public Exposition & Specification Audit — Kourovka Notebook Problems 18.117 (Alternating Coprime Commutators) & 21.81 (Rank-2 Free-Group $A_5$ Quotient Orbits)

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`

---

## 1. Mathematical Overview

### 1.1 Shumyatsky's Coprime-Order Commutator Theorem for $A_n$ (`Kourovka 18.117`)

Problem 18.117 of *The Kourovka Notebook* (posed by P. Shumyatsky) asks whether every element of every non-abelian finite simple group $G$ can be written as a commutator $[x, y] = x y x^{-1} y^{-1}$ of two elements $x, y \in G$ of coprime orders $\gcd(\mathrm{ord}(x), \mathrm{ord}(y)) = 1$. While Ore's Conjecture (proved by Liebeck–O'Brien–Shalev–Tiep, 2010) guarantees that every element of $G$ is a commutator, enforcing $\gcd(\mathrm{ord}(x), \mathrm{ord}(y)) = 1$ remains open in general.

For all alternating groups $A_n$ ($n \ge 5$), Shumyatsky ([Sh15, Theorem 3.1], *Forum Math.* 27, 2015, 575–583) proved a strictly stronger structural property: every $g \in A_n$ satisfies $g = [x, y]$ for some $x, y \in A_n$ such that **$\mathrm{ord}(x)$ is odd** and **$\mathrm{ord}(y) \mid 4$**. In `Kourovka18117Proofs.lean`, we formalize this theorem for all $n \ge 5$ by assembling disjoint local blocks to realize `g.1.cycleType` on `Fin n` and then conjugating both factors to obtain $g$ itself:

1. **Disjoint-Block Cycle-Type Library (`BlockSpec m s M` Combined via `combinePerm`):**
   - **Odd cycles of length $2k + 1 \ge 3$ (`oddBlock`):** When $k = 1$ ($3$-cycle), `oddBlock_dihedral` gives $x^3 = 1$, $y^2 = 1$, and $\mathrm{sign}(y) = -1$. When $k \ge 2$ ($2k + 1 \ge 5$), `oddBlock` achieves **both** signs $s \in \{1, -1\}$ by dispatching between `oddBlock_dihedral` ($\mathrm{sign}(y) = (-1)^k$) and `oddBlock_opposite` ($x^{2k-1} = 1$ and $y = c_4 \cdot r$ with $y^4 = 1$ and $\mathrm{sign}(y) = -(-1)^k$).
   - **Paired even cycles $\{2a, 2b\}$ with $a, b \ge 1$ (`evenPairBlock`):** For a pair of transpositions $(2, 2)$ ($a = b = 1$), `evenPair_eq_pos 1` **already** gives an even second factor ($\mathrm{sign}(y) = 1$ on $4$ points, since `reflectRange 4 0 3` is a product of two disjoint swaps). Whenever $(a, b) \ne (1, 1)$ ($2a + 2b \ge 6$), `evenPairBlock` achieves **both** signs $s \in \{1, -1\}$ via `evenPair_eq_pos` vs `evenPair_eq_neg` (for $a = b \ge 2$) and `evenPair_lt_inv` vs `evenPair_lt_four` (for $a \ne b$).
   - **Finite Base Witnesses `block322` (`Fin 7`) and `block333` (`Fin 9`):** Certified via `decide` on `Fin 7` ($x_{322}^7 = 1, y_{322}^4 = 1, \mathrm{sign}(y_{322}) = 1$, cycle type $\{3, 2, 2\}$) and `Fin 9` ($x_{333}^{15} = 1, y_{333}^4 = 1, \mathrm{sign}(y_{333}) = 1$, cycle type $\{3, 3, 3\}$).

2. **Global Sign Reconciliation & Final Conjugation (`realize_cycleType` & `kourovka_18_117_alternating_proof`):**
   `realize_cycleType` splits `M = g.1.cycleType` into $t$ copies of $3$, odd cycles $\ge 5$ (`big`), $s_{22}$ transposition pairs $(2, 2)$, and even-cycle pairs of sum $\ge 6$ (`ps`). When $t$ is even, all four pieces combine directly with $\mathrm{sign}(y_0) = 1$. When $t = 2q + 1$ is odd (leaving $\mathrm{sign} = -1$ from the $3$-cycles):
   - if $\mathrm{rem} = n - M.\mathrm{sum} \ge 2$, `BlockSpec.padSwap` flips $\mathrm{sign}(y_0)$ via a swap on $2$ fixed points ($x = 1, y = (0\ 1)$);
   - else if `big ≠ []` or `ps ≠ []`, one sign-flexible block is chosen with local sign $-1$;
   - else ($\mathrm{rem} \le 1$, `big = []`, `ps = []`, $n \ge 5$), either $s_{22} \ge 1$ and `block322` absorbs one $3$-cycle and one $(2, 2)$ pair with even $y$, or $s_{22} = 0$ (forcing $2q + 1 \ge 3$) and `block333` absorbs three $3$-cycles with even $y$.
   Finally, `Perm.isConj_of_cycleType_eq` supplies $\tau \in S_n$ with $\tau ⁅x_0, y_0⁆ \tau^{-1} = g.1$, and conjugating $x_1 = \tau x_0 \tau^{-1}, y_1 = \tau y_0 \tau^{-1}$ yields $x_1, y_1 \in A_n$ with $g = ⁅x_1, y_1⁆$ and $\gcd(\mathrm{ord}(x_1), \mathrm{ord}(y_1)) = 1$.

### 1.2 Non-Transitive $\mathrm{Aut}(F_2)$-Orbits on $\mathcal{N}_2(A_5)$ & Nielsen's Rank-2 Commutator Theorem (`Kourovka 21.81`)

Problem 21.81 of *The Kourovka Notebook* (posed by A. Lubotzky; background context recalled in Chen–Lubotzky–Tiep [CLT23, arXiv:2308.14302]) asks whether $\mathrm{Aut}(F_n)$ acts transitively on the set $\mathcal{N}_n(\Gamma)$ of normal subgroups of the free group $F_n$ with finite simple quotient $\Gamma$ whenever $n \ge 3$. For rank $n = 2$ and $\Gamma = A_5$, this fails ([NN51]): $|\mathcal{N}_2(A_5)| = 19$, splitting under $\mathrm{Aut}(F_2)$ into two orbits of sizes $9$ and $10$.

Crucially, by **Gaschütz's Lemma (1955)**, any surjective homomorphism $H \twoheadrightarrow A_5$ from a finite group $H$ admits the exact same number of surjective lifts $F_2 \twoheadrightarrow H$ across every $N \in \mathcal{N}_2(A_5)$, so finite `Hom`-counting tricks cannot distinguish the two orbits. Instead, `Kourovka2181Proofs.lean` proves `kourovka_21_81.variants.rank_two` from first principles by formalizing **Nielsen's Rank-2 Commutator-Conjugacy Theorem** directly on `FreeGroup (Fin 2)`:

1. **Exact Reduced-Word Cancellation Calculus (`toWord_mk_mul_mk_of_isReduced`):**
   Proves that for reduced words $X, Y$, `(mk X * mk Y).toWord = X.take (|X| - k) ++ Y.drop k` where $k = \mathrm{lcp}(\mathrm{invRev}(X), Y)$, yielding `(x * y).norm = x.norm + y.norm - 2 * k` and a chain-cancellation lower bound (`norm_ge_two_of_chainSafe_cons_cons`) whenever adjacent blocks satisfy strict prefix-sum bounds (`ChainSafe`).
2. **Minimality, Cyclic Reduction of the Shorter Word, and Cyclic vs Non-Cyclic Branches (`IsMinPair`, `two_sided_lcp_lt_of_min`, `norm_one_eq_u_or_inv_of_v_ge_two`):**
   Minimizing $(|u| + |v|, \min(|u|, |v|))$ with $|u| \le |v|$ over the elementary Nielsen + conjugation orbit `InOrbit u₀ v₀` forces the **shorter** word `u.toWord` to be cyclically reduced (`isCyclicallyReduced_left_of_isMinPair`). Lean then analyzes the **longer** word `v.toWord` in two branches:
   - **Branch 1 (`IsCyclicallyReduced v.toWord`):** `two_sided_lcp_lt_of_min` establishes the **non-strict** one-sided bound $2\,\mathrm{lcp}(\mathrm{invRev}(X'), Y') \le |u|$ (and $2\,\mathrm{lcp}(\mathrm{invRev}(Y'), X') \le |u|$) for $X' \in \{u, u^{-1}\}, Y' \in \{v, v^{-1}\}$, together with the **strict** combined two-sided bound $\mathrm{lcp}(\mathrm{invRev}(Y_1), X_0) + \mathrm{lcp}(\mathrm{invRev}(X_0), Y_2) < |u|$ across the shorter word $X_0$ (ruling out the half-split equality $|u| = 2d$ via the conjugated Nielsen move $(B A, M)$ or $(A^{-1} B^{-1}, M)$). Two-sided cancellation $< |v|$ across $Y_0 \in \{v, v^{-1}\}$ follows from the two one-sided $\le |u|/2$ bounds when $|u| < |v|$ and by symmetry on $(v, u)$ when $|u| = |v|$.
   - **Branch 2 (`¬ IsCyclicallyReduced v.toWord`):** `v.toWord` starts with some letter $c$ and ends with `invL c` (preserved with length $\ge 2$ across all nonzero powers `v ^ e` by `zpow_toWord_nonCyclic`). Because conjugating by `(mk [c])⁻¹` drops $|v|$ by $2$, norm-sum minimality prevents `u.toWord` from starting with $c$ or ending with `invL c`, giving **zero** boundary cancellation (`hlcp_zero`) between adjacent $u^{e_1}$ and $v^{e_2}$ blocks.
3. **`3 > 2` Norm-1 Pigeonhole (`commutator_conj_of_closure_eq_top`):**
   If `v.norm ≥ 2`, both branches above ensure that every reduced alternating block product in `Subgroup.closure {u, v}` involving $v$ or $\ge 2$ blocks has norm $\ge 2$, leaving only `{u, u⁻¹}` (at most $2$ elements) of norm $1$ — contradicting the $3$ distinct norm-$1$ elements `of 0`, `(of 0)⁻¹`, `of 1` in `FreeGroup (Fin 2)`. Hence `u.norm = v.norm = 1`, and finite case analysis over distinct generators shows `⁅φ (of 0), φ (of 1)⁆` is conjugate to `⁅of 0, of 1⁆^{±1}` for every `φ : MulAut (FreeGroup (Fin 2))`.
4. **Certified $A_5$ Surjectivity & Orbit Separation (`surjective_of_sixty_words`, `kourovka_21_81_rank_two_proof`):**
   - $f_1 = \mathrm{FreeGroup.lift}\ ![a_1, b_1]$ with $a_1 = (2\ 3\ 4)$ and $b_1 = (0\ 1\ 2)$: `f1Hom_surjective` evaluates $f_1$ on an explicit list `words1` of $60$ reduced words, certifies via `decide` that the $60$ resulting permutations in `Perm (Fin 5)` are pairwise distinct (`Nodup`), and compares `imgs.toFinset.card = 60` against `card_alt5 : Fintype.card (alternatingGroup (Fin 5)) = 60` (`Finset.eq_univ_of_card`) to establish `Function.Surjective f1Hom`. Since $[a_1, b_1] = (0\ 4\ 2)$ has order $3$, `⁅of 0, of 1⁆ ^ 3 ∈ f1Hom.ker`.
   - $f_2 = \mathrm{FreeGroup.lift}\ ![a_1, b_2]$ with $a_1 = (2\ 3\ 4)$ and $b_2 = (0\ 2)(1\ 3)$: `f2Hom_surjective` similarly certifies via `decide` on `words2` that $60$ reduced-word images are pairwise distinct in $A_5$, establishing `Function.Surjective f2Hom`, while $[a_1, b_2] = (0\ 3\ 1\ 2\ 4)$ has order $5$ (`⁅a₁, b₂⁆ ^ 3 ≠ 1`).
   - If `f1Hom.ker.map φ.toMonoidHom = f2Hom.ker`, then `φ (⁅of 0, of 1⁆ ^ 3) ∈ f2Hom.ker`; by Nielsen's commutator-conjugacy theorem, `f2Hom ⁅of 0, of 1⁆ ^ 3` would be conjugate to $1$ (or its inverse would be $1$), contradicting `f2_comm_cubed_ne_one`.

---

## 2. Computational Sweep Across 12 Finite Simple Groups

A companion exhaustive search across $12$ non-abelian finite simple groups ($A_5, A_6, A_7, A_8$, $\mathrm{PSL}(2, 7)$, $\mathrm{PSL}(2, 8)$, $\mathrm{PSL}(2, 11)$, $\mathrm{PSL}(2, 13)$, $\mathrm{PSL}(2, 16)$, $\mathrm{PSL}(2, 17)$, $\mathrm{PSL}(2, 19)$, and $\mathrm{PSL}(3, 3)$) confirms:
- **Open Kourovka 18.117 holds for $100\%$ of conjugacy classes across all $12$ simple groups tested.**
- Shumyatsky's stronger $(\text{odd}, \mid 4)$ order property holds for $10/12$ groups, failing only on two conjugacy classes of $\mathrm{PSL}(2, 11)$ (order $660$: $6/8$ classes satisfy $(\text{odd}, \mid 4)$, while the remaining $2$ classes use coprime order pairs $(3, 5)$ or $(2, 5)$) and two classes of $\mathrm{PSL}(2, 19)$ (order $3,420$: $10/12$ classes satisfy $(\text{odd}, \mid 4)$).
- For $\Gamma = A_5$, $\mathcal{N}_2(A_5)$ has $19$ normal subgroups in **two $\mathrm{Aut}(F_2)$-orbits** of sizes $9$ (commutator order $3$) and $10$ (commutator order $5$), whereas $\mathcal{N}_3(A_5)$ has $1,668$ normal subgroups forming a **single transitive $\mathrm{Aut}(F_3)$-orbit** (`200,160` epimorphisms $F_3 \twoheadrightarrow A_5$), consistent with the open positive conjecture `Kourovka 21.81` for rank $n \ge 3$.

---

## 3. Specification & Multi-Kernel Parity Audit

1. **Verbatim Upstream Definition & Signature Alignment (`Challenge.lean` & `Solution.lean`):**
   - `Kourovka.Problem18_117.kourovka_18_117.variants.alternating` matches the theorem signature of `Kourovka.«18.117».kourovka_18_117.variants.alternating` in `FormalConjectures/Kourovka/18_117.lean` at `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55` character-for-character (replacing guillemet-escaped dot namespace components with canonical Lean identifiers `Problem18_117` / `Problem21_81` for `leanexport` and `comparator` compatibility).
   - `Kourovka.Problem21_81.NormalSubgroupsWithQuotient` and `Kourovka.Problem21_81.kourovka_21_81.variants.rank_two` match `FormalConjectures/Kourovka/21_81.lean` at commit `e67fd72ee1f47cc0f1056536be90f642ba124d55` character-for-character.
   - Zero custom `FormalConjecturesForMathlib` types are required: every type in `Challenge.lean` (`alternatingGroup`, `FreeGroup`, `Subgroup`, `MulAut`, `orderOf`, `Nat.Coprime`, `⁅x, y⁆`) is 100% stock Mathlib `v4.36.0`.
2. **Zero Constant-AST Mismatch & Axiom Hygiene (`Audit.lean` & Parity Replay):**
   - All helper proof modules (`Kourovka18117Proofs`, `Kourovka2181Proofs`) are imported via private `import` inside `Solution.lean`, yielding `mismatches=0` across all exported `Challenge` and `Solution` constants.
   - Both public theorems depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`, verified at elaboration time by `Audit.lean`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`, and replayed independently via `leanchecker --fresh Solution`.
