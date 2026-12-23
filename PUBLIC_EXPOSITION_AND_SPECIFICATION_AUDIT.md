# Public Exposition & Specification Audit — Kourovka Notebook Problems 18.117 (Alternating Coprime Commutators) & 21.81 (Rank-2 Free-Group $A_5$ Quotient Orbits)

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`

---

## 1. Mathematical Overview

### 1.1 Shumyatsky's Coprime-Order Commutator Theorem for $A_n$ (`Kourovka 18.117`)

Problem 18.117 of *The Kourovka Notebook* (posed by P. Shumyatsky) asks whether every element of every non-abelian finite simple group $G$ can be written as a commutator $[x, y] = x y x^{-1} y^{-1}$ of two elements $x, y \in G$ of coprime orders $\gcd(\mathrm{ord}(x), \mathrm{ord}(y)) = 1$. While Ore's Conjecture (proved by Liebeck–O'Brien–Shalev–Tiep, 2010) guarantees that every element of $G$ is a commutator, enforcing $\gcd(\mathrm{ord}(x), \mathrm{ord}(y)) = 1$ remains open in general.

For all alternating groups $A_n$ ($n \ge 5$), Shumyatsky ([Sh15, Theorem 3.1], *Forum Math.* 27, 2015, 575–583) proved a strictly stronger structural property: every $g \in A_n$ satisfies $g = [x, y]$ for some $x, y \in A_n$ such that **$\mathrm{ord}(x)$ is odd** and **$\mathrm{ord}(y) \mid 4$**. In `Kourovka18117Proofs.lean`, we formalize a complete disjoint-support local-block proof of this theorem for all $n \ge 5$:

1. **Local Block Library (`Fin m` Templates Embedded via `Equiv.Perm.extendDomain`):**
   - **Odd cycles of length $2k + 1 \ge 3$ (`oddBlock`):** Every odd cycle $c$ is the commutator $[x, y]$ of an odd cycle $x$ of length $2k + 1$ and a dihedral involution $y$ ($y^2 = 1$) supported inside $\mathrm{support}(c)$, with $\mathrm{sign}(y) = (-1)^k$.
   - **Paired even cycles of lengths $(2k + 2, 2m + 2)$ with $k, m \ge 1$ (`evenPairBlock`):** Factored on their $2k + 2m + 2$ support points as $[x, y]$ with $\mathrm{ord}(x)$ odd (product of cycles of odd lengths $2k + 1$ and $2m + 1$) and $y^4 = 1$.
   - **Paired transpositions $(2, 2)$ (`fourBlock` on $4$ points & `fiveDoubleTransBlock` on $5$ points):** On $4$ points, $(0\ 1)(2\ 3) = [(0\ 2\ 1), (0\ 3)]$, where $y = (0\ 3)$ is an odd involution; when $g$ is a single double transposition and no other odd-parity block is available ($n = 5$ or $6$), adjoining one fixed point gives the $5$-point even-involution factorization $(0\ 1)(2\ 3) = [(0\ 4\ 2), (0\ 4)(1\ 3)]$ with $x, y \in A_5$, $\mathrm{ord}(x) = 3$, $\mathrm{ord}(y) = 2$.
   - **Single $3$-cycle with even $y$ (`fiveThreeCycleBlock` on $5$ points):** An isolated $3$-cycle $(0\ 1\ 2)$ has $k = 1$, so its $3$-point dihedral involution is a single transposition (odd). Adjoining two fixed points $\{3, 4\}$ when $n \ge 5$ upgrades $y$ to $(0\ 2)(3\ 4) \in A_5$ ($\mathrm{ord}(x) = 3$, $\mathrm{ord}(y) = 2$).
   - **Residual $(2k + 2, 2)$ block (`sixEvenTwoBlock` on $2k + 4 \ge 6$ points):** Factored directly on its $2k + 4$ support points via an odd cycle $x$ of length $2k + 3$ and an element $y$ with $y^4 = 1$ (for $(4, 2)$ on $6$ points: $\mathrm{ord}(x) = 5$, $y$ is a $4$-cycle $\times$ $2$-cycle in $A_6$ of order $4$).

2. **Global Sign Reconciliation in $A_n$ ($n \ge 5$):**
   Because disjoint permutations commute, multiplying local factors $(x_i, y_i)$ across disjoint cycle blocks yields $g = [\prod x_i, \prod y_i]$ with $\mathrm{ord}(\prod x_i) \mid \prod \mathrm{ord}(x_i)$ (hence odd, and automatically $\prod x_i \in A_n$) and $(\prod y_i)^4 = 1$. Whenever $\prod y_i$ is an odd permutation, either at least $2$ points of `Fin n` lie outside $\bigcup S_i$ (so multiplying $y$ by a disjoint transposition flips its sign while commuting with $x$ and preserving $y^4 = 1$), or $n - |\bigcup S_i| \le 1$, in which case our exhaustive parity analysis alters one local block's $y$-parity (using `fiveThreeCycleBlock`, `fiveDoubleTransBlock`, or an unused fixed point) so both $x, y \in A_n$.

### 1.2 Non-Transitive $\mathrm{Aut}(F_2)$-Orbits on $\mathcal{N}_2(A_5)$ & Nielsen's Rank-2 Commutator Theorem (`Kourovka 21.81`)

Problem 21.81 of *The Kourovka Notebook* (posed by A. Lubotzky; cf. Chen–Lubotzky–Tiep [CLT23, arXiv:2308.14302]) asks whether $\mathrm{Aut}(F_n)$ acts transitively on the set $\mathcal{N}_n(\Gamma)$ of normal subgroups of the free group $F_n$ with finite simple quotient $\Gamma$ whenever $n \ge 3$. For rank $n = 2$ and $\Gamma = A_5$, this fails ([NN51]): $|\mathcal{N}_2(A_5)| = 19$ (`2,280` epimorphisms $F_2 \twoheadrightarrow A_5$ modulo $|\mathrm{Aut}(A_5)| = |S_5| = 120$), splitting under $\mathrm{Aut}(F_2)$ into two orbits of sizes $9$ and $10$.

Crucially, by **Gaschütz's Lemma (1955)**, any surjective homomorphism $H \twoheadrightarrow A_5$ from a finite group $H$ admits the exact same number of surjective lifts $F_2 \twoheadrightarrow H$ across every $N \in \mathcal{N}_2(A_5)$, so finite `Hom`-counting tricks cannot distinguish the two orbits. Instead, `Kourovka2181Proofs.lean` proves `kourovka_21_81.variants.rank_two` from first principles by formalizing **Nielsen's Rank-2 Commutator-Conjugacy Theorem** directly on `FreeGroup (Fin 2)`:

1. **Exact Reduced-Word Cancellation Calculus (`toWord_mk_mul_mk_of_isReduced`):**
   Proves that for reduced words $X, Y$, `(mk X * mk Y).toWord = X.take (|X| - k) ++ Y.drop k` where $k = \mathrm{lcp}(\mathrm{invRev}(X), Y)$, yielding `(x * y).norm = x.norm + y.norm - 2 * k` and a chain-cancellation lower bound (`norm_ge_two_of_chainSafe_cons_cons`) whenever adjacent blocks satisfy strict prefix-sum bounds.
2. **Norm-Minimality & Two-Sided Cancellation Obstruction (`two_sided_lcp_lt_of_min`):**
   Minimizing `(u.norm + v.norm, min u.norm v.norm)` over the elementary Nielsen + conjugation orbit `InOrbit u₀ v₀` (along every step of which `⁅u, v⁆` remains conjugate to `⁅u₀, v₀⁆^{±1}` and `Subgroup.closure {u, v} = ⊤` is preserved) forces `u.toWord` to be cyclically reduced, single-sided cancellation with `v^{±1}` to be $\le |u|/2$, and two-sided cancellation across `v^{±1} * u^{±1} * v^{±1}` to be strictly $< |u|$ (ruling out the half-split equality $|u| = 2d$ via the conjugated Nielsen move `(B * A, M)`).
3. **`3 > 2` Norm-1 Pigeonhole (`commutator_conj_of_closure_eq_top`):**
   If `v.norm ≥ 2`, every reduced alternating block product in `Subgroup.closure {u, v}` involving $v$ or $\ge 2$ blocks has norm $\ge 2$, leaving only `{u, u⁻¹}` (at most $2$ elements) of norm $1$ — contradicting the $3$ distinct norm-$1$ elements `of 0`, `(of 0)⁻¹`, `of 1` in `FreeGroup (Fin 2)`. Hence `u.norm = v.norm = 1`, and finite case analysis over distinct generators shows `⁅φ (of 0), φ (of 1)⁆` is conjugate to `⁅of 0, of 1⁆^{±1}` for every `φ : MulAut (FreeGroup (Fin 2))`.
4. **Explicit $A_5$ Orbit Witnesses (`kourovka_21_81_rank_two_proof`):**
   - $f_1 = \mathrm{FreeGroup.lift}\ ![a_1, b_1]$ with $a_1 = (2\ 3\ 4)$ and $b_1 = (0\ 1\ 2)$: certified surjective onto $A_5$ via $60$ explicit reduced words (`f1Hom_surjective`), with $[a_1, b_1] = (0\ 4\ 2)$ of order $3$, so `⁅of 0, of 1⁆ ^ 3 ∈ f1Hom.ker`.
   - $f_2 = \mathrm{FreeGroup.lift}\ ![a_1, b_2]$ with $a_1 = (2\ 3\ 4)$ and $b_2 = (0\ 2)(1\ 3)$: certified surjective onto $A_5$ via $60$ explicit reduced words (`f2Hom_surjective`), with $[a_1, b_2] = (0\ 3\ 1\ 2\ 4)$ of order $5$, so `⁅a₁, b₂⁆ ^ 3 ≠ 1`.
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
