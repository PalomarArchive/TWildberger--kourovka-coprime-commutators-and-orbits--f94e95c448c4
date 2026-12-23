/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The Kourovka Notebook: Coprime-Order Commutators in Alternating Groups (18.117) and Non-Transitive $\mathrm{Aut}(F_2)$-Orbits on $A_5$ Quotients (21.81) (`Challenge.lean`)

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problems 18.117 and 21.81.
- [Sh15] P. Shumyatsky, *Commutators of elements of coprime orders in finite groups*,
  Forum Math., 27, no. 1 (2015), 575–583.
- [NN51] B. H. Neumann and H. Neumann, *Zwei Klassen charakteristischer Untergruppen und ihre
  Faktorgruppen*, Math. Nachr., 4 (1951), 106–125.
- [CLT23] W. Y. Chen, A. Lubotzky and Pham Huu Tiep, *Finite simple characteristic quotients of
  the free group of rank 2*, [arXiv:2308.14302](https://arxiv.org/abs/2308.14302).

States `Kourovka.Problem18_117.kourovka_18_117.variants.alternating` and
`Kourovka.Problem21_81.kourovka_21_81.variants.rank_two` (along with the upstream helper definition
`Kourovka.Problem21_81.NormalSubgroupsWithQuotient`) verbatim over stock Mathlib `v4.36.0`, aligned
character-for-character in theorem types and definitions with `FormalConjectures/Kourovka/{18_117,21_81}.lean`
at `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55` (using
canonical Lean identifier namespace components `Problem18_117` / `Problem21_81` in place of
guillemet-escaped `«18.117»` / `«21.81»` for `leanexport` / `comparator` compatibility).
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.Problem18_117

/--
Every element of the alternating group $A_n$ with $n \ge 5$ is a commutator of two elements of
coprime orders [Sh15, Theorem 3.1]. The paper proves more: one element has odd order and the
other has order dividing $4$.
-/
theorem kourovka_18_117.variants.alternating (n : ℕ) (hn : 5 ≤ n) :
    ∀ g : alternatingGroup (Fin n), ∃ x y : alternatingGroup (Fin n),
      g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) := by
  sorry

end Kourovka.Problem18_117

namespace Kourovka.Problem21_81

/--
The set $\mathcal{N}_n(\Gamma)$ of normal subgroups $N$ of the free group $F_n$ of rank $n$
such that $F_n / N$ is isomorphic to $\Gamma$.

A subgroup is the kernel of a surjective homomorphism to $\Gamma$ exactly when it is normal
and its quotient is isomorphic to $\Gamma$.
-/
def NormalSubgroupsWithQuotient (n : ℕ) (Γ : Type*) [Group Γ] :
    Set (Subgroup (FreeGroup (Fin n))) :=
  {N | ∃ f : FreeGroup (Fin n) →* Γ, Function.Surjective f ∧ f.ker = N}

/--
The conjecture fails for $n = 2$ [NN51]. For $\Gamma = A_5$, the group
$\mathrm{Aut}(F_2)$ acts on $\mathcal{N}_2(A_5)$ with two orbits, as recalled in [CLT23].
-/
theorem kourovka_21_81.variants.rank_two :
    ∃ N₁ ∈ NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5)),
      ∃ N₂ ∈ NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5)),
        ∀ φ : MulAut (FreeGroup (Fin 2)), N₁.map φ.toMonoidHom ≠ N₂ := by
  sorry

end Kourovka.Problem21_81
