/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Kourovka18117Proofs
import Kourovka2181Proofs

/-!
# The Kourovka Notebook: Coprime-Order Commutators in Alternating Groups (18.117) and Non-Transitive $\mathrm{Aut}(F_2)$-Orbits on $A_5$ Quotients (21.81) (`Solution.lean`)

Provides unconditional Lean `v4.36.0` proofs over stock `Mathlib` of:
1. `Kourovka.Problem18_117.kourovka_18_117.variants.alternating` (Shumyatsky 2015, Theorem 3.1): every
   element of $A_n$ ($n \ge 5$) is a commutator $⁅x, y⁆$ of two elements $x, y \in A_n$ of coprime
   orders (specifically $\mathrm{ord}(x)$ odd and $\mathrm{ord}(y) \mid 4$).
2. `Kourovka.Problem21_81.kourovka_21_81.variants.rank_two` (Neumann–Neumann 1951; Chen–Lubotzky–Tiep
   2023): $\mathrm{Aut}(F_2)$ does not act transitively on $\mathcal{N}_2(A_5)$, separating the
   order-$3$-commutator kernel ($a_1 = (2\ 3\ 4), b_1 = (0\ 1\ 2)$) from the order-$5$-commutator
   kernel ($a_2 = (2\ 3\ 4), b_2 = (0\ 2)(1\ 3)$) via Nielsen's rank-$2$ commutator-conjugacy
   theorem.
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
  exact Kourovka18117Proofs.kourovka_18_117_alternating_proof n hn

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
  exact Kourovka2181Proofs.kourovka_21_81_rank_two_proof

end Kourovka.Problem21_81
