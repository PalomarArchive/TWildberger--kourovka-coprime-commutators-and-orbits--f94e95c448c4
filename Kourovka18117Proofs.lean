/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Shumyatsky's Theorem (`Kourovka 18.117`, Alternating Groups $A_n$ for $n \ge 5$)

Proves P. Shumyatsky's theorem (*Forum Math.* 27, 2015, Theorem 3.1): every element $g \in A_n$
for $n \ge 5$ can be written as a commutator $g = ⁅x, y⁆$ of two elements $x, y \in A_n$ such that
$\mathrm{ord}(x)$ is odd and $\mathrm{ord}(y) \mid 4$ (hence $\gcd(\mathrm{ord}(x), \mathrm{ord}(y)) = 1$).
-/

@[expose] public section

open scoped commutatorElement
open Equiv Equiv.Perm

namespace Kourovka18117Proofs

/-! ## 1. Order, Sign, and `cycleType` Combinators -/

/-- A witness `(x, y)` on `Fin m` realizing `⁅x, y⁆.cycleType = M` with `x` of odd exponent,
`y ^ 4 = 1`, and `Perm.sign y = s`. -/
structure BlockSpec (m : ℕ) (s : ℤˣ) (M : Multiset ℕ) : Prop where
  exists_pair :
    ∃ x y : Perm (Fin m),
      (∃ d : ℕ, Odd d ∧ x ^ d = 1) ∧ y ^ 4 = 1 ∧ Perm.sign y = s ∧ ⁅x, y⁆.cycleType = M

private lemma sign_eq_one_of_odd_pow_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {x : Perm α} {d : ℕ} (hd : Odd d) (hx : x ^ d = 1) : Perm.sign x = 1 := by
  have hpow : (Perm.sign x) ^ d = 1 := by rw [← map_pow, hx, map_one]
  rcases Int.units_eq_one_or (Perm.sign x) with h1 | hm1
  · exact h1
  · rw [hm1, hd.neg_one_pow] at hpow
    cases hpow

private lemma coprime_of_odd_pow_and_pow_four {G : Type*} [Group G] {x y : G} {d : ℕ}
    (hd : Odd d) (hx : x ^ d = 1) (hy : y ^ 4 = 1) :
    Nat.Coprime (orderOf x) (orderOf y) := by
  have hdx : orderOf x ∣ d := orderOf_dvd_of_pow_eq_one hx
  have hdy : orderOf y ∣ 4 := orderOf_dvd_of_pow_eq_one hy
  have hoddx : Odd (orderOf x) := hd.of_dvd_nat hdx
  set g := Nat.gcd (orderOf x) (orderOf y)
  have hg4 : g ∣ 4 := dvd_trans (Nat.gcd_dvd_right _ _) hdy
  have hg_le : g ≤ 4 := Nat.le_of_dvd (by decide) hg4
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg4 (by decide)
  have hg_odd : Odd g := hoddx.of_dvd_nat (Nat.gcd_dvd_left _ _)
  rcases hg_odd with ⟨k, hk⟩
  have hcases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · exact h1
  · omega
  · exfalso
    have : 3 ∣ 4 := h3 ▸ hg4
    omega
  · omega

private lemma cycleType_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  let f : α ≃ {b : β // True} :=
    { toFun := fun a => ⟨e a, trivial⟩
      invFun := fun b => e.symm b.1
      left_inv := fun a => e.symm_apply_apply a
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1) }
  have heq : e.permCongr σ = σ.extendDomain f := by
    ext b
    rw [Equiv.permCongr_apply]
    have hb : b = (f (e.symm b)).1 := (e.apply_symm_apply b).symm
    conv_rhs => rw [hb]
    rw [Perm.extendDomain_apply_image]
    rfl
  rw [heq, Perm.cycleType_extendDomain]

private def isInl {α β : Type*} : α ⊕ β → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

private instance instDecidableIsInl {α β : Type*} : DecidablePred (@isInl α β)
  | Sum.inl _ => isTrue trivial
  | Sum.inr _ => isFalse False.elim

private def isInr {α β : Type*} : α ⊕ β → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

private instance instDecidableIsInr {α β : Type*} : DecidablePred (@isInr α β)
  | Sum.inl _ => isFalse False.elim
  | Sum.inr _ => isTrue trivial

private lemma cycleType_sumCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ₁ : Perm α) (σ₂ : Perm β) :
    (Perm.sumCongr σ₁ σ₂).cycleType = σ₁.cycleType + σ₂.cycleType := by
  let fL : α ≃ {z : α ⊕ β // isInl z} :=
    { toFun := fun a => ⟨Sum.inl a, trivial⟩
      invFun := fun z => match z with | ⟨Sum.inl a, _⟩ => a | ⟨Sum.inr _, h⟩ => False.elim h
      left_inv := fun _ => rfl
      right_inv := fun ⟨z, h⟩ => by cases z with | inl a => rfl | inr b => exact False.elim h }
  let fR : β ≃ {z : α ⊕ β // isInr z} :=
    { toFun := fun b => ⟨Sum.inr b, trivial⟩
      invFun := fun z => match z with | ⟨Sum.inr b, _⟩ => b | ⟨Sum.inl _, h⟩ => False.elim h
      left_inv := fun _ => rfl
      right_inv := fun ⟨z, h⟩ => by cases z with | inl a => exact False.elim h | inr b => rfl }
  have hL : Perm.sumCongr σ₁ (1 : Perm β) = σ₁.extendDomain fL := by
    ext z
    cases z with
    | inl a =>
      change Sum.inl (σ₁ a) = (σ₁.extendDomain fL) (fL a).1
      rw [Perm.extendDomain_apply_image]
      rfl
    | inr b =>
      rw [Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply,
        Perm.extendDomain_apply_not_subtype _ _ not_false]
  have hR : Perm.sumCongr (1 : Perm α) σ₂ = σ₂.extendDomain fR := by
    ext z
    cases z with
    | inl a =>
      rw [Perm.sumCongr_apply, Sum.map_inl, Perm.one_apply,
        Perm.extendDomain_apply_not_subtype _ _ not_false]
    | inr b =>
      change Sum.inr (σ₂ b) = (σ₂.extendDomain fR) (fR b).1
      rw [Perm.extendDomain_apply_image]
      rfl
  have hmul : Perm.sumCongr σ₁ (1 : Perm β) * Perm.sumCongr (1 : Perm α) σ₂ =
      Perm.sumCongr σ₁ σ₂ := by
    ext z; cases z <;> rfl
  have hdisj : Perm.Disjoint (Perm.sumCongr σ₁ (1 : Perm β)) (Perm.sumCongr (1 : Perm α) σ₂) := by
    intro z; cases z with
    | inl a => exact Or.inr rfl
    | inr b => exact Or.inl rfl
  rw [← hmul, hdisj.cycleType_mul, hL, hR, Perm.cycleType_extendDomain, Perm.cycleType_extendDomain]

private def combinePerm {m₁ m₂ : ℕ} (σ₁ : Perm (Fin m₁)) (σ₂ : Perm (Fin m₂)) :
    Perm (Fin (m₁ + m₂)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr σ₁ σ₂)

private lemma combinePerm_one {m₁ m₂ : ℕ} :
    combinePerm (1 : Perm (Fin m₁)) (1 : Perm (Fin m₂)) = 1 := by
  ext z
  obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective z
  cases w <;> simp [combinePerm]

private lemma combinePerm_mul {m₁ m₂ : ℕ}
    (a₁ b₁ : Perm (Fin m₁)) (a₂ b₂ : Perm (Fin m₂)) :
    combinePerm (a₁ * b₁) (a₂ * b₂) = combinePerm a₁ a₂ * combinePerm b₁ b₂ := by
  ext z
  obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective z
  cases w <;> simp [combinePerm, Equiv.permCongr_apply]

private lemma combinePerm_inv {m₁ m₂ : ℕ} (a₁ : Perm (Fin m₁)) (a₂ : Perm (Fin m₂)) :
    combinePerm a₁⁻¹ a₂⁻¹ = (combinePerm a₁ a₂)⁻¹ := by
  apply mul_left_cancel (a := combinePerm a₁ a₂)
  rw [← combinePerm_mul, mul_inv_cancel, mul_inv_cancel, combinePerm_one, mul_inv_cancel]

private lemma combinePerm_pow {m₁ m₂ : ℕ} (a₁ : Perm (Fin m₁)) (a₂ : Perm (Fin m₂)) (k : ℕ) :
    combinePerm (a₁ ^ k) (a₂ ^ k) = (combinePerm a₁ a₂) ^ k := by
  induction k with
  | zero => simp [combinePerm_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, combinePerm_mul, ih]

private lemma combinePerm_comm {m₁ m₂ : ℕ}
    (x₁ y₁ : Perm (Fin m₁)) (x₂ y₂ : Perm (Fin m₂)) :
    ⁅combinePerm x₁ x₂, combinePerm y₁ y₂⁆ = combinePerm ⁅x₁, y₁⁆ ⁅x₂, y₂⁆ := by
  simp only [commutatorElement_def, ← combinePerm_inv, ← combinePerm_mul]

private lemma BlockSpec.cast {m₁ m₂ : ℕ} {s₁ s₂ : ℤˣ} {M₁ M₂ : Multiset ℕ}
    (h : BlockSpec m₁ s₁ M₁) (hm : m₁ = m₂) (hs : s₁ = s₂) (hM : M₁ = M₂) :
    BlockSpec m₂ s₂ M₂ := by
  subst hm; subst hs; subst hM; exact h

private lemma BlockSpec.combine {m₁ m₂ : ℕ} {s₁ s₂ : ℤˣ} {M₁ M₂ : Multiset ℕ}
    (h₁ : BlockSpec m₁ s₁ M₁) (h₂ : BlockSpec m₂ s₂ M₂) :
    BlockSpec (m₁ + m₂) (s₁ * s₂) (M₁ + M₂) := by
  rcases h₁ with ⟨x₁, y₁, ⟨d₁, hd₁, hx₁⟩, hy₁, hsy₁, hc₁⟩
  rcases h₂ with ⟨x₂, y₂, ⟨d₂, hd₂, hx₂⟩, hy₂, hsy₂, hc₂⟩
  refine ⟨⟨combinePerm x₁ x₂, combinePerm y₁ y₂, ⟨d₁ * d₂, hd₁.mul hd₂, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [← combinePerm_pow, pow_mul, hx₁, one_pow, mul_comm d₁ d₂, pow_mul, hx₂, one_pow,
      combinePerm_one]
  · rw [← combinePerm_pow, hy₁, hy₂, combinePerm_one]
  · simp [combinePerm, Perm.sign_permCongr, Perm.sign_sumCongr, hsy₁, hsy₂]
  · rw [combinePerm_comm, combinePerm, cycleType_permCongr, cycleType_sumCongr, hc₁, hc₂]

private lemma BlockSpec.empty (m : ℕ) : BlockSpec m 1 0 :=
  ⟨⟨1, 1, ⟨1, odd_one, by simp⟩, by simp, by simp, Perm.cycleType_one⟩⟩

private lemma pow_four_of_sq_eq_one {G : Type*} [Monoid G] {y : G} (hy : y ^ 2 = 1) :
    y ^ 4 = 1 := by
  have h4 : y ^ 4 = y ^ 2 * y ^ 2 := by simp [pow_succ, mul_assoc]
  rw [h4, hy, one_mul]

private lemma BlockSpec.padSwap : BlockSpec 2 (-1) 0 := by
  refine ⟨⟨1, Equiv.swap (0 : Fin 2) 1, ⟨1, odd_one, by simp⟩, ?_, ?_, ?_⟩⟩
  · apply pow_four_of_sq_eq_one
    have hpt : ∀ i : Fin 2, ((Equiv.swap (0 : Fin 2) 1) ^ 2) i = i := by decide
    exact Equiv.ext hpt
  · exact Perm.sign_swap (by decide)
  · have hc : ⁅(1 : Perm (Fin 2)), Equiv.swap (0 : Fin 2) 1⁆ = 1 := by
      rw [commutatorElement_def]
      group
    rw [hc, Perm.cycleType_one]

/-! ## 2. Conjugation-via-Bijection `cycleType` Certificates -/

private lemma cycleType_eq_single_of_orbit {m : ℕ} (hm : 2 ≤ m) (σ : Perm (Fin m))
    (e : Fin m → Fin m) (hinj : Function.Injective e)
    (horb : ∀ j : Fin m, σ (e j) = e (finRotate m j)) :
    σ.cycleType = {m} := by
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, rfl⟩
  let eqv : Perm (Fin m) := Equiv.ofBijective e hbij
  have heq : σ = eqv.permCongr (finRotate m) := by
    apply Equiv.ext
    intro z
    obtain ⟨j, rfl⟩ := eqv.surjective z
    rw [Equiv.permCongr_apply, eqv.symm_apply_apply]
    exact horb j
  rw [heq, cycleType_permCongr, cycleType_finRotate_of_le hm]

private lemma cycleType_eq_pair_of_orbit {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : m = 2 * a + 2 * b) (σ : Perm (Fin m))
    (e₁ : Fin (2 * a) → Fin m) (e₂ : Fin (2 * b) → Fin m)
    (hinj₁ : Function.Injective e₁) (hinj₂ : Function.Injective e₂)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j)
    (horb₁ : ∀ i : Fin (2 * a), σ (e₁ i) = e₁ (finRotate (2 * a) i))
    (horb₂ : ∀ j : Fin (2 * b), σ (e₂ j) = e₂ (finRotate (2 * b) j)) :
    σ.cycleType = {2 * a, 2 * b} := by
  let e : Fin (2 * a) ⊕ Fin (2 * b) → Fin m := Sum.elim e₁ e₂
  have hinj : Function.Injective e := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (hinj₁ h)
    · exact False.elim (hdisj i₁ j₂ h)
    · exact False.elim (hdisj i₂ j₁ h.symm)
    · exact congrArg Sum.inr (hinj₂ h)
  have hcard : Fintype.card (Fin (2 * a) ⊕ Fin (2 * b)) = Fintype.card (Fin m) := by
    simp [hm]
  let eqv : Fin (2 * a) ⊕ Fin (2 * b) ≃ Fin m :=
    Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, hcard⟩)
  have heq : σ = eqv.permCongr (Perm.sumCongr (finRotate (2 * a)) (finRotate (2 * b))) := by
    apply Equiv.ext
    intro z
    obtain ⟨w, rfl⟩ := eqv.surjective z
    rw [Equiv.permCongr_apply, eqv.symm_apply_apply]
    cases w with
    | inl i => exact horb₁ i
    | inr j => exact horb₂ j
  rw [heq, cycleType_permCongr, cycleType_sumCongr,
    cycleType_finRotate_of_le (by omega), cycleType_finRotate_of_le (by omega)]
  rfl

private lemma finRotate_val {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    (finRotate m j).1 = if j.1 + 1 = m then 0 else j.1 + 1 := by
  rcases m with _ | m'
  · omega
  · rw [coe_finRotate]
    by_cases hlast : j = Fin.last m'
    · subst hlast
      simp
    · have hne : j.1 + 1 ≠ m' + 1 := by
        intro h
        apply hlast
        ext
        simp
        omega
      simp only [hlast, hne, ↓reduceIte]

/-! ## 3. Elementary Interval Shift, Interval Reflection, and 4-Cycle Primitives -/

/-- Cyclic shift `(lo, lo + 1, ..., hi)` on `Fin m`, fixing indices outside `[lo, hi]`. -/
def shiftRange (m lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < m) : Perm (Fin m) where
  toFun i :=
    ⟨if i.1 < lo ∨ hi < i.1 then i.1 else if i.1 = hi then lo else i.1 + 1,
      by have := i.2; split_ifs <;> omega⟩
  invFun i :=
    ⟨if i.1 < lo ∨ hi < i.1 then i.1 else if i.1 = lo then hi else i.1 - 1,
      by have := i.2; split_ifs <;> omega⟩
  left_inv i := by have := i.2; ext; dsimp; split_ifs <;> omega
  right_inv i := by have := i.2; ext; dsimp; split_ifs <;> omega

private lemma shiftRange_val {m lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < m) (i : Fin m) :
    (shiftRange m lo hi hlo hhi i).1 =
      if i.1 < lo ∨ hi < i.1 then i.1 else if i.1 = hi then lo else i.1 + 1 := rfl

private lemma shiftRange_inv_val {m lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < m) (i : Fin m) :
    ((shiftRange m lo hi hlo hhi)⁻¹ i).1 =
      if i.1 < lo ∨ hi < i.1 then i.1 else if i.1 = lo then hi else i.1 - 1 := rfl

private lemma shiftRange_pow_outside {m lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < m)
    (t : ℕ) (i : Fin m) (hout : i.1 < lo ∨ hi < i.1) :
    ((shiftRange m lo hi hlo hhi) ^ t) i = i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    ext
    rw [shiftRange_val]
    simp [hout]

private lemma shiftRange_pow_from_lo {m lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < m)
    {t : ℕ} (ht : t ≤ hi - lo) :
    ((shiftRange m lo hi hlo hhi) ^ t) ⟨lo, by omega⟩ = ⟨lo + t, by omega⟩ := by
  induction t with
  | zero => ext; simp
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega)]
    ext
    rw [shiftRange_val]
    dsimp
    split_ifs <;> omega

private lemma shiftRange_pow_len_eq_one (m lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < m) :
    (shiftRange m lo hi hlo hhi) ^ (hi - lo + 1) = 1 := by
  let σ := shiftRange m lo hi hlo hhi
  have hbase : (σ ^ (hi - lo + 1)) ⟨lo, by omega⟩ = ⟨lo, by omega⟩ := by
    dsimp [σ]
    rw [pow_succ', Perm.mul_apply, shiftRange_pow_from_lo hlo hhi le_rfl]
    ext
    rw [shiftRange_val]
    dsimp
    split_ifs <;> omega
  apply Equiv.ext
  intro i
  have hi_lt := i.2
  by_cases hout : i.1 < lo ∨ hi < i.1
  · rw [shiftRange_pow_outside hlo hhi _ _ hout, Perm.one_apply]
  · have hin : lo ≤ i.1 ∧ i.1 ≤ hi := by omega
    have hi_eq : i = (σ ^ (i.1 - lo)) ⟨lo, by omega⟩ := by
      dsimp [σ]
      rw [shiftRange_pow_from_lo hlo hhi (by omega)]
      ext; dsimp; omega
    rw [Perm.one_apply]
    change (σ ^ (hi - lo + 1)) i = i
    rw [hi_eq, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hbase]

/-- Order-2 reflection on `[lo, hi]` inside `Fin m`, mapping `i ↦ lo + hi - i` on `[lo, hi]`. -/
def reflectRange (m lo hi : ℕ) (hhi : hi < m) : Perm (Fin m) where
  toFun i := ⟨if lo ≤ i.1 ∧ i.1 ≤ hi then lo + hi - i.1 else i.1,
    by have := i.2; split_ifs <;> omega⟩
  invFun i := ⟨if lo ≤ i.1 ∧ i.1 ≤ hi then lo + hi - i.1 else i.1,
    by have := i.2; split_ifs <;> omega⟩
  left_inv i := by have := i.2; ext; dsimp; split_ifs <;> omega
  right_inv i := by have := i.2; ext; dsimp; split_ifs <;> omega

private lemma reflectRange_val {m lo hi : ℕ} (hhi : hi < m) (i : Fin m) :
    (reflectRange m lo hi hhi i).1 =
      if lo ≤ i.1 ∧ i.1 ≤ hi then lo + hi - i.1 else i.1 := rfl

private lemma reflectRange_inv {m lo hi : ℕ} (hhi : hi < m) :
    (reflectRange m lo hi hhi)⁻¹ = reflectRange m lo hi hhi := by
  ext i; rfl

private lemma reflectRange_sq {m lo hi : ℕ} (hhi : hi < m) :
    (reflectRange m lo hi hhi) ^ 2 = 1 := by
  ext i
  have := i.2
  simp only [sq, Perm.mul_apply, Perm.one_apply, reflectRange_val]
  split_ifs <;> omega

private lemma reflectRange_eq_one_of_le {m lo hi : ℕ} (hhi : hi < m) (h : hi ≤ lo) :
    reflectRange m lo hi hhi = 1 := by
  ext i
  have := i.2
  rw [Perm.one_apply, reflectRange_val]
  split_ifs <;> omega

private lemma reflectRange_peel {m lo hi : ℕ} (hhi : hi < m) (hlt : lo < hi) :
    reflectRange m lo hi hhi =
      Equiv.swap ⟨lo, by omega⟩ ⟨hi, hhi⟩ * reflectRange m (lo + 1) (hi - 1) (by omega) := by
  ext i
  have := i.2
  rw [Perm.mul_apply]
  by_cases h1 : i.1 = lo
  · have hr : reflectRange m (lo + 1) (hi - 1) (by omega) i = ⟨lo, by omega⟩ := by
      ext; rw [reflectRange_val]; dsimp; split_ifs <;> omega
    rw [hr, Equiv.swap_apply_left, reflectRange_val]
    dsimp; split_ifs <;> omega
  · by_cases h2 : i.1 = hi
    · have hr : reflectRange m (lo + 1) (hi - 1) (by omega) i = ⟨hi, hhi⟩ := by
        ext; rw [reflectRange_val]; dsimp; split_ifs <;> omega
      rw [hr, Equiv.swap_apply_right, reflectRange_val]
      dsimp; split_ifs <;> omega
    · have hr_ne1 : reflectRange m (lo + 1) (hi - 1) (by omega) i ≠ ⟨lo, by omega⟩ := by
        intro hc
        have hv := congrArg Fin.val hc
        rw [reflectRange_val] at hv
        dsimp at hv
        split_ifs at hv <;> omega
      have hr_ne2 : reflectRange m (lo + 1) (hi - 1) (by omega) i ≠ ⟨hi, hhi⟩ := by
        intro hc
        have hv := congrArg Fin.val hc
        rw [reflectRange_val] at hv
        dsimp at hv
        split_ifs at hv <;> omega
      rw [Equiv.swap_apply_of_ne_of_ne hr_ne1 hr_ne2, reflectRange_val, reflectRange_val]
      split_ifs <;> omega

private lemma sign_reflectRange (m : ℕ) :
    ∀ d lo hi (hhi : hi < m), hi - lo ≤ d →
      Perm.sign (reflectRange m lo hi hhi) = (-1 : ℤˣ) ^ ((hi + 1 - lo) / 2) := by
  intro d
  induction d with
  | zero =>
    intro lo hi hhi hd
    rw [reflectRange_eq_one_of_le hhi (by omega), map_one]
    have h0 : (hi + 1 - lo) / 2 = 0 := by omega
    rw [h0, pow_zero]
  | succ d ih =>
    intro lo hi hhi hd
    by_cases hlt : lo < hi
    · rw [reflectRange_peel hhi hlt, map_mul,
        Perm.sign_swap (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
        ih (lo + 1) (hi - 1) (by omega) (by omega)]
      have hdiv : (hi + 1 - lo) / 2 = (hi - 1 + 1 - (lo + 1)) / 2 + 1 := by omega
      rw [hdiv, pow_succ', mul_comm]
    · rw [reflectRange_eq_one_of_le hhi (by omega), map_one]
      have h0 : (hi + 1 - lo) / 2 = 0 := by omega
      rw [h0, pow_zero]

/-- Explicit 4-cycle `(p₀, p₁, p₂, p₃)` built as a product of 3 transpositions. -/
def fourCycle {m : ℕ} (p₀ p₁ p₂ p₃ : Fin m) : Perm (Fin m) :=
  Equiv.swap p₀ p₁ * Equiv.swap p₁ p₂ * Equiv.swap p₂ p₃

private lemma fourCycle_sign {m : ℕ} {p₀ p₁ p₂ p₃ : Fin m}
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) :
    Perm.sign (fourCycle p₀ p₁ p₂ p₃) = -1 := by
  simp [fourCycle, Perm.sign_swap h01, Perm.sign_swap h12, Perm.sign_swap h23]

private lemma fourCycle_apply {m : ℕ} {p₀ p₁ p₂ p₃ : Fin m}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) (i : Fin m) :
    fourCycle p₀ p₁ p₂ p₃ i =
      if i = p₀ then p₁ else if i = p₁ then p₂ else if i = p₂ then p₃
      else if i = p₃ then p₀ else i := by
  dsimp [fourCycle]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma fourCycle_inv_eq {m : ℕ} {p₀ p₁ p₂ p₃ : Fin m}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (fourCycle p₀ p₁ p₂ p₃)⁻¹ = fourCycle p₃ p₂ p₁ p₀ := by
  apply mul_left_cancel (a := fourCycle p₀ p₁ p₂ p₃)
  rw [mul_inv_cancel]
  ext i
  rw [Perm.mul_apply, Perm.one_apply,
    fourCycle_apply h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm,
    fourCycle_apply h01 h02 h03 h12 h13 h23]
  split_ifs <;> simp_all

private lemma fourCycle_val {m : ℕ} {p₀ p₁ p₂ p₃ : Fin m}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) (i : Fin m) :
    (fourCycle p₀ p₁ p₂ p₃ i).1 =
      if i.1 = p₀.1 then p₁.1 else if i.1 = p₁.1 then p₂.1
      else if i.1 = p₂.1 then p₃.1 else if i.1 = p₃.1 then p₀.1 else i.1 := by
  rw [fourCycle_apply h01 h02 h03 h12 h13 h23]
  simp only [← Fin.ext_iff]
  split_ifs <;> rfl

private lemma fourCycle_pow_four {m : ℕ} {p₀ p₁ p₂ p₃ : Fin m}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (fourCycle p₀ p₁ p₂ p₃) ^ 4 = 1 := by
  have hf := fourCycle_apply h01 h02 h03 h12 h13 h23
  have h0 : fourCycle p₀ p₁ p₂ p₃ p₀ = p₁ := by rw [hf]; simp
  have h1 : fourCycle p₀ p₁ p₂ p₃ p₁ = p₂ := by rw [hf]; split_ifs <;> simp_all
  have h2 : fourCycle p₀ p₁ p₂ p₃ p₂ = p₃ := by rw [hf]; split_ifs <;> simp_all
  have h3 : fourCycle p₀ p₁ p₂ p₃ p₃ = p₀ := by rw [hf]; split_ifs <;> simp_all
  apply Equiv.ext
  intro i
  by_cases hi0 : i = p₀
  · subst hi0; simp [pow_succ, Perm.mul_apply, h0, h1, h2, h3]
  · by_cases hi1 : i = p₁
    · subst hi1; simp [pow_succ, Perm.mul_apply, h0, h1, h2, h3]
    · by_cases hi2 : i = p₂
      · subst hi2; simp [pow_succ, Perm.mul_apply, h0, h1, h2, h3]
      · by_cases hi3 : i = p₃
        · subst hi3; simp [pow_succ, Perm.mul_apply, h0, h1, h2, h3]
        · have hfix : fourCycle p₀ p₁ p₂ p₃ i = i := by rw [hf]; simp [hi0, hi1, hi2, hi3]
          simp [pow_succ, Perm.mul_apply, hfix]

/-! ## 4. The Six Closed-Form Block Constructions -/

/-- Block 1: Odd cycle `2k + 1` (`k ≥ 1`), dihedral reflection (`sign y = (-1)^k`). -/
private lemma oddBlock_dihedral (k : ℕ) (hk : 1 ≤ k) :
    BlockSpec (2 * k + 1) ((-1 : ℤˣ) ^ k) {2 * k + 1} := by
  let x : Perm (Fin (2 * k + 1)) := shiftRange (2 * k + 1) 0 (2 * k) (by omega) (by omega)
  let y : Perm (Fin (2 * k + 1)) := reflectRange (2 * k + 1) 1 (2 * k) (by omega)
  refine ⟨⟨x, y, ⟨2 * k + 1, ⟨k, rfl⟩, ?_⟩, ?_, ?_, ?_⟩⟩
  · simpa [x] using shiftRange_pow_len_eq_one (2 * k + 1) 0 (2 * k) (by omega) (by omega)
  · exact pow_four_of_sq_eq_one (reflectRange_sq (by omega))
  · rw [sign_reflectRange (2 * k + 1) (2 * k) 1 (2 * k) (by omega) (by omega)]
    have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hdiv]
  · let e : Fin (2 * k + 1) → Fin (2 * k + 1) :=
      fun j => ⟨if j.1 ≤ k then 2 * j.1 else 2 * j.1 - (2 * k + 1),
        by have := j.2; split_ifs <;> omega⟩
    have hinj : Function.Injective e := by
      intro u v huv
      have := u.2; have := v.2
      have hv : (if u.1 ≤ k then 2 * u.1 else 2 * u.1 - (2 * k + 1)) =
        (if v.1 ≤ k then 2 * v.1 else 2 * v.1 - (2 * k + 1)) := congrArg Fin.val huv
      ext
      split_ifs at hv <;> omega
    refine cycleType_eq_single_of_orbit (by omega) ⁅x, y⁆ e hinj fun j => ?_
    ext
    simp only [commutatorElement_def, Perm.mul_apply]
    set z₀ := e j; set z₁ := y⁻¹ z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
    set rj := finRotate (2 * k + 1) j
    have hz₀ : z₀.1 = if j.1 ≤ k then 2 * j.1 else 2 * j.1 - (2 * k + 1) := rfl
    have herj : (e rj).1 = if rj.1 ≤ k then 2 * rj.1 else 2 * rj.1 - (2 * k + 1) := rfl
    rw [herj]
    have hrot : rj.1 = if j.1 + 1 = 2 * k + 1 then 0 else j.1 + 1 := finRotate_val (by omega) j
    have h1 : z₁.1 = if 1 ≤ z₀.1 ∧ z₀.1 ≤ 2 * k then 1 + 2 * k - z₀.1 else z₀.1 := by
      change ((reflectRange (2 * k + 1) 1 (2 * k) _)⁻¹ z₀).1 = _
      rw [reflectRange_inv, reflectRange_val]
    have h2 : z₂.1 = _ :=
      shiftRange_inv_val (m := 2 * k + 1) (lo := 0) (hi := 2 * k) (by omega) (by omega) z₁
    have h3 : z₃.1 = _ :=
      reflectRange_val (m := 2 * k + 1) (lo := 1) (hi := 2 * k) (by omega) z₂
    have h4 : z₄.1 = _ :=
      shiftRange_val (m := 2 * k + 1) (lo := 0) (hi := 2 * k) (by omega) (by omega) z₃
    have := j.2; have := rj.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
    clear_value z₀ z₁ z₂ z₃ z₄ rj
    clear herj hinj e y x
    split_ifs at hz₀ hrot
    all_goals (split_ifs at h1 <;> try omega)
    all_goals (split_ifs at h2 <;> try omega)
    all_goals (split_ifs at h3 <;> try omega)
    all_goals (split_ifs at h4 <;> try omega)
    all_goals (split_ifs <;> omega)

set_option maxHeartbeats 800000 in
/-- Block 2: Odd cycle `2k + 1` (`k ≥ 2`), 4-cycle + reflection (`sign y = -(-1)^k`). -/
private lemma oddBlock_opposite (k : ℕ) (hk : 2 ≤ k) :
    BlockSpec (2 * k + 1) (-((-1 : ℤˣ) ^ k)) {2 * k + 1} := by
  let x : Perm (Fin (2 * k + 1)) := shiftRange (2 * k + 1) 2 (2 * k) (by omega) (by omega)
  let p₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  let p₁ : Fin (2 * k + 1) := ⟨2, by omega⟩
  let p₂ : Fin (2 * k + 1) := ⟨1, by omega⟩
  let p₃ : Fin (2 * k + 1) := ⟨3, by omega⟩
  have hp01 : p₀ ≠ p₁ := fun h => by have := congrArg Fin.val h; dsimp [p₀, p₁] at this; omega
  have hp02 : p₀ ≠ p₂ := fun h => by have := congrArg Fin.val h; dsimp [p₀, p₂] at this; omega
  have hp03 : p₀ ≠ p₃ := fun h => by have := congrArg Fin.val h; dsimp [p₀, p₃] at this; omega
  have hp12 : p₁ ≠ p₂ := fun h => by have := congrArg Fin.val h; dsimp [p₁, p₂] at this; omega
  have hp13 : p₁ ≠ p₃ := fun h => by have := congrArg Fin.val h; dsimp [p₁, p₃] at this; omega
  have hp23 : p₂ ≠ p₃ := fun h => by have := congrArg Fin.val h; dsimp [p₂, p₃] at this; omega
  let c4 : Perm (Fin (2 * k + 1)) := fourCycle p₀ p₁ p₂ p₃
  let r : Perm (Fin (2 * k + 1)) :=
    if 5 ≤ 2 * k then reflectRange (2 * k + 1) 5 (2 * k) (by omega) else 1
  let y : Perm (Fin (2 * k + 1)) := c4 * r
  have hc4_val : ∀ i : Fin (2 * k + 1), (c4 i).1 =
      if i.1 = 0 then 2 else if i.1 = 2 then 1 else if i.1 = 1 then 3
      else if i.1 = 3 then 0 else i.1 :=
    fun i => fourCycle_val hp01 hp02 hp03 hp12 hp13 hp23 i
  have hc4_inv_val : ∀ i : Fin (2 * k + 1), (c4⁻¹ i).1 =
      if i.1 = 0 then 3 else if i.1 = 3 then 1 else if i.1 = 1 then 2
      else if i.1 = 2 then 0 else i.1 := by
    intro i
    have hinv := fourCycle_inv_eq hp01 hp02 hp03 hp12 hp13 hp23
    have hv := fourCycle_val hp23.symm hp13.symm hp03.symm hp12.symm hp02.symm hp01.symm i
    change ((fourCycle p₀ p₁ p₂ p₃)⁻¹ i).1 = _
    rw [hinv, hv]
    rw [show p₀.1 = 0 from rfl, show p₁.1 = 2 from rfl,
      show p₂.1 = 1 from rfl, show p₃.1 = 3 from rfl]
    split_ifs <;> omega
  have hr_val : ∀ i : Fin (2 * k + 1),
      (r i).1 = if 5 ≤ i.1 ∧ i.1 ≤ 2 * k then 2 * k + 5 - i.1 else i.1 := by
    intro i
    have := i.2
    by_cases h5 : 5 ≤ 2 * k
    · have hr_eq : r = reflectRange (2 * k + 1) 5 (2 * k) (by omega) := by simp [r, h5]
      rw [hr_eq, reflectRange_val]; split_ifs <;> omega
    · have hr_eq : r = 1 := by simp [r, h5]
      rw [hr_eq, Perm.one_apply]; split_ifs <;> omega
  have hr_sq : r ^ 2 = 1 := by
    by_cases h5 : 5 ≤ 2 * k
    · have hr_eq : r = reflectRange (2 * k + 1) 5 (2 * k) (by omega) := by simp [r, h5]
      rw [hr_eq]; exact reflectRange_sq (by omega)
    · have hr_eq : r = 1 := by simp [r, h5]
      rw [hr_eq]; simp
  have hr_inv : r⁻¹ = r := by
    apply mul_left_cancel (a := r)
    rw [mul_inv_cancel, ← sq, hr_sq]
  have hcomm_c4_r : Commute c4 r := by
    change c4 * r = r * c4
    ext i
    simp only [Perm.mul_apply]
    set ri := r i; set ci := c4 i; set cri := c4 ri; set rci := r ci
    have h2 : ri.1 = _ := hr_val i
    have h1 : cri.1 = _ := hc4_val ri
    have h4 : ci.1 = _ := hc4_val i
    have h3 : rci.1 = _ := hr_val ci
    have := i.2; have := ri.2; have := ci.2; have := cri.2; have := rci.2
    clear_value ri ci cri rci
    clear hc4_val hc4_inv_val hr_val hr_sq hr_inv hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃ c4 r y x
    split_ifs at h2
    all_goals (split_ifs at h1 <;> try omega)
    all_goals (split_ifs at h4 <;> try omega)
    all_goals (split_ifs at h3 <;> omega)
  have hy_val : ∀ z : Fin (2 * k + 1), (y z).1 =
      if z.1 = 0 then 2 else if z.1 = 2 then 1 else if z.1 = 1 then 3
      else if z.1 = 3 then 0 else if 5 ≤ z.1 ∧ z.1 ≤ 2 * k then 2 * k + 5 - z.1 else z.1 := by
    intro z
    have hyz : (y z).1 = (c4 (r z)).1 := rfl
    rw [hyz]
    set rz := r z; set crz := c4 rz
    have h2 : rz.1 = _ := hr_val z
    have h1 : crz.1 = _ := hc4_val rz
    have := z.2; have := rz.2; have := crz.2
    clear_value rz crz
    clear hyz hcomm_c4_r hc4_val hc4_inv_val hr_val hr_sq hr_inv hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃ c4 r y x
    split_ifs at h2
    all_goals (split_ifs at h1 <;> try omega)
    all_goals (split_ifs <;> omega)
  have hy_inv_val : ∀ z : Fin (2 * k + 1), (y⁻¹ z).1 =
      if z.1 = 0 then 3 else if z.1 = 3 then 1 else if z.1 = 1 then 2
      else if z.1 = 2 then 0 else if 5 ≤ z.1 ∧ z.1 ≤ 2 * k then 2 * k + 5 - z.1 else z.1 := by
    intro z
    have hyi : y⁻¹ = r * c4⁻¹ := by rw [mul_inv_rev, hr_inv]
    rw [hyi, Perm.mul_apply]
    set cz := c4⁻¹ z; set rcz := r cz
    have h2 : cz.1 = _ := hc4_inv_val z
    have h1 : rcz.1 = _ := hr_val cz
    have := z.2; have := cz.2; have := rcz.2
    clear_value cz rcz
    clear hyi hy_val hcomm_c4_r hc4_val hc4_inv_val hr_val hr_sq hr_inv hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃ c4 r y x
    split_ifs at h2
    all_goals (split_ifs at h1 <;> try omega)
    all_goals (split_ifs <;> omega)
  refine ⟨⟨x, y, ⟨2 * k - 1, ⟨k - 1, by omega⟩, ?_⟩, ?_, ?_, ?_⟩⟩
  · have hlen : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    rw [← hlen]
    exact shiftRange_pow_len_eq_one (2 * k + 1) 2 (2 * k) (by omega) (by omega)
  · rw [hcomm_c4_r.mul_pow, fourCycle_pow_four hp01 hp02 hp03 hp12 hp13 hp23,
      pow_four_of_sq_eq_one hr_sq, one_mul]
  · rw [map_mul, fourCycle_sign hp01 hp12 hp23]
    dsimp [r]
    split_ifs with h5
    · rw [sign_reflectRange (2 * k + 1) (2 * k) 5 (2 * k) (by omega) (by omega)]
      have hdiv : k = (2 * k + 1 - 5) / 2 + 2 := by omega
      conv_rhs => rw [hdiv, pow_add]
      simp
    · have hk2 : k = 2 := by omega
      subst hk2; decide
  · let e : Fin (2 * k + 1) → Fin (2 * k + 1) := fun j =>
      ⟨if j.1 = 0 then 0 else if j.1 = 1 then 1
        else if j.1 < k then 6 + 2 * (j.1 - 2)
        else if j.1 < 2 * k - 2 then 5 + 2 * (j.1 - k)
        else 2 + (j.1 - (2 * k - 2)), by have := j.2; split_ifs <;> omega⟩
    have hinj : Function.Injective e := by
      intro u v huv
      have := u.2; have := v.2
      have hv : (if u.1 = 0 then 0 else if u.1 = 1 then 1
          else if u.1 < k then 6 + 2 * (u.1 - 2)
          else if u.1 < 2 * k - 2 then 5 + 2 * (u.1 - k)
          else 2 + (u.1 - (2 * k - 2))) =
        (if v.1 = 0 then 0 else if v.1 = 1 then 1
          else if v.1 < k then 6 + 2 * (v.1 - 2)
          else if v.1 < 2 * k - 2 then 5 + 2 * (v.1 - k)
          else 2 + (v.1 - (2 * k - 2))) := congrArg Fin.val huv
      ext
      split_ifs at hv <;> omega
    refine cycleType_eq_single_of_orbit (by omega) ⁅x, y⁆ e hinj fun j => ?_
    ext
    simp only [commutatorElement_def, Perm.mul_apply]
    set z₀ := e j; set z₁ := y⁻¹ z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
    set rj := finRotate (2 * k + 1) j
    have hz₀ : z₀.1 = if j.1 = 0 then 0 else if j.1 = 1 then 1
        else if j.1 < k then 6 + 2 * (j.1 - 2)
        else if j.1 < 2 * k - 2 then 5 + 2 * (j.1 - k)
        else 2 + (j.1 - (2 * k - 2)) := rfl
    have herj : (e rj).1 = if rj.1 = 0 then 0 else if rj.1 = 1 then 1
        else if rj.1 < k then 6 + 2 * (rj.1 - 2)
        else if rj.1 < 2 * k - 2 then 5 + 2 * (rj.1 - k)
        else 2 + (rj.1 - (2 * k - 2)) := rfl
    rw [herj]
    have hrot : rj.1 = if j.1 + 1 = 2 * k + 1 then 0 else j.1 + 1 := finRotate_val (by omega) j
    have h1 : z₁.1 = _ := hy_inv_val z₀
    have h2 : z₂.1 = _ :=
      shiftRange_inv_val (m := 2 * k + 1) (lo := 2) (hi := 2 * k) (by omega) (by omega) z₁
    have h3 : z₃.1 = _ := hy_val z₂
    have h4 : z₄.1 = _ :=
      shiftRange_val (m := 2 * k + 1) (lo := 2) (hi := 2 * k) (by omega) (by omega) z₃
    have := j.2; have := rj.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
    clear_value z₀ z₁ z₂ z₃ z₄ rj
    clear herj hinj e hy_inv_val hy_val hcomm_c4_r hc4_val hc4_inv_val hr_val hr_sq hr_inv hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃ c4 r y x
    split_ifs at hz₀ hrot
    all_goals (split_ifs at h1 <;> try omega)
    all_goals (split_ifs at h2 <;> try omega)
    all_goals (split_ifs at h3 <;> try omega)
    all_goals (split_ifs at h4 <;> try omega)
    all_goals (split_ifs <;> omega)

/-- Combined odd-cycle dispatcher: every odd `2k + 1` (`k ≥ 1`) achieves `s = -1` for `k = 1` and
both `s ∈ {1, -1}` for `k ≥ 2`. -/
private lemma oddBlock (k : ℕ) (hk : 1 ≤ k) (s : ℤˣ) (hs : k = 1 → s = -1) :
    BlockSpec (2 * k + 1) s {2 * k + 1} := by
  by_cases hk1 : k = 1
  · subst hk1
    simpa [hs rfl] using oddBlock_dihedral 1 le_rfl
  · have hk2 : 2 ≤ k := by omega
    by_cases hmatch : s = (-1 : ℤˣ) ^ k
    · subst hmatch; exact oddBlock_dihedral k hk
    · have hopp : s = -((-1 : ℤˣ) ^ k) := by
        rcases Int.units_eq_one_or s with rfl | rfl <;>
          rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with hp | hp <;>
          simp_all
      subst hopp
      exact oddBlock_opposite k hk2

/-- Block 3: Equal even-cycle pair `(2a, 2a)` (`a ≥ 1`), full reflection (`sign y = 1`). -/
private lemma evenPair_eq_pos (a : ℕ) (ha : 1 ≤ a) :
    BlockSpec (2 * a + 2 * a) 1 {2 * a, 2 * a} := by
  let x : Perm (Fin (2 * a + 2 * a)) :=
    shiftRange (2 * a + 2 * a) 1 (2 * a + 2 * a - 1) (by omega) (by omega)
  let y : Perm (Fin (2 * a + 2 * a)) :=
    reflectRange (2 * a + 2 * a) 0 (2 * a + 2 * a - 1) (by omega)
  refine ⟨⟨x, y, ⟨2 * a + 2 * a - 1, ⟨2 * a - 1, by omega⟩, ?_⟩, ?_, ?_, ?_⟩⟩
  · have hlen : (2 * a + 2 * a - 1) - 1 + 1 = 2 * a + 2 * a - 1 := by omega
    rw [← hlen]
    exact shiftRange_pow_len_eq_one (2 * a + 2 * a) 1 (2 * a + 2 * a - 1) (by omega) (by omega)
  · exact pow_four_of_sq_eq_one (reflectRange_sq (by omega))
  · rw [sign_reflectRange (2 * a + 2 * a) (4 * a) 0 (2 * a + 2 * a - 1) (by omega) (by omega)]
    have hdiv : (2 * a + 2 * a - 1 + 1 - 0) / 2 = 2 * a := by omega
    rw [hdiv, pow_mul]
    simp
  · let e₁ : Fin (2 * a) → Fin (2 * a + 2 * a) := fun j => ⟨2 * j.1, by have := j.2; omega⟩
    let e₂ : Fin (2 * a) → Fin (2 * a + 2 * a) := fun j => ⟨2 * j.1 + 1, by have := j.2; omega⟩
    have hinj₁ : Function.Injective e₁ := fun u v h => by
      have hv := congrArg Fin.val h; dsimp [e₁] at hv; ext; omega
    have hinj₂ : Function.Injective e₂ := fun u v h => by
      have hv := congrArg Fin.val h; dsimp [e₂] at hv; ext; omega
    have hdisj : ∀ i j, e₁ i ≠ e₂ j := fun i j h => by
      have hv := congrArg Fin.val h; dsimp [e₁, e₂] at hv; omega
    refine cycleType_eq_pair_of_orbit ha ha rfl ⁅x, y⁆ e₁ e₂ hinj₁ hinj₂ hdisj ?_ ?_
    · intro i
      ext
      simp only [commutatorElement_def, Perm.mul_apply]
      set z₀ := e₁ i; set z₁ := y⁻¹ z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
      set ri := finRotate (2 * a) i
      have hz₀ : z₀.1 = 2 * i.1 := rfl
      have heri : (e₁ ri).1 = 2 * ri.1 := rfl
      rw [heri]
      have hrot : ri.1 = if i.1 + 1 = 2 * a then 0 else i.1 + 1 := finRotate_val (by omega) i
      have h1 : z₁.1 = if 0 ≤ z₀.1 ∧ z₀.1 ≤ 2 * a + 2 * a - 1 then 0 + (2 * a + 2 * a - 1) - z₀.1 else z₀.1 := by
        change ((reflectRange _ _ _ _)⁻¹ z₀).1 = _; rw [reflectRange_inv, reflectRange_val]
      have h2 : z₂.1 = _ :=
        shiftRange_inv_val (m := 2 * a + 2 * a) (lo := 1) (hi := 2 * a + 2 * a - 1) (by omega) (by omega) z₁
      have h3 : z₃.1 = _ :=
        reflectRange_val (m := 2 * a + 2 * a) (lo := 0) (hi := 2 * a + 2 * a - 1) (by omega) z₂
      have h4 : z₄.1 = _ :=
        shiftRange_val (m := 2 * a + 2 * a) (lo := 1) (hi := 2 * a + 2 * a - 1) (by omega) (by omega) z₃
      have := i.2; have := ri.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
      clear_value z₀ z₁ z₂ z₃ z₄ ri
      clear heri hdisj hinj₂ hinj₁ e₂ e₁ y x
      split_ifs at hrot
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h2 <;> try omega)
      all_goals (split_ifs at h3 <;> try omega)
      all_goals (split_ifs at h4 <;> omega)
    · intro j
      ext
      simp only [commutatorElement_def, Perm.mul_apply]
      set z₀ := e₂ j; set z₁ := y⁻¹ z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
      set rj := finRotate (2 * a) j
      have hz₀ : z₀.1 = 2 * j.1 + 1 := rfl
      have herj : (e₂ rj).1 = 2 * rj.1 + 1 := rfl
      rw [herj]
      have hrot : rj.1 = if j.1 + 1 = 2 * a then 0 else j.1 + 1 := finRotate_val (by omega) j
      have h1 : z₁.1 = if 0 ≤ z₀.1 ∧ z₀.1 ≤ 2 * a + 2 * a - 1 then 0 + (2 * a + 2 * a - 1) - z₀.1 else z₀.1 := by
        change ((reflectRange _ _ _ _)⁻¹ z₀).1 = _; rw [reflectRange_inv, reflectRange_val]
      have h2 : z₂.1 = _ :=
        shiftRange_inv_val (m := 2 * a + 2 * a) (lo := 1) (hi := 2 * a + 2 * a - 1) (by omega) (by omega) z₁
      have h3 : z₃.1 = _ :=
        reflectRange_val (m := 2 * a + 2 * a) (lo := 0) (hi := 2 * a + 2 * a - 1) (by omega) z₂
      have h4 : z₄.1 = _ :=
        shiftRange_val (m := 2 * a + 2 * a) (lo := 1) (hi := 2 * a + 2 * a - 1) (by omega) (by omega) z₃
      have := j.2; have := rj.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
      clear_value z₀ z₁ z₂ z₃ z₄ rj
      clear herj hdisj hinj₂ hinj₁ e₂ e₁ y x
      split_ifs at hrot
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h2 <;> try omega)
      all_goals (split_ifs at h3 <;> try omega)
      all_goals (split_ifs at h4 <;> omega)

set_option maxHeartbeats 800000 in
/-- Block 4: Equal even-cycle pair `(2a, 2a)` (`a ≥ 2`), 3-interval reflection (`sign y = -1`). -/
private lemma evenPair_eq_neg (a : ℕ) (ha : 2 ≤ a) :
    BlockSpec (2 * a + 2 * a) (-1) {2 * a, 2 * a} := by
  let x : Perm (Fin (2 * a + 2 * a)) :=
    shiftRange (2 * a + 2 * a) 1 (2 * a + 2 * a - 1) (by omega) (by omega)
  let r₁ : Perm (Fin (2 * a + 2 * a)) :=
    if 1 ≤ (2 * a - 3) - 1 then reflectRange (2 * a + 2 * a) 1 ((2 * a - 3) - 1) (by omega) else 1
  let r₂ : Perm (Fin (2 * a + 2 * a)) :=
    reflectRange (2 * a + 2 * a) (2 * a - 2) (2 * a) (by omega)
  let r₃ : Perm (Fin (2 * a + 2 * a)) :=
    reflectRange (2 * a + 2 * a) (2 * a + 1) (4 * a - 2) (by omega)
  let sw : Perm (Fin (2 * a + 2 * a)) := Equiv.swap ⟨0, by omega⟩ ⟨2 * a - 3, by omega⟩
  let y : Perm (Fin (2 * a + 2 * a)) := sw * (r₁ * (r₂ * r₃))
  have hy_val : ∀ i : Fin (2 * a + 2 * a), (y i).1 =
      if i.1 = 0 then 2 * a - 3
      else if i.1 = 2 * a - 3 then 0
      else if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 * a - 3 then (2 * a - 3) - i.1
      else if 2 * a - 2 ≤ i.1 ∧ i.1 ≤ 2 * a then (4 * a - 2) - i.1
      else if 2 * a + 1 ≤ i.1 ∧ i.1 ≤ 4 * a - 2 then (6 * a - 1) - i.1
      else i.1 := by
    intro i
    have hr3 : ∀ z : Fin (2 * a + 2 * a), (r₃ z).1 =
        if 2 * a + 1 ≤ z.1 ∧ z.1 ≤ 4 * a - 2 then 2 * a + 1 + (4 * a - 2) - z.1 else z.1 :=
      fun z => reflectRange_val _ z
    have hr2 : ∀ z : Fin (2 * a + 2 * a), (r₂ z).1 =
        if 2 * a - 2 ≤ z.1 ∧ z.1 ≤ 2 * a then 2 * a - 2 + 2 * a - z.1 else z.1 :=
      fun z => reflectRange_val _ z
    have hr1 : ∀ z : Fin (2 * a + 2 * a), (r₁ z).1 =
        if 1 ≤ z.1 ∧ z.1 + 1 ≤ 2 * a - 3 then 1 + ((2 * a - 3) - 1) - z.1 else z.1 := by
      intro z
      have := z.2
      by_cases h1 : 1 ≤ (2 * a - 3) - 1
      · have hr1_eq : r₁ = reflectRange (2 * a + 2 * a) 1 ((2 * a - 3) - 1) (by omega) := by
          simp [r₁, h1]
        rw [hr1_eq, reflectRange_val]; split_ifs <;> omega
      · have hr1_eq : r₁ = 1 := by simp [r₁, h1]
        rw [hr1_eq, Perm.one_apply]; split_ifs <;> omega
    have hsw : ∀ z : Fin (2 * a + 2 * a),
        (sw z).1 = if z.1 = 0 then 2 * a - 3 else if z.1 = 2 * a - 3 then 0 else z.1 := by
      intro z
      dsimp [sw]
      by_cases h1 : z = ⟨0, by omega⟩
      · rw [h1, Equiv.swap_apply_left]; dsimp
      · by_cases h2 : z = ⟨2 * a - 3, by omega⟩
        · rw [h2, Equiv.swap_apply_right]; dsimp; split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have : z.1 ≠ 0 := fun h => h1 (Fin.ext h)
          have : z.1 ≠ 2 * a - 3 := fun h => h2 (Fin.ext h)
          split_ifs <;> omega
    have hyi : (y i).1 = (sw (r₁ (r₂ (r₃ i)))).1 := rfl
    rw [hyi]
    set w₃ := r₃ i; set w₂ := r₂ w₃; set w₁ := r₁ w₂; set w₀ := sw w₁
    have h_3 : w₃.1 = _ := hr3 i
    have h_2 : w₂.1 = _ := hr2 w₃
    have h_1 : w₁.1 = _ := hr1 w₂
    have h_0 : w₀.1 = _ := hsw w₁
    have := i.2; have := w₃.2; have := w₂.2; have := w₁.2; have := w₀.2
    clear_value w₃ w₂ w₁ w₀
    clear hyi hsw hr1 hr2 hr3 y sw r₃ r₂ r₁ x
    split_ifs at h_3
    all_goals (split_ifs at h_2 <;> try omega)
    all_goals (split_ifs at h_1 <;> try omega)
    all_goals (split_ifs at h_0 <;> try omega)
    all_goals (split_ifs <;> omega)
  have hy_sq : y ^ 2 = 1 := by
    ext i
    rw [sq, Perm.mul_apply, Perm.one_apply]
    set yi := y i; set yyi := y yi
    have h1 : yi.1 = _ := hy_val i
    have h2 : yyi.1 = _ := hy_val yi
    have := i.2; have := yi.2; have := yyi.2
    clear_value yi yyi
    clear hy_val y sw r₃ r₂ r₁ x
    split_ifs at h1
    all_goals (split_ifs at h2 <;> omega)
  have hy_inv : y⁻¹ = y := by
    apply mul_left_cancel (a := y)
    rw [mul_inv_cancel, ← sq, hy_sq]
  refine ⟨⟨x, y, ⟨2 * a + 2 * a - 1, ⟨2 * a - 1, by omega⟩, ?_⟩,
    pow_four_of_sq_eq_one hy_sq, ?_, ?_⟩⟩
  · have hlen : (2 * a + 2 * a - 1) - 1 + 1 = 2 * a + 2 * a - 1 := by omega
    rw [← hlen]
    exact shiftRange_pow_len_eq_one (2 * a + 2 * a) 1 (2 * a + 2 * a - 1) (by omega) (by omega)
  · rw [map_mul, map_mul, map_mul,
      Perm.sign_swap (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
      sign_reflectRange (2 * a + 2 * a) (2 * a) (2 * a - 2) (2 * a) (by omega) (by omega),
      sign_reflectRange (2 * a + 2 * a) (4 * a) (2 * a + 1) (4 * a - 2) (by omega) (by omega)]
    have hd2 : (2 * a + 1 - (2 * a - 2)) / 2 = 1 := by omega
    have hd3 : (4 * a - 2 + 1 - (2 * a + 1)) / 2 = a - 1 := by omega
    rw [hd2, hd3]
    dsimp [r₁]
    split_ifs with h1
    · rw [sign_reflectRange (2 * a + 2 * a) (4 * a) 1 ((2 * a - 3) - 1) (by omega) (by omega)]
      have hd1 : ((2 * a - 3) - 1 + 1 - 1) / 2 = a - 2 := by omega
      rw [hd1]
      have htot : (-1 : ℤˣ) * ((-1) ^ (a - 2) * ((-1) ^ 1 * (-1) ^ (a - 1))) =
          (-1 : ℤˣ) ^ (2 * (a - 1) + 1) := by
        have : (-1 : ℤˣ) * ((-1) ^ (a - 2) * ((-1) ^ 1 * (-1) ^ (a - 1))) =
            (-1 : ℤˣ) ^ 1 * (-1) ^ (a - 2) * (-1) ^ 1 * (-1) ^ (a - 1) := by
          simp [pow_one]
        rw [this, ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      rw [htot, pow_succ, pow_mul]
      simp
    · have ha2 : a = 2 := by omega
      subst ha2; decide
  · let e₁ : Fin (2 * a) → Fin (2 * a + 2 * a) := fun j =>
      ⟨if j.1 < a - 1 then 2 * j.1
        else if j.1 < 2 * a - 2 then 1 + 2 * (j.1 - (a - 1))
        else if j.1 = 2 * a - 2 then 2 * a - 2
        else 2 * a, by have := j.2; split_ifs <;> omega⟩
    let e₂ : Fin (2 * a) → Fin (2 * a + 2 * a) := fun j =>
      ⟨if j.1 < a + 1 then (2 * a - 1) + 2 * j.1
        else (2 * a + 2) + 2 * (j.1 - (a + 1)), by have := j.2; split_ifs <;> omega⟩
    have hinj₁ : Function.Injective e₁ := fun u v h => by
      have := u.2; have := v.2
      have hv : (if u.1 < a - 1 then 2 * u.1
          else if u.1 < 2 * a - 2 then 1 + 2 * (u.1 - (a - 1))
          else if u.1 = 2 * a - 2 then 2 * a - 2 else 2 * a) =
        (if v.1 < a - 1 then 2 * v.1
          else if v.1 < 2 * a - 2 then 1 + 2 * (v.1 - (a - 1))
          else if v.1 = 2 * a - 2 then 2 * a - 2 else 2 * a) := congrArg Fin.val h
      ext
      split_ifs at hv <;> omega
    have hinj₂ : Function.Injective e₂ := fun u v h => by
      have := u.2; have := v.2
      have hv : (if u.1 < a + 1 then (2 * a - 1) + 2 * u.1
          else (2 * a + 2) + 2 * (u.1 - (a + 1))) =
        (if v.1 < a + 1 then (2 * a - 1) + 2 * v.1
          else (2 * a + 2) + 2 * (v.1 - (a + 1))) := congrArg Fin.val h
      ext
      split_ifs at hv <;> omega
    have hdisj : ∀ i j, e₁ i ≠ e₂ j := fun i j h => by
      have := i.2; have := j.2
      have hv : (if i.1 < a - 1 then 2 * i.1
          else if i.1 < 2 * a - 2 then 1 + 2 * (i.1 - (a - 1))
          else if i.1 = 2 * a - 2 then 2 * a - 2 else 2 * a) =
        (if j.1 < a + 1 then (2 * a - 1) + 2 * j.1
          else (2 * a + 2) + 2 * (j.1 - (a + 1))) := congrArg Fin.val h
      split_ifs at hv <;> omega
    refine cycleType_eq_pair_of_orbit (by omega) (by omega) rfl ⁅x, y⁆ e₁ e₂ hinj₁ hinj₂ hdisj ?_ ?_
    · intro i
      ext
      simp only [commutatorElement_def, Perm.mul_apply]
      rw [hy_inv]
      set z₀ := e₁ i; set z₁ := y z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
      set ri := finRotate (2 * a) i
      have hz₀ : z₀.1 = if i.1 < a - 1 then 2 * i.1
          else if i.1 < 2 * a - 2 then 1 + 2 * (i.1 - (a - 1))
          else if i.1 = 2 * a - 2 then 2 * a - 2 else 2 * a := rfl
      have heri : (e₁ ri).1 = if ri.1 < a - 1 then 2 * ri.1
          else if ri.1 < 2 * a - 2 then 1 + 2 * (ri.1 - (a - 1))
          else if ri.1 = 2 * a - 2 then 2 * a - 2 else 2 * a := rfl
      rw [heri]
      have hrot : ri.1 = if i.1 + 1 = 2 * a then 0 else i.1 + 1 := finRotate_val (by omega) i
      have h1 : z₁.1 = _ := hy_val z₀
      have h2 : z₂.1 = _ :=
        shiftRange_inv_val (m := 2 * a + 2 * a) (lo := 1) (hi := 2 * a + 2 * a - 1) (by omega) (by omega) z₁
      have h3 : z₃.1 = _ := hy_val z₂
      have h4 : z₄.1 = _ :=
        shiftRange_val (m := 2 * a + 2 * a) (lo := 1) (hi := 2 * a + 2 * a - 1) (by omega) (by omega) z₃
      have := i.2; have := ri.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
      clear_value z₀ z₁ z₂ z₃ z₄ ri
      clear heri hdisj hinj₂ hinj₁ e₂ e₁ hy_inv hy_sq hy_val y sw r₃ r₂ r₁ x
      split_ifs at hz₀ hrot
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h2 <;> try omega)
      all_goals (split_ifs at h3 <;> try omega)
      all_goals (split_ifs at h4 <;> try omega)
      all_goals (split_ifs <;> omega)
    · intro j
      ext
      simp only [commutatorElement_def, Perm.mul_apply]
      rw [hy_inv]
      set z₀ := e₂ j; set z₁ := y z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
      set rj := finRotate (2 * a) j
      have hz₀ : z₀.1 = if j.1 < a + 1 then (2 * a - 1) + 2 * j.1
          else (2 * a + 2) + 2 * (j.1 - (a + 1)) := rfl
      have herj : (e₂ rj).1 = if rj.1 < a + 1 then (2 * a - 1) + 2 * rj.1
          else (2 * a + 2) + 2 * (rj.1 - (a + 1)) := rfl
      rw [herj]
      have hrot : rj.1 = if j.1 + 1 = 2 * a then 0 else j.1 + 1 := finRotate_val (by omega) j
      have h1 : z₁.1 = _ := hy_val z₀
      have h2 : z₂.1 = _ :=
        shiftRange_inv_val (m := 2 * a + 2 * a) (lo := 1) (hi := 2 * a + 2 * a - 1) (by omega) (by omega) z₁
      have h3 : z₃.1 = _ := hy_val z₂
      have h4 : z₄.1 = _ :=
        shiftRange_val (m := 2 * a + 2 * a) (lo := 1) (hi := 2 * a + 2 * a - 1) (by omega) (by omega) z₃
      have := j.2; have := rj.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
      clear_value z₀ z₁ z₂ z₃ z₄ rj
      clear herj hdisj hinj₂ hinj₁ e₂ e₁ hy_inv hy_sq hy_val y sw r₃ r₂ r₁ x
      split_ifs at hz₀ hrot
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h2 <;> try omega)
      all_goals (split_ifs at h3 <;> try omega)
      all_goals (split_ifs at h4 <;> try omega)
      all_goals (split_ifs <;> omega)

set_option maxHeartbeats 800000 in
/-- Block 5: Unequal even-cycle pair `(2a, 2b)` (`1 ≤ a < b`), involution (`sign y = (-1)^(a+b-1)`). -/
private lemma evenPair_lt_inv (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    BlockSpec (2 * a + 2 * b) ((-1 : ℤˣ) ^ (a + b - 1)) {2 * a, 2 * b} := by
  let x : Perm (Fin (2 * a + 2 * b)) :=
    shiftRange (2 * a + 2 * b) 1 (2 * a + 2 * b - 1) (by omega) (by omega)
  let r₁ : Perm (Fin (2 * a + 2 * b)) :=
    reflectRange (2 * a + 2 * b) 1 (4 * a - 1) (by omega)
  let r₂ : Perm (Fin (2 * a + 2 * b)) :=
    if 4 * a + 1 ≤ 2 * a + 2 * b - 2 then
      reflectRange (2 * a + 2 * b) (4 * a + 1) (2 * a + 2 * b - 2) (by omega)
    else 1
  let sw : Perm (Fin (2 * a + 2 * b)) := Equiv.swap ⟨0, by omega⟩ ⟨4 * a, by omega⟩
  let y : Perm (Fin (2 * a + 2 * b)) := sw * (r₁ * r₂)
  have hy_val : ∀ i : Fin (2 * a + 2 * b), (y i).1 =
      if i.1 = 0 then 4 * a
      else if i.1 = 4 * a then 0
      else if 1 ≤ i.1 ∧ i.1 ≤ 4 * a - 1 then 4 * a - i.1
      else if 4 * a + 1 ≤ i.1 ∧ i.1 ≤ 2 * a + 2 * b - 2 then (6 * a + 2 * b - 1) - i.1
      else i.1 := by
    intro i
    have hr2 : ∀ z : Fin (2 * a + 2 * b), (r₂ z).1 =
        if 4 * a + 1 ≤ z.1 ∧ z.1 ≤ 2 * a + 2 * b - 2 then (6 * a + 2 * b - 1) - z.1 else z.1 := by
      intro z
      have := z.2
      by_cases h2 : 4 * a + 1 ≤ 2 * a + 2 * b - 2
      · have hr2_eq : r₂ =
            reflectRange (2 * a + 2 * b) (4 * a + 1) (2 * a + 2 * b - 2) (by omega) := by
          simp [r₂, h2]
        rw [hr2_eq, reflectRange_val]; split_ifs <;> omega
      · have hr2_eq : r₂ = 1 := by simp [r₂, h2]
        rw [hr2_eq, Perm.one_apply]; split_ifs <;> omega
    have hr1 : ∀ z : Fin (2 * a + 2 * b), (r₁ z).1 =
        if 1 ≤ z.1 ∧ z.1 ≤ 4 * a - 1 then 4 * a - z.1 else z.1 := by
      intro z; have := z.2; dsimp [r₁]; rw [reflectRange_val]; split_ifs <;> omega
    have hsw : ∀ z : Fin (2 * a + 2 * b),
        (sw z).1 = if z.1 = 0 then 4 * a else if z.1 = 4 * a then 0 else z.1 := by
      intro z
      dsimp [sw]
      by_cases h1 : z = ⟨0, by omega⟩
      · rw [h1, Equiv.swap_apply_left]; dsimp
      · by_cases h2 : z = ⟨4 * a, by omega⟩
        · rw [h2, Equiv.swap_apply_right]; dsimp; split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have : z.1 ≠ 0 := fun h => h1 (Fin.ext h)
          have : z.1 ≠ 4 * a := fun h => h2 (Fin.ext h)
          split_ifs <;> omega
    have hyi : (y i).1 = (sw (r₁ (r₂ i))).1 := rfl
    rw [hyi]
    set w₂ := r₂ i; set w₁ := r₁ w₂; set w₀ := sw w₁
    have h_2 : w₂.1 = _ := hr2 i
    have h_1 : w₁.1 = _ := hr1 w₂
    have h_0 : w₀.1 = _ := hsw w₁
    have := i.2; have := w₂.2; have := w₁.2; have := w₀.2
    clear_value w₂ w₁ w₀
    clear hyi hsw hr1 hr2 y sw r₂ r₁ x
    split_ifs at h_2
    all_goals (split_ifs at h_1 <;> try omega)
    all_goals (split_ifs at h_0 <;> try omega)
    all_goals (split_ifs <;> omega)
  have hy_sq : y ^ 2 = 1 := by
    ext i
    rw [sq, Perm.mul_apply, Perm.one_apply]
    set yi := y i; set yyi := y yi
    have h1 : yi.1 = _ := hy_val i
    have h2 : yyi.1 = _ := hy_val yi
    have := i.2; have := yi.2; have := yyi.2
    clear_value yi yyi
    clear hy_val y sw r₂ r₁ x
    split_ifs at h1
    all_goals (split_ifs at h2 <;> omega)
  have hy_inv : y⁻¹ = y := by
    apply mul_left_cancel (a := y)
    rw [mul_inv_cancel, ← sq, hy_sq]
  refine ⟨⟨x, y, ⟨2 * a + 2 * b - 1, ⟨a + b - 1, by omega⟩, ?_⟩,
    pow_four_of_sq_eq_one hy_sq, ?_, ?_⟩⟩
  · have hlen : (2 * a + 2 * b - 1) - 1 + 1 = 2 * a + 2 * b - 1 := by omega
    rw [← hlen]
    exact shiftRange_pow_len_eq_one (2 * a + 2 * b) 1 (2 * a + 2 * b - 1) (by omega) (by omega)
  · rw [map_mul, map_mul,
      Perm.sign_swap (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
      sign_reflectRange (2 * a + 2 * b) (2 * a + 2 * b) 1 (4 * a - 1) (by omega) (by omega)]
    have hd1 : (4 * a - 1 + 1 - 1) / 2 = 2 * a - 1 := by omega
    rw [hd1]
    dsimp [r₂]
    split_ifs with h2
    · rw [sign_reflectRange (2 * a + 2 * b) (2 * a + 2 * b) (4 * a + 1) (2 * a + 2 * b - 2)
        (by omega) (by omega)]
      have hd2 : (2 * a + 2 * b - 2 + 1 - (4 * a + 1)) / 2 = b - a - 1 := by omega
      rw [hd2]
      have : (-1 : ℤˣ) * ((-1) ^ (2 * a - 1) * (-1) ^ (b - a - 1)) =
          (-1 : ℤˣ) ^ 1 * (-1) ^ (2 * a - 1) * (-1) ^ (b - a - 1) := by
        simp [pow_one]
      rw [this, ← pow_add, ← pow_add]
      congr 1; omega
    · have hb : b = a + 1 := by omega
      rw [map_one, mul_one, hb]
      have hexp : a + (a + 1) - 1 = (2 * a - 1) + 1 := by omega
      rw [hexp, pow_succ']
  · let e₁ : Fin (2 * a) → Fin (2 * a + 2 * b) := fun i => ⟨2 * i.1 + 1, by have := i.2; omega⟩
    let e₂ : Fin (2 * b) → Fin (2 * a + 2 * b) := fun j =>
      ⟨if j.1 ≤ 2 * a then 2 * j.1
        else if j.1 ≤ a + b then (4 * a + 1) + 2 * (j.1 - (2 * a + 1))
        else (4 * a + 2) + 2 * (j.1 - (a + b + 1)), by have := j.2; split_ifs <;> omega⟩
    have hinj₁ : Function.Injective e₁ := fun u v h => by
      have hv := congrArg Fin.val h; dsimp [e₁] at hv; ext; omega
    have hinj₂ : Function.Injective e₂ := fun u v h => by
      have := u.2; have := v.2
      have hv : (if u.1 ≤ 2 * a then 2 * u.1
          else if u.1 ≤ a + b then (4 * a + 1) + 2 * (u.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (u.1 - (a + b + 1))) =
        (if v.1 ≤ 2 * a then 2 * v.1
          else if v.1 ≤ a + b then (4 * a + 1) + 2 * (v.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (v.1 - (a + b + 1))) := congrArg Fin.val h
      ext
      split_ifs at hv <;> omega
    have hdisj : ∀ i j, e₁ i ≠ e₂ j := fun i j h => by
      have := i.2; have := j.2
      have hv : 2 * i.1 + 1 =
        (if j.1 ≤ 2 * a then 2 * j.1
          else if j.1 ≤ a + b then (4 * a + 1) + 2 * (j.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (j.1 - (a + b + 1))) := congrArg Fin.val h
      split_ifs at hv <;> omega
    refine cycleType_eq_pair_of_orbit ha (by omega) rfl ⁅x, y⁆ e₁ e₂ hinj₁ hinj₂ hdisj ?_ ?_
    · intro i
      ext
      simp only [commutatorElement_def, Perm.mul_apply]
      rw [hy_inv]
      set z₀ := e₁ i; set z₁ := y z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
      set ri := finRotate (2 * a) i
      have hz₀ : z₀.1 = 2 * i.1 + 1 := rfl
      have heri : (e₁ ri).1 = 2 * ri.1 + 1 := rfl
      rw [heri]
      have hrot : ri.1 = if i.1 + 1 = 2 * a then 0 else i.1 + 1 := finRotate_val (by omega) i
      have h1 : z₁.1 = _ := hy_val z₀
      have h2 : z₂.1 = _ :=
        shiftRange_inv_val (m := 2 * a + 2 * b) (lo := 1) (hi := 2 * a + 2 * b - 1) (by omega) (by omega) z₁
      have h3 : z₃.1 = _ := hy_val z₂
      have h4 : z₄.1 = _ :=
        shiftRange_val (m := 2 * a + 2 * b) (lo := 1) (hi := 2 * a + 2 * b - 1) (by omega) (by omega) z₃
      have := i.2; have := ri.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
      clear_value z₀ z₁ z₂ z₃ z₄ ri
      clear heri hdisj hinj₂ hinj₁ e₂ e₁ hy_inv hy_sq hy_val y sw r₂ r₁ x
      split_ifs at hrot
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h2 <;> try omega)
      all_goals (split_ifs at h3 <;> try omega)
      all_goals (split_ifs at h4 <;> omega)
    · intro j
      ext
      simp only [commutatorElement_def, Perm.mul_apply]
      rw [hy_inv]
      set z₀ := e₂ j; set z₁ := y z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
      set rj := finRotate (2 * b) j
      have hz₀ : z₀.1 = if j.1 ≤ 2 * a then 2 * j.1
          else if j.1 ≤ a + b then (4 * a + 1) + 2 * (j.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (j.1 - (a + b + 1)) := rfl
      have herj : (e₂ rj).1 = if rj.1 ≤ 2 * a then 2 * rj.1
          else if rj.1 ≤ a + b then (4 * a + 1) + 2 * (rj.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (rj.1 - (a + b + 1)) := rfl
      rw [herj]
      have hrot : rj.1 = if j.1 + 1 = 2 * b then 0 else j.1 + 1 := finRotate_val (by omega) j
      have h1 : z₁.1 = _ := hy_val z₀
      have h2 : z₂.1 = _ :=
        shiftRange_inv_val (m := 2 * a + 2 * b) (lo := 1) (hi := 2 * a + 2 * b - 1) (by omega) (by omega) z₁
      have h3 : z₃.1 = _ := hy_val z₂
      have h4 : z₄.1 = _ :=
        shiftRange_val (m := 2 * a + 2 * b) (lo := 1) (hi := 2 * a + 2 * b - 1) (by omega) (by omega) z₃
      have := j.2; have := rj.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
      clear_value z₀ z₁ z₂ z₃ z₄ rj
      clear herj hdisj hinj₂ hinj₁ e₂ e₁ hy_inv hy_sq hy_val y sw r₂ r₁ x
      split_ifs at hz₀ hrot
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h2 <;> try omega)
      all_goals (split_ifs at h3 <;> try omega)
      all_goals (split_ifs at h4 <;> try omega)
      all_goals (split_ifs <;> omega)

/-- Helper for Block 6: existence of the order-4 permutation `y` with `sign y = (-1)^(a+b)`. -/
private lemma evenPair_lt_four_y (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    ∃ y : Perm (Fin (2 * a + 2 * b)),
      y ^ 4 = 1 ∧
      Perm.sign y = (-1 : ℤˣ) ^ (a + b) ∧
      (∀ z : Fin (2 * a + 2 * b), (y z).1 =
        if z.1 = 0 then 2 * a - 1
        else if z.1 = 2 * a - 1 then 2 * a
        else if z.1 = 2 * a then 4 * a
        else if z.1 = 4 * a then 0
        else if (1 ≤ z.1 ∧ z.1 + 2 ≤ 2 * a) ∨ (2 * a + 2 ≤ z.1 ∧ z.1 ≤ 4 * a - 1) then 4 * a - z.1
        else if 4 * a + 1 ≤ z.1 ∧ z.1 ≤ 2 * a + 2 * b - 2 then (6 * a + 2 * b - 1) - z.1
        else z.1) ∧
      (∀ z : Fin (2 * a + 2 * b), (y⁻¹ z).1 =
        if z.1 = 0 then 4 * a
        else if z.1 = 4 * a then 2 * a
        else if z.1 = 2 * a then 2 * a - 1
        else if z.1 = 2 * a - 1 then 0
        else if (1 ≤ z.1 ∧ z.1 + 2 ≤ 2 * a) ∨ (2 * a + 2 ≤ z.1 ∧ z.1 ≤ 4 * a - 1) then 4 * a - z.1
        else if 4 * a + 1 ≤ z.1 ∧ z.1 ≤ 2 * a + 2 * b - 2 then (6 * a + 2 * b - 1) - z.1
        else z.1) := by
    let p₀ : Fin (2 * a + 2 * b) := ⟨0, by omega⟩
    let p₁ : Fin (2 * a + 2 * b) := ⟨2 * a - 1, by omega⟩
    let p₂ : Fin (2 * a + 2 * b) := ⟨2 * a, by omega⟩
    let p₃ : Fin (2 * a + 2 * b) := ⟨4 * a, by omega⟩
    have hp01 : p₀ ≠ p₁ := fun h => by have := congrArg Fin.val h; dsimp [p₀, p₁] at this; omega
    have hp02 : p₀ ≠ p₂ := fun h => by have := congrArg Fin.val h; dsimp [p₀, p₂] at this; omega
    have hp03 : p₀ ≠ p₃ := fun h => by have := congrArg Fin.val h; dsimp [p₀, p₃] at this; omega
    have hp12 : p₁ ≠ p₂ := fun h => by have := congrArg Fin.val h; dsimp [p₁, p₂] at this; omega
    have hp13 : p₁ ≠ p₃ := fun h => by have := congrArg Fin.val h; dsimp [p₁, p₃] at this; omega
    have hp23 : p₂ ≠ p₃ := fun h => by have := congrArg Fin.val h; dsimp [p₂, p₃] at this; omega
    let c4 : Perm (Fin (2 * a + 2 * b)) := fourCycle p₀ p₁ p₂ p₃
    let r₁ : Perm (Fin (2 * a + 2 * b)) :=
      reflectRange (2 * a + 2 * b) 1 (4 * a - 1) (by omega) *
        reflectRange (2 * a + 2 * b) (2 * a - 1) (2 * a + 1) (by omega)
    let r₂ : Perm (Fin (2 * a + 2 * b)) :=
      if 4 * a + 1 ≤ 2 * a + 2 * b - 2 then
        reflectRange (2 * a + 2 * b) (4 * a + 1) (2 * a + 2 * b - 2) (by omega)
      else 1
    let r : Perm (Fin (2 * a + 2 * b)) := r₁ * r₂
    let y : Perm (Fin (2 * a + 2 * b)) := c4 * r
    have hc4_val : ∀ z : Fin (2 * a + 2 * b), (c4 z).1 =
        if z.1 = 0 then 2 * a - 1
        else if z.1 = 2 * a - 1 then 2 * a
        else if z.1 = 2 * a then 4 * a
        else if z.1 = 4 * a then 0 else z.1 :=
      fun z => fourCycle_val hp01 hp02 hp03 hp12 hp13 hp23 z
    have hc4_inv_val : ∀ z : Fin (2 * a + 2 * b), (c4⁻¹ z).1 =
        if z.1 = 0 then 4 * a
        else if z.1 = 4 * a then 2 * a
        else if z.1 = 2 * a then 2 * a - 1
        else if z.1 = 2 * a - 1 then 0 else z.1 := by
      intro z
      have hinv := fourCycle_inv_eq hp01 hp02 hp03 hp12 hp13 hp23
      have hv := fourCycle_val hp23.symm hp13.symm hp03.symm hp12.symm hp02.symm hp01.symm z
      change ((fourCycle p₀ p₁ p₂ p₃)⁻¹ z).1 = _
      rw [hinv]
      dsimp [p₀, p₁, p₂, p₃] at hv
      split_ifs at hv ⊢ <;> omega
    have hr_val : ∀ z : Fin (2 * a + 2 * b), (r z).1 =
        if (1 ≤ z.1 ∧ z.1 + 2 ≤ 2 * a) ∨ (2 * a + 2 ≤ z.1 ∧ z.1 ≤ 4 * a - 1) then 4 * a - z.1
        else if 4 * a + 1 ≤ z.1 ∧ z.1 ≤ 2 * a + 2 * b - 2 then (6 * a + 2 * b - 1) - z.1
        else z.1 := by
      intro z
      have hr2 : ∀ w : Fin (2 * a + 2 * b), (r₂ w).1 =
          if 4 * a + 1 ≤ w.1 ∧ w.1 ≤ 2 * a + 2 * b - 2 then (6 * a + 2 * b - 1) - w.1 else w.1 := by
        intro w
        have := w.2
        by_cases h2 : 4 * a + 1 ≤ 2 * a + 2 * b - 2
        · have hr2_eq : r₂ =
              reflectRange (2 * a + 2 * b) (4 * a + 1) (2 * a + 2 * b - 2) (by omega) := by
            simp [r₂, h2]
          rw [hr2_eq, reflectRange_val]; split_ifs <;> omega
        · have hr2_eq : r₂ = 1 := by simp [r₂, h2]
          rw [hr2_eq, Perm.one_apply]; split_ifs <;> omega
      have hr_eq : (r z).1 = (reflectRange (2 * a + 2 * b) 1 (4 * a - 1) (by omega)
          (reflectRange (2 * a + 2 * b) (2 * a - 1) (2 * a + 1) (by omega) (r₂ z))).1 := rfl
      rw [hr_eq]
      set w₂ := r₂ z
      set w₁ := reflectRange (2 * a + 2 * b) (2 * a - 1) (2 * a + 1) (by omega) w₂
      set w₀ := reflectRange (2 * a + 2 * b) 1 (4 * a - 1) (by omega) w₁
      have h_2 : w₂.1 = _ := hr2 z
      have h_1 : w₁.1 = _ :=
        reflectRange_val (m := 2 * a + 2 * b) (lo := 2 * a - 1) (hi := 2 * a + 1) (by omega) w₂
      have h_0 : w₀.1 = _ :=
        reflectRange_val (m := 2 * a + 2 * b) (lo := 1) (hi := 4 * a - 1) (by omega) w₁
      have := z.2; have := w₂.2; have := w₁.2; have := w₀.2
      clear_value w₂ w₁ w₀
      clear hr_eq hr2 hc4_inv_val hc4_val y r r₂ r₁ c4 hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃
      split_ifs at h_2
      all_goals (split_ifs at h_1 <;> try omega)
      all_goals (split_ifs at h_0 <;> try omega)
      all_goals (split_ifs <;> omega)
    have hr_sq : r ^ 2 = 1 := by
      ext i
      rw [sq, Perm.mul_apply, Perm.one_apply]
      set ri := r i; set rri := r ri
      have h1 : ri.1 = _ := hr_val i
      have h2 : rri.1 = _ := hr_val ri
      have := i.2; have := ri.2; have := rri.2
      clear_value ri rri
      clear hr_val hc4_inv_val hc4_val y r r₂ r₁ c4 hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃
      split_ifs at h1
      all_goals (split_ifs at h2 <;> omega)
    have hr_inv : r⁻¹ = r := by
      apply mul_left_cancel (a := r)
      rw [mul_inv_cancel, ← sq, hr_sq]
    have hcomm : Commute c4 r := by
      change c4 * r = r * c4
      ext z
      simp only [Perm.mul_apply]
      set rz := r z; set cz := c4 z; set crz := c4 rz; set rcz := r cz
      have h2 : rz.1 = _ := hr_val z
      have h1 : crz.1 = _ := hc4_val rz
      have h4 : cz.1 = _ := hc4_val z
      have h3 : rcz.1 = _ := hr_val cz
      have := z.2; have := rz.2; have := cz.2; have := crz.2; have := rcz.2
      clear_value rz cz crz rcz
      clear hr_inv hr_sq hr_val hc4_inv_val hc4_val y r r₂ r₁ c4 hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃
      split_ifs at h2
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h4 <;> try omega)
      all_goals (split_ifs at h3 <;> omega)
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · rw [hcomm.mul_pow, fourCycle_pow_four hp01 hp02 hp03 hp12 hp13 hp23,
        pow_four_of_sq_eq_one hr_sq, one_mul]
    · rw [map_mul, fourCycle_sign hp01 hp12 hp23, map_mul, map_mul,
        sign_reflectRange (2 * a + 2 * b) (2 * a + 2 * b) 1 (4 * a - 1) (by omega) (by omega),
        sign_reflectRange (2 * a + 2 * b) (2 * a + 2 * b) (2 * a - 1) (2 * a + 1) (by omega) (by omega)]
      have hd1 : (4 * a - 1 + 1 - 1) / 2 = 2 * a - 1 := by omega
      have hd1' : (2 * a + 1 + 1 - (2 * a - 1)) / 2 = 1 := by omega
      rw [hd1, hd1']
      have hr1_one : (-1 : ℤˣ) ^ (2 * a - 1) * (-1) ^ 1 = 1 := by
        rw [← pow_add, show 2 * a - 1 + 1 = 2 * a by omega, pow_mul]; simp
      rw [hr1_one, one_mul]
      dsimp [r₂]
      split_ifs with h2
      · rw [sign_reflectRange (2 * a + 2 * b) (2 * a + 2 * b) (4 * a + 1) (2 * a + 2 * b - 2)
          (by omega) (by omega)]
        have hd2 : (2 * a + 2 * b - 2 + 1 - (4 * a + 1)) / 2 = b - a - 1 := by omega
        rw [hd2]
        have htot : (-1 : ℤˣ) * (-1) ^ (b - a - 1) = (-1 : ℤˣ) ^ (b - a) := by
          conv_rhs => rw [show b - a = 1 + (b - a - 1) by omega, pow_add, pow_one]
        rw [htot]
        have hsum : a + b = (b - a) + 2 * a := by omega
        rw [hsum, pow_add, pow_mul]
        simp
      · have hb : b = a + 1 := by omega
        subst hb
        rw [map_one, mul_one]
        have hsum : a + (a + 1) = 2 * a + 1 := by omega
        rw [hsum, pow_succ, pow_mul]
        simp
    · intro z
      have hyz : (y z).1 = (c4 (r z)).1 := rfl
      rw [hyz]
      set rz := r z; set crz := c4 rz
      have h2 : rz.1 = _ := hr_val z
      have h1 : crz.1 = _ := hc4_val rz
      have := z.2; have := rz.2; have := crz.2
      clear_value rz crz
      clear hyz hcomm hr_inv hr_sq hr_val hc4_inv_val hc4_val y r r₂ r₁ c4 hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃
      split_ifs at h2
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs <;> omega)
    · intro z
      have hyi : y⁻¹ = r * c4⁻¹ := by rw [mul_inv_rev, hr_inv]
      rw [hyi, Perm.mul_apply]
      set cz := c4⁻¹ z; set rcz := r cz
      have h2 : cz.1 = _ := hc4_inv_val z
      have h1 : rcz.1 = _ := hr_val cz
      have := z.2; have := cz.2; have := rcz.2
      clear_value cz rcz
      clear hyi hcomm hr_inv hr_sq hr_val hc4_inv_val hc4_val y r r₂ r₁ c4 hp01 hp02 hp03 hp12 hp13 hp23 p₀ p₁ p₂ p₃
      split_ifs at h2
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs <;> omega)

set_option maxHeartbeats 1600000 in
/-- Block 6: Unequal even-cycle pair `(2a, 2b)` (`1 ≤ a < b`), 4-cycle (`sign y = (-1)^(a+b)`). -/
private lemma evenPair_lt_four (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    BlockSpec (2 * a + 2 * b) ((-1 : ℤˣ) ^ (a + b)) {2 * a, 2 * b} := by
  let x : Perm (Fin (2 * a + 2 * b)) :=
    shiftRange (2 * a + 2 * b) 1 (2 * a + 2 * b - 1) (by omega) (by omega)
  rcases evenPair_lt_four_y a b ha hab with ⟨y, hy4, hsy, hy_val, hy_inv_val⟩
  refine ⟨⟨x, y, ⟨2 * a + 2 * b - 1, ⟨a + b - 1, by omega⟩, ?_⟩, hy4, hsy, ?_⟩⟩
  · have hlen : (2 * a + 2 * b - 1) - 1 + 1 = 2 * a + 2 * b - 1 := by omega
    rw [← hlen]
    exact shiftRange_pow_len_eq_one (2 * a + 2 * b) 1 (2 * a + 2 * b - 1) (by omega) (by omega)
  · let e₁ : Fin (2 * a) → Fin (2 * a + 2 * b) := fun i =>
      ⟨if i.1 < a then 2 * i.1 + 1 else if i.1 = a then 2 * a else 2 * i.1 + 1,
        by have := i.2; split_ifs <;> omega⟩
    let e₂ : Fin (2 * b) → Fin (2 * a + 2 * b) := fun j =>
      ⟨if j.1 < a then 2 * j.1
        else if j.1 < 2 * a then (2 * a + 2) + 2 * (j.1 - a)
        else if j.1 = 2 * a then 2 * a + 1
        else if j.1 ≤ a + b then (4 * a + 1) + 2 * (j.1 - (2 * a + 1))
        else (4 * a + 2) + 2 * (j.1 - (a + b + 1)), by have := j.2; split_ifs <;> omega⟩
    have hinj₁ : Function.Injective e₁ := fun u v h => by
      have := u.2; have := v.2
      have hv : (if u.1 < a then 2 * u.1 + 1 else if u.1 = a then 2 * a else 2 * u.1 + 1) =
        (if v.1 < a then 2 * v.1 + 1 else if v.1 = a then 2 * a else 2 * v.1 + 1) :=
        congrArg Fin.val h
      ext
      split_ifs at hv <;> omega
    have hinj₂ : Function.Injective e₂ := fun u v h => by
      have := u.2; have := v.2
      have hv : (if u.1 < a then 2 * u.1
          else if u.1 < 2 * a then (2 * a + 2) + 2 * (u.1 - a)
          else if u.1 = 2 * a then 2 * a + 1
          else if u.1 ≤ a + b then (4 * a + 1) + 2 * (u.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (u.1 - (a + b + 1))) =
        (if v.1 < a then 2 * v.1
          else if v.1 < 2 * a then (2 * a + 2) + 2 * (v.1 - a)
          else if v.1 = 2 * a then 2 * a + 1
          else if v.1 ≤ a + b then (4 * a + 1) + 2 * (v.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (v.1 - (a + b + 1))) := congrArg Fin.val h
      ext
      split_ifs at hv <;> omega
    have hdisj : ∀ i j, e₁ i ≠ e₂ j := fun i j h => by
      have := i.2; have := j.2
      have hv : (if i.1 < a then 2 * i.1 + 1 else if i.1 = a then 2 * a else 2 * i.1 + 1) =
        (if j.1 < a then 2 * j.1
          else if j.1 < 2 * a then (2 * a + 2) + 2 * (j.1 - a)
          else if j.1 = 2 * a then 2 * a + 1
          else if j.1 ≤ a + b then (4 * a + 1) + 2 * (j.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (j.1 - (a + b + 1))) := congrArg Fin.val h
      split_ifs at hv <;> omega
    refine cycleType_eq_pair_of_orbit ha (by omega) rfl ⁅x, y⁆ e₁ e₂ hinj₁ hinj₂ hdisj ?_ ?_
    · intro i
      ext
      simp only [commutatorElement_def, Perm.mul_apply]
      set z₀ := e₁ i; set z₁ := y⁻¹ z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
      set ri := finRotate (2 * a) i
      have hz₀ : z₀.1 = if i.1 < a then 2 * i.1 + 1 else if i.1 = a then 2 * a else 2 * i.1 + 1 := rfl
      have heri : (e₁ ri).1 =
          if ri.1 < a then 2 * ri.1 + 1 else if ri.1 = a then 2 * a else 2 * ri.1 + 1 := rfl
      rw [heri]
      have hrot : ri.1 = if i.1 + 1 = 2 * a then 0 else i.1 + 1 := finRotate_val (by omega) i
      have h1 : z₁.1 = _ := hy_inv_val z₀
      have h2 : z₂.1 = _ :=
        shiftRange_inv_val (m := 2 * a + 2 * b) (lo := 1) (hi := 2 * a + 2 * b - 1) (by omega) (by omega) z₁
      have h3 : z₃.1 = _ := hy_val z₂
      have h4 : z₄.1 = _ :=
        shiftRange_val (m := 2 * a + 2 * b) (lo := 1) (hi := 2 * a + 2 * b - 1) (by omega) (by omega) z₃
      have := i.2; have := ri.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
      clear_value z₀ z₁ z₂ z₃ z₄ ri
      clear heri hdisj hinj₂ hinj₁ e₂ e₁ hy_inv_val hy_val hsy hy4 y x
      split_ifs at hz₀ hrot
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h2 <;> try omega)
      all_goals (split_ifs at h3 <;> try omega)
      all_goals (split_ifs at h4 <;> try omega)
      all_goals (split_ifs <;> omega)
    · intro j
      ext
      simp only [commutatorElement_def, Perm.mul_apply]
      set z₀ := e₂ j; set z₁ := y⁻¹ z₀; set z₂ := x⁻¹ z₁; set z₃ := y z₂; set z₄ := x z₃
      set rj := finRotate (2 * b) j
      have hz₀ : z₀.1 = if j.1 < a then 2 * j.1
          else if j.1 < 2 * a then (2 * a + 2) + 2 * (j.1 - a)
          else if j.1 = 2 * a then 2 * a + 1
          else if j.1 ≤ a + b then (4 * a + 1) + 2 * (j.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (j.1 - (a + b + 1)) := rfl
      have herj : (e₂ rj).1 = if rj.1 < a then 2 * rj.1
          else if rj.1 < 2 * a then (2 * a + 2) + 2 * (rj.1 - a)
          else if rj.1 = 2 * a then 2 * a + 1
          else if rj.1 ≤ a + b then (4 * a + 1) + 2 * (rj.1 - (2 * a + 1))
          else (4 * a + 2) + 2 * (rj.1 - (a + b + 1)) := rfl
      rw [herj]
      have hrot : rj.1 = if j.1 + 1 = 2 * b then 0 else j.1 + 1 := finRotate_val (by omega) j
      have h1 : z₁.1 = _ := hy_inv_val z₀
      have h2 : z₂.1 = _ :=
        shiftRange_inv_val (m := 2 * a + 2 * b) (lo := 1) (hi := 2 * a + 2 * b - 1) (by omega) (by omega) z₁
      have h3 : z₃.1 = _ := hy_val z₂
      have h4 : z₄.1 = _ :=
        shiftRange_val (m := 2 * a + 2 * b) (lo := 1) (hi := 2 * a + 2 * b - 1) (by omega) (by omega) z₃
      have := j.2; have := rj.2; have := z₀.2; have := z₁.2; have := z₂.2; have := z₃.2; have := z₄.2
      clear_value z₀ z₁ z₂ z₃ z₄ rj
      clear herj hdisj hinj₂ hinj₁ e₂ e₁ hy_inv_val hy_val hsy hy4 y x
      split_ifs at hz₀ hrot
      all_goals (split_ifs at h1 <;> try omega)
      all_goals (split_ifs at h2 <;> try omega)
      all_goals (split_ifs at h3 <;> try omega)
      all_goals (split_ifs at h4 <;> try omega)
      all_goals (split_ifs <;> omega)

/-- Combined even-cycle-pair dispatcher: every pair `(2a, 2b)` (`a, b ≥ 1`) achieves `s = 1`, and
also `s = -1` whenever `(a, b) ≠ (1, 1)`. -/
private lemma evenPairBlock (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (s : ℤˣ)
    (hs : a = 1 → b = 1 → s = 1) :
    BlockSpec (2 * a + 2 * b) s {2 * a, 2 * b} := by
  have hlt_both : ∀ {u v : ℕ}, 1 ≤ u → u < v → ∀ t : ℤˣ,
      BlockSpec (2 * u + 2 * v) t {2 * u, 2 * v} := by
    intro u v hu huv t
    by_cases ht : t = (-1 : ℤˣ) ^ (u + v - 1)
    · subst ht; exact evenPair_lt_inv u v hu huv
    · have ht' : t = (-1 : ℤˣ) ^ (u + v) := by
        have hstep : (-1 : ℤˣ) ^ (u + v) = -((-1 : ℤˣ) ^ (u + v - 1)) := by
          rw [show u + v = (u + v - 1) + 1 by omega, pow_succ]
          simp
        rcases Int.units_eq_one_or t with rfl | rfl <;>
          rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (u + v - 1)) with hp | hp <;>
          simp_all
      subst ht'
      exact evenPair_lt_four u v hu huv
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt_both ha hab s
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact evenPair_eq_pos a ha
    · have ha2 : 2 ≤ a := by
        by_contra hlt
        have ha1 : a = 1 := by omega
        cases hs ha1 ha1
      exact evenPair_eq_neg a ha2
  · exact (hlt_both hb hba s).cast (by omega) rfl (Multiset.pair_comm (2 * b) (2 * a))

/-! ## 5. Finite Base Witnesses `(3, 2, 2)` on `Fin 7` and `(3, 3, 3)` on `Fin 9` -/

private def x322 : Perm (Fin 7) where
  toFun := ![3, 4, 6, 5, 0, 2, 1]
  invFun := ![4, 6, 5, 0, 1, 3, 2]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide

private def y322 : Perm (Fin 7) :=
  fourCycle 1 3 4 6 * Equiv.swap 2 5

private lemma block322 : BlockSpec 7 1 ({3, 2, 2} : Multiset ℕ) := by
  have hx : x322 ^ 7 = 1 := by
    have hpt : ∀ i : Fin 7, (x322 ^ 7) i = i := by decide
    exact Equiv.ext hpt
  have hy : y322 ^ 4 = 1 := by
    have hpt : ∀ i : Fin 7, (y322 ^ 4) i = i := by decide
    exact Equiv.ext hpt
  have hsy : Perm.sign y322 = 1 := by
    dsimp [y322]
    rw [map_mul, fourCycle_sign (by decide) (by decide) (by decide), Perm.sign_swap (by decide)]
    decide
  refine ⟨⟨x322, y322, ⟨7, ⟨3, rfl⟩, hx⟩, hy, hsy, ?_⟩⟩
  let t7 : Perm (Fin 7) :=
    combinePerm (finRotate 3) (combinePerm (finRotate 2) (finRotate 2))
  have hcomm : ⁅x322, y322⁆ = t7 := by
    have hpt : ∀ i : Fin 7, ⁅x322, y322⁆ i = t7 i := by decide
    exact Equiv.ext hpt
  rw [hcomm]
  change (combinePerm (finRotate 3) (combinePerm (finRotate 2) (finRotate 2))).cycleType = _
  unfold combinePerm
  rw [cycleType_permCongr, cycleType_sumCongr, cycleType_permCongr, cycleType_sumCongr,
    cycleType_finRotate_of_le (by decide), cycleType_finRotate_of_le (by decide)]
  rfl

private def x333 : Perm (Fin 9) where
  toFun := ![2, 8, 3, 0, 4, 6, 7, 1, 5]
  invFun := ![3, 7, 0, 2, 4, 8, 5, 6, 1]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide

private def y333 : Perm (Fin 9) :=
  Equiv.swap 7 3 * Equiv.swap 5 8 * Equiv.swap 6 4 * Equiv.swap 2 1

private lemma block333 : BlockSpec 9 1 ({3, 3, 3} : Multiset ℕ) := by
  have hx : x333 ^ 15 = 1 := by
    let x3 : Perm (Fin 9) := x333 * x333 * x333
    have h15 : x333 ^ 15 = x3 * x3 * x3 * x3 * x3 := by
      simp [x3, pow_succ, mul_assoc]
    rw [h15]
    have hpt : ∀ i : Fin 9, (x3 * x3 * x3 * x3 * x3) i = i := by decide
    exact Equiv.ext hpt
  have hy : y333 ^ 4 = 1 := by
    have hpt : ∀ i : Fin 9, (y333 ^ 4) i = i := by decide
    exact Equiv.ext hpt
  have hsy : Perm.sign y333 = 1 := by
    dsimp [y333]
    repeat rw [map_mul]
    rw [Perm.sign_swap (by decide), Perm.sign_swap (by decide),
      Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    decide
  refine ⟨⟨x333, y333, ⟨15, ⟨7, rfl⟩, hx⟩, hy, hsy, ?_⟩⟩
  let t9 : Perm (Fin 9) :=
    combinePerm (finRotate 3) (combinePerm (finRotate 3) (finRotate 3))
  have hcomm : ⁅x333, y333⁆ = t9 := by
    have hpt : ∀ i : Fin 9, ⁅x333, y333⁆ i = t9 i := by decide
    exact Equiv.ext hpt
  rw [hcomm]
  change (combinePerm (finRotate 3) (combinePerm (finRotate 3) (finRotate 3))).cycleType = _
  unfold combinePerm
  rw [cycleType_permCongr, cycleType_sumCongr, cycleType_permCongr, cycleType_sumCongr,
    cycleType_finRotate_of_le (by decide)]
  rfl

/-! ## 6. Multiset Cycle-Type Realization for All $n \ge 5$ -/

private lemma block_three_rep : ∀ t : ℕ, BlockSpec (3 * t) ((-1 : ℤˣ) ^ t) (Multiset.replicate t 3)
  | 0 => (BlockSpec.empty 0).cast rfl rfl rfl
  | t + 1 =>
    ((oddBlock 1 le_rfl (-1) (fun _ => rfl)).combine (block_three_rep t)).cast
      (by omega)
      (by rw [pow_succ'])
      (by rw [Multiset.replicate_succ, Multiset.singleton_add])

private lemma block_two_pair_rep :
    ∀ s : ℕ, BlockSpec (4 * s) 1 (Multiset.replicate (2 * s) 2)
  | 0 => (BlockSpec.empty 0).cast rfl rfl rfl
  | s + 1 =>
    ((evenPairBlock 1 1 le_rfl le_rfl 1 (fun _ _ => rfl)).combine (block_two_pair_rep s)).cast
      (by omega)
      (by decide)
      (by
        rw [show 2 * (s + 1) = 2 + 2 * s by omega, Multiset.replicate_add]
        rfl)

private lemma block_big_odds :
    ∀ (l : List ℕ) (_ : ∀ L ∈ l, Odd L ∧ 5 ≤ L) (s : ℤˣ) (_ : l = [] → s = 1),
      BlockSpec l.sum s (Multiset.ofList l)
  | [], _, s, hs => (BlockSpec.empty 0).cast rfl (hs rfl).symm rfl
  | L :: tl, hl, s, _ => by
    have hL := hl L List.mem_cons_self
    rcases hL.1 with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by omega
    have htl : ∀ x ∈ tl, Odd x ∧ 5 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h1 := oddBlock k (by omega) s (fun hk1 => by omega)
    have h2 := block_big_odds tl htl 1 (fun _ => rfl)
    exact (h1.combine h2).cast (by simp [hk]) (by simp) (by simp [hk])

private def pairListSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (u, v) :: tl => (u + v) + pairListSum tl

private def pairListMultiset : List (ℕ × ℕ) → Multiset ℕ
  | [] => 0
  | (u, v) :: tl => ({u, v} : Multiset ℕ) + pairListMultiset tl

private lemma block_big_even_pairs :
    ∀ (ps : List (ℕ × ℕ))
      (_ : ∀ p ∈ ps, Even p.1 ∧ Even p.2 ∧ 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 6 ≤ p.1 + p.2)
      (s : ℤˣ) (_ : ps = [] → s = 1),
      BlockSpec (pairListSum ps) s (pairListMultiset ps)
  | [], _, s, hs => (BlockSpec.empty 0).cast rfl (hs rfl).symm rfl
  | (u, v) :: tl, hps, s, _ => by
    have hp := hps (u, v) List.mem_cons_self
    rcases hp with ⟨⟨a, ha⟩, ⟨b, hb⟩, hu2, hv2, huv6⟩
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have h1 := evenPairBlock a b ha1 hb1 s (fun ha' hb' => by omega)
    have htl : ∀ p ∈ tl, Even p.1 ∧ Even p.2 ∧ 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 6 ≤ p.1 + p.2 :=
      fun p hp' => hps p (List.mem_cons_of_mem _ hp')
    have h2 := block_big_even_pairs tl htl 1 (fun _ => rfl)
    dsimp at ha hb
    exact (h1.combine h2).cast
      (by simp only [pairListSum]; omega)
      (by simp)
      (by rw [pairListMultiset, ha, hb, two_mul, two_mul])

private lemma split_even_list :
    ∀ (l : List ℕ), Even l.length → (∀ x ∈ l, Even x ∧ 2 ≤ x) →
      ∃ (s22 : ℕ) (ps : List (ℕ × ℕ)),
        (∀ p ∈ ps, Even p.1 ∧ Even p.2 ∧ 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 6 ≤ p.1 + p.2) ∧
        Multiset.ofList l = Multiset.replicate (2 * s22) 2 + pairListMultiset ps ∧
        l.sum = 4 * s22 + pairListSum ps
  | [], _, _ => ⟨0, [], by simp, by simp [pairListMultiset], by simp [pairListSum]⟩
  | [_], hlen, _ => by
    rcases hlen with ⟨k, hk⟩
    simp at hk
    omega
  | u :: v :: tl, hlen, hl => by
    have hlen' : Even tl.length := by
      rcases hlen with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      simp at hk
      omega
    have hu := hl u List.mem_cons_self
    have hv := hl v (List.mem_cons_of_mem _ List.mem_cons_self)
    have htl : ∀ x ∈ tl, Even x ∧ 2 ≤ x :=
      fun x hx => hl x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    obtain ⟨s22, ps, hps, hm, hsum⟩ := split_even_list tl hlen' htl
    by_cases huv4 : u = 2 ∧ v = 2
    · rcases huv4 with ⟨rfl, rfl⟩
      refine ⟨s22 + 1, ps, hps, ?_, ?_⟩
      · have hhead : Multiset.ofList (2 :: 2 :: tl) =
            ({2, 2} : Multiset ℕ) + Multiset.ofList tl := by simp
        rw [hhead, hm, ← add_assoc,
          show 2 * (s22 + 1) = 2 + 2 * s22 by omega, Multiset.replicate_add]
        rfl
      · simp only [List.sum_cons, hsum]
        omega
    · have huv6 : 6 ≤ u + v := by
        rcases hu.1 with ⟨a, rfl⟩
        rcases hv.1 with ⟨b, rfl⟩
        omega
      refine ⟨s22, (u, v) :: ps, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hu.1, hv.1, hu.2, hv.2, huv6⟩
        · exact hps p hp'
      · have hhead : Multiset.ofList (u :: v :: tl) =
            ({u, v} : Multiset ℕ) + Multiset.ofList tl := by simp
        rw [hhead, hm]
        simp only [pairListMultiset]
        ac_rfl
      · simp only [List.sum_cons, pairListSum, hsum]
        omega

private lemma split_odd_list :
    ∀ (l : List ℕ), (∀ x ∈ l, Odd x ∧ 2 ≤ x) →
      ∃ (t : ℕ) (big : List ℕ),
        (∀ x ∈ big, Odd x ∧ 5 ≤ x) ∧
        Multiset.ofList l = Multiset.replicate t 3 + Multiset.ofList big ∧
        l.sum = 3 * t + big.sum
  | [], _ => ⟨0, [], by simp, by simp, by simp⟩
  | u :: tl, hl => by
    have hu := hl u List.mem_cons_self
    have htl : ∀ x ∈ tl, Odd x ∧ 2 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨t, big, hbig, hm, hsum⟩ := split_odd_list tl htl
    by_cases hu3 : u = 3
    · subst hu3
      refine ⟨t + 1, big, hbig, ?_, ?_⟩
      · rw [← Multiset.cons_coe, hm, Multiset.replicate_succ, Multiset.cons_add]
      · simp only [List.sum_cons, hsum]; omega
    · have hu5 : 5 ≤ u := by
        rcases hu.1 with ⟨k, rfl⟩
        omega
      refine ⟨t, u :: big, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hu.1, hu5⟩
        · exact hbig x hx'
      · rw [← Multiset.cons_coe, ← Multiset.cons_coe, hm, add_comm (Multiset.replicate t 3),
          ← Multiset.cons_add, add_comm]
      · simp only [List.sum_cons, hsum]; omega

private lemma even_sum_of_forall_even :
    ∀ (M : Multiset ℕ), (∀ x ∈ M, Even x) → Even M.sum := by
  intro M
  induction M using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

private lemma even_sum_add_card_of_forall_odd :
    ∀ (M : Multiset ℕ), (∀ x ∈ M, Odd x) → Even (M.sum + Multiset.card M) := by
  intro M
  induction M using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.sum_cons, Multiset.card_cons]
    rcases h a (Multiset.mem_cons_self a s) with ⟨k, rfl⟩
    rcases ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)) with ⟨q, hq⟩
    refine ⟨k + q + 1, ?_⟩
    omega

private lemma even_card_filter_even_of_sign_eq_one {n : ℕ} {σ : Perm (Fin n)}
    (hsign : Perm.sign σ = 1) :
    Even (σ.cycleType.filter Even).card := by
  have h1 := Perm.sign_of_cycleType σ
  rw [hsign] at h1
  have heven_tot : Even (σ.cycleType.sum + Multiset.card σ.cycleType) := by
    by_contra hnot
    rw [Nat.not_even_iff_odd] at hnot
    rw [hnot.neg_one_pow] at h1
    cases h1
  have hsplit : σ.cycleType = σ.cycleType.filter Even + σ.cycleType.filter (fun x => ¬Even x) :=
    (Multiset.filter_add_not Even σ.cycleType).symm
  set Me := σ.cycleType.filter Even
  set Mo := σ.cycleType.filter (fun x => ¬Even x)
  have hsum_eq : σ.cycleType.sum = Me.sum + Mo.sum := by
    conv_lhs => rw [hsplit]
    exact Multiset.sum_add Me Mo
  have hcard_eq : Multiset.card σ.cycleType = Multiset.card Me + Multiset.card Mo := by
    conv_lhs => rw [hsplit]
    exact Multiset.card_add Me Mo
  have hMe_sum_even : Even Me.sum :=
    even_sum_of_forall_even Me (fun x hx => (Multiset.mem_filter.mp hx).2)
  have hMo_even : Even (Mo.sum + Multiset.card Mo) :=
    even_sum_add_card_of_forall_odd Mo
      (fun x hx => Nat.not_even_iff_odd.mp (Multiset.mem_filter.mp hx).2)
  rw [hsum_eq, hcard_eq] at heven_tot
  rcases heven_tot with ⟨K, hK⟩
  rcases hMe_sum_even with ⟨A, hA⟩
  rcases hMo_even with ⟨B, hB⟩
  refine ⟨K - A - B, ?_⟩
  omega

private lemma neg_one_pow_even_double (q : ℕ) : (-1 : ℤˣ) ^ (2 * q) = 1 := by
  rw [pow_mul]
  have h2 : (-1 : ℤˣ) ^ 2 = 1 := by decide
  rw [h2, one_pow]

private lemma realize_cycleType (n : ℕ) (hn : 5 ≤ n) (M : Multiset ℕ)
    (h2 : ∀ L ∈ M, 2 ≤ L) (heven : Even (M.filter Even).card) (hsum : M.sum ≤ n) :
    BlockSpec n 1 M := by
  have hsplit : M = M.filter (fun x => ¬Even x) + M.filter Even := by
    rw [add_comm]
    exact (Multiset.filter_add_not Even M).symm
  set lo := (M.filter (fun x => ¬Even x)).toList
  set le := (M.filter Even).toList
  have hlo_coe : Multiset.ofList lo = M.filter (fun x => ¬Even x) := Multiset.coe_toList _
  have hle_coe : Multiset.ofList le = M.filter Even := Multiset.coe_toList _
  have hlo_prop : ∀ x ∈ lo, Odd x ∧ 2 ≤ x := by
    intro x hx
    have hx' : x ∈ M.filter (fun y => ¬Even y) := by
      rw [← hlo_coe]; exact Multiset.mem_coe.mpr hx
    rw [Multiset.mem_filter] at hx'
    exact ⟨Nat.not_even_iff_odd.mp hx'.2, h2 x hx'.1⟩
  have hle_prop : ∀ x ∈ le, Even x ∧ 2 ≤ x := by
    intro x hx
    have hx' : x ∈ M.filter Even := by
      rw [← hle_coe]; exact Multiset.mem_coe.mpr hx
    rw [Multiset.mem_filter] at hx'
    exact ⟨hx'.2, h2 x hx'.1⟩
  have hle_even : Even le.length := by
    have hlen : le.length = (M.filter Even).card := by
      simpa using congrArg Multiset.card hle_coe
    rwa [hlen]
  obtain ⟨t, big, hbig, hmo, hso⟩ := split_odd_list lo hlo_prop
  obtain ⟨s22, ps, hps, hme, hse⟩ := split_even_list le hle_even hle_prop
  have hM_eq : M = Multiset.replicate t 3 + Multiset.ofList big +
      Multiset.replicate (2 * s22) 2 + pairListMultiset ps := by
    calc M = Multiset.ofList lo + Multiset.ofList le := by rw [hlo_coe, hle_coe, ← hsplit]
      _ = (Multiset.replicate t 3 + Multiset.ofList big) +
            (Multiset.replicate (2 * s22) 2 + pairListMultiset ps) := by rw [hmo, hme]
      _ = _ := by ac_rfl
  have hM_sum : M.sum = 3 * t + big.sum + 4 * s22 + pairListSum ps := by
    have hs1 : lo.sum = (M.filter (fun x => ¬Even x)).sum := by
      simpa using congrArg Multiset.sum hlo_coe
    have hs2 : le.sum = (M.filter Even).sum := by
      simpa using congrArg Multiset.sum hle_coe
    have hsM : M.sum = lo.sum + le.sum := by
      rw [hs1, hs2, ← Multiset.sum_add, ← hsplit]
    omega
  let rem := n - M.sum
  rcases Nat.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · -- Case 1: t = q + q is even
    have hqq : (-1 : ℤˣ) ^ (q + q) = 1 := by
      rw [← two_mul]; exact neg_one_pow_even_double q
    have hb1 : BlockSpec (3 * (q + q)) 1 (Multiset.replicate (q + q) 3) :=
      (block_three_rep (q + q)).cast rfl hqq rfl
    have hb2 := block_big_odds big hbig 1 (fun _ => rfl)
    have hb3 := block_two_pair_rep s22
    have hb4 := block_big_even_pairs ps hps 1 (fun _ => rfl)
    have hcore := ((hb1.combine hb2).combine hb3).combine hb4
    exact (hcore.combine (BlockSpec.empty rem)).cast (by dsimp [rem]; omega) (by decide)
      (by rw [add_zero, ← hM_eq])
  · -- Case 2: t = 2 * q + 1 is odd
    have ht_sign : (-1 : ℤˣ) ^ (2 * q + 1) = -1 := by
      rw [pow_succ, neg_one_pow_even_double, one_mul]
    by_cases hrem2 : 2 ≤ rem
    · -- Subcase 2a: at least 2 fixed points
      have hb1 := (block_three_rep (2 * q + 1)).cast rfl ht_sign rfl
      have hb2 := block_big_odds big hbig 1 (fun _ => rfl)
      have hb3 := block_two_pair_rep s22
      have hb4 := block_big_even_pairs ps hps 1 (fun _ => rfl)
      have hcore := ((hb1.combine hb2).combine hb3).combine hb4
      have hpad := BlockSpec.padSwap.combine (BlockSpec.empty (rem - 2))
      exact (hcore.combine hpad).cast (by dsimp [rem] at hrem2 ⊢; omega) (by decide)
        (by rw [add_zero, add_zero, ← hM_eq])
    · by_cases hbig_eq : big = []
      · by_cases hps_eq : ps = []
        · subst hbig_eq; subst hps_eq
          simp only [List.sum_nil, pairListSum, Multiset.coe_nil, pairListMultiset,
            add_zero] at hM_sum hM_eq
          by_cases hs22 : 1 ≤ s22
          · -- Subcase 2d-i: absorb one 3-cycle and one (2, 2)-pair via block322
            have hb_even3 := (block_three_rep (2 * q)).cast rfl (neg_one_pow_even_double q) rfl
            have hb_rest2 := block_two_pair_rep (s22 - 1)
            have hcore := (block322.combine hb_even3).combine hb_rest2
            have hM322 : ({3, 2, 2} : Multiset ℕ) + Multiset.replicate (2 * q) 3 +
                Multiset.replicate (2 * (s22 - 1)) 2 = M := by
              rw [hM_eq]
              have hr3 : Multiset.replicate (2 * q + 1) 3 =
                  ({3} : Multiset ℕ) + Multiset.replicate (2 * q) 3 := by
                rw [add_comm (2 * q) 1, Multiset.replicate_add, Multiset.replicate_one]
              have hr2 : Multiset.replicate (2 * s22) 2 =
                  ({2, 2} : Multiset ℕ) + Multiset.replicate (2 * (s22 - 1)) 2 := by
                rw [show 2 * s22 = 2 + 2 * (s22 - 1) by omega, Multiset.replicate_add]
                rfl
              have h322 : ({3, 2, 2} : Multiset ℕ) = ({3} : Multiset ℕ) + ({2, 2} : Multiset ℕ) :=
                rfl
              rw [hr3, hr2, h322]
              ac_rfl
            exact (hcore.combine (BlockSpec.empty rem)).cast (by dsimp [rem]; omega) (by decide)
              (by rw [add_zero, hM322])
          · -- Subcase 2d-ii: s22 = 0 and rem <= 1 with n >= 5 forces 2*q + 1 >= 3 (q >= 1)
            have hs0 : s22 = 0 := by omega
            subst hs0
            have hq1 : 1 ≤ q := by dsimp [rem] at hrem2; omega
            have hb_even3 :=
              (block_three_rep (2 * (q - 1))).cast rfl (neg_one_pow_even_double (q - 1)) rfl
            have hcore := block333.combine hb_even3
            have hM333 : ({3, 3, 3} : Multiset ℕ) + Multiset.replicate (2 * (q - 1)) 3 = M := by
              rw [hM_eq, MulZeroClass.mul_zero, Multiset.replicate_zero, add_zero]
              rw [show 2 * q + 1 = 3 + 2 * (q - 1) by omega, Multiset.replicate_add]
              rfl
            exact (hcore.combine (BlockSpec.empty rem)).cast (by dsimp [rem]; omega) (by decide)
              (by rw [add_zero, hM333])
        · -- Subcase 2c: flip sign on an even-cycle pair with sum >= 6
          have hb1 := (block_three_rep (2 * q + 1)).cast rfl ht_sign rfl
          have hb2 := block_big_odds big hbig 1 (fun _ => rfl)
          have hb3 := block_two_pair_rep s22
          have hb4 := block_big_even_pairs ps hps (-1) (fun h => False.elim (hps_eq h))
          have hcore := ((hb1.combine hb2).combine hb3).combine hb4
          exact (hcore.combine (BlockSpec.empty rem)).cast (by dsimp [rem]; omega) (by decide)
            (by rw [add_zero, ← hM_eq])
      · -- Subcase 2b: flip sign on an odd cycle >= 5
        have hb1 := (block_three_rep (2 * q + 1)).cast rfl ht_sign rfl
        have hb2 := block_big_odds big hbig (-1) (fun h => False.elim (hbig_eq h))
        have hb3 := block_two_pair_rep s22
        have hb4 := block_big_even_pairs ps hps 1 (fun _ => rfl)
        have hcore := ((hb1.combine hb2).combine hb3).combine hb4
        exact (hcore.combine (BlockSpec.empty rem)).cast (by dsimp [rem]; omega) (by decide)
          (by rw [add_zero, ← hM_eq])

/-- Shumyatsky's theorem for alternating groups $A_n$ ($n \ge 5$): every element is a commutator of
two elements of $A_n$ of coprime orders (with $\mathrm{ord}(x)$ odd and $\mathrm{ord}(y) \mid 4$). -/
theorem kourovka_18_117_alternating_proof (n : ℕ) (hn : 5 ≤ n) :
    ∀ g : alternatingGroup (Fin n), ∃ x y : alternatingGroup (Fin n),
      g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) := by
  intro g
  set σ : Perm (Fin n) := g.1
  have hsign : Perm.sign σ = 1 := Perm.mem_alternatingGroup.mp g.2
  have hspec := realize_cycleType n hn σ.cycleType
    (fun L hL => Perm.two_le_of_mem_cycleType hL)
    (even_card_filter_even_of_sign_eq_one hsign)
    (by simpa using σ.sum_cycleType_le)
  rcases hspec with ⟨x₀, y₀, ⟨d, hd, hx₀⟩, hy₀, hsy₀, hct⟩
  have hconj : IsConj ⁅x₀, y₀⁆ σ := Perm.isConj_of_cycleType_eq hct
  rw [isConj_iff] at hconj
  rcases hconj with ⟨τ, hτ⟩
  let x₁ : Perm (Fin n) := τ * x₀ * τ⁻¹
  let y₁ : Perm (Fin n) := τ * y₀ * τ⁻¹
  have hx₁_pow : x₁ ^ d = 1 := by
    dsimp [x₁]
    rw [conj_pow, hx₀, mul_one, mul_inv_cancel]
  have hy₁_pow : y₁ ^ 4 = 1 := by
    dsimp [y₁]
    rw [conj_pow, hy₀, mul_one, mul_inv_cancel]
  have hx₁_mem : x₁ ∈ alternatingGroup (Fin n) :=
    Perm.mem_alternatingGroup.mpr (sign_eq_one_of_odd_pow_eq_one hd hx₁_pow)
  have hy₁_mem : y₁ ∈ alternatingGroup (Fin n) := by
    rw [Perm.mem_alternatingGroup]
    dsimp [y₁]
    rw [map_mul, map_mul, map_inv, hsy₀, mul_one, mul_inv_cancel]
  let X : alternatingGroup (Fin n) := ⟨x₁, hx₁_mem⟩
  let Y : alternatingGroup (Fin n) := ⟨y₁, hy₁_mem⟩
  refine ⟨X, Y, ?_, ?_⟩
  · apply Subtype.ext
    change σ = x₁ * y₁ * x₁⁻¹ * y₁⁻¹
    have hcomm_conj : x₁ * y₁ * x₁⁻¹ * y₁⁻¹ = τ * ⁅x₀, y₀⁆ * τ⁻¹ := by
      dsimp [x₁, y₁]
      rw [commutatorElement_def]
      group
    rw [hcomm_conj, hτ]
  · have hX_pow : X ^ d = 1 := Subtype.ext hx₁_pow
    have hY_pow : Y ^ 4 = 1 := Subtype.ext hy₁_pow
    exact coprime_of_odd_pow_and_pow_four hd hX_pow hY_pow

end Kourovka18117Proofs
