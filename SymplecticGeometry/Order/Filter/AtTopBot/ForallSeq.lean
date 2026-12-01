/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Eventual bounds uniform in a parameter, from bounds along every sequence

Let `P n k a` be a property of a level `n : ℕ`, an index `k : ℕ` and a parameter `a`, that
weakens as `n` grows. If, for every choice `x : ℕ → α` of a parameter for each index, some level
`n` has `P n k (x k)` for all large `k`, then some level has `P n k a` for all large `k` and
all `a` at once (`Filter.exists_eventually_forall_of_forall_seq`). Otherwise, for each `n` there
are infinitely many `k` with a parameter at which `P n k` fails; Mathlib's
`Filter.extraction_forall_of_frequently` picks a strictly increasing sequence of such `k`, and
the parameters picked there form a sequence along which no level works.

The two corollaries are the forms in which estimates usually come: a constant `C` that may only
grow (`Filter.exists_eventually_forall_of_forall_seq'`), and a radius `R > 0` that may only
shrink together with a constant `C` that may only grow
(`Filter.exists_pos_eventually_forall_of_forall_seq`). They turn estimates proved for one
sequence of objects, at every point, into estimates for a family of objects depending on the
point, uniform in that point, once the hypotheses hold along every sequence of points.
-/

public section

open Filter

namespace Filter

variable {α : Type*}

/-- If `P n k a` weakens as `n` grows, and along every sequence `x` of parameters some level
`n` has `P n k (x k)` for all large `k`, then some level has `P n k a` for all large `k`,
uniformly in `a`. -/
theorem exists_eventually_forall_of_forall_seq {P : ℕ → ℕ → α → Prop}
    (hP : ∀ ⦃m n⦄, m ≤ n → ∀ k a, P m k a → P n k a)
    (h : ∀ x : ℕ → α, ∃ n, ∀ᶠ k in atTop, P n k (x k)) :
    ∃ n, ∀ᶠ k in atTop, ∀ a, P n k a := by
  by_contra! hne
  have hfr : ∀ n, ∃ᶠ k in atTop, ∃ a, ¬P n k a := fun n ↦ by
    simpa [Filter.not_eventually] using hne n
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hfr
  choose a ha using hφP
  obtain ⟨m, hm⟩ := h fun k ↦ a (Function.invFun φ k)
  obtain ⟨n, hn, hmn⟩ := ((hφ.tendsto_atTop.eventually hm).and (eventually_ge_atTop m)).exists
  refine ha n (hP hmn _ _ ?_)
  simpa [Function.leftInverse_invFun hφ.injective n] using hn

/-- If `P C k a` weakens as the constant `C` grows, and along every sequence `x` of parameters
some `C` has `P C k (x k)` for all large `k`, then some `C` has `P C k a` for all large `k`,
uniformly in `a`. -/
theorem exists_eventually_forall_of_forall_seq' {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [Archimedean R] {P : R → ℕ → α → Prop}
    (hP : ∀ ⦃C C'⦄, C ≤ C' → ∀ k a, P C k a → P C' k a)
    (h : ∀ x : ℕ → α, ∃ C, ∀ᶠ k in atTop, P C k (x k)) :
    ∃ C, ∀ᶠ k in atTop, ∀ a, P C k a := by
  obtain ⟨n, hn⟩ := exists_eventually_forall_of_forall_seq (P := fun n ↦ P n)
    (fun m n hmn k a ↦ hP (Nat.mono_cast hmn) k a) fun x ↦ by
      obtain ⟨C, hC⟩ := h x
      obtain ⟨n, hn⟩ := exists_nat_ge C
      exact ⟨n, hC.mono fun k ↦ hP hn k (x k)⟩
  exact ⟨n, hn⟩

/-- If `P R C k a` weakens as the radius `R > 0` shrinks and as the constant `C` grows, and along
every sequence `x` of parameters some `R > 0` and `C` have `P R C k (x k)` for all large `k`,
then some `R > 0` and `C` have `P R C k a` for all large `k`, uniformly in `a`. -/
theorem exists_pos_eventually_forall_of_forall_seq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {P : K → K → ℕ → α → Prop}
    (hP : ∀ ⦃R R' C C'⦄, 0 < R' → R' ≤ R → C ≤ C' → ∀ k a, P R C k a → P R' C' k a)
    (h : ∀ x : ℕ → α, ∃ R > 0, ∃ C, ∀ᶠ k in atTop, P R C k (x k)) :
    ∃ R > 0, ∃ C, ∀ᶠ k in atTop, ∀ a, P R C k a := by
  have hpos (n : ℕ) : (0 : K) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  obtain ⟨n, hn⟩ := exists_eventually_forall_of_forall_seq (P := fun n ↦ P (1 / (n + 1)) n)
    (fun m n hmn k a ↦ hP (hpos n) (Nat.one_div_le_one_div hmn) (Nat.cast_le.2 hmn) k a)
    fun x ↦ by
      obtain ⟨R, hR, C, hC⟩ := h x
      obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hR
      obtain ⟨m₂, hm₂⟩ := exists_nat_ge C
      refine ⟨max m₁ m₂, hC.mono fun k ↦ hP (hpos _) ?_ ?_ k (x k)⟩
      · exact (Nat.one_div_le_one_div (le_max_left m₁ m₂)).trans hm₁.le
      · exact hm₂.trans (Nat.cast_le.2 (le_max_right m₁ m₂))
  exact ⟨1 / (n + 1), hpos n, n, hn⟩

end Filter

end
