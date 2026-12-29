/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# A spanning vector of a free module of rank one is a free generator

Let `M` be a module over a commutative ring `R` that is free of rank one, with a free generator
`m`: the map `c ↦ c • m` from `R` to `M` is a bijection. Then every vector `m'` that spans `M`
is a free generator too (`Submodule.bijective_smul_of_span_singleton_eq_top`). Indeed
`m' = a • m` and `m = b • m'`, so `(b * a) • m = m` and `b * a = 1`: the scalar `a` is a unit.
-/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `c ↦ c • m` is a bijection from `R` onto `M`, then so is `c ↦ c • m'` for every `m'` that
spans `M`. -/
theorem bijective_smul_of_span_singleton_eq_top {m m' : M}
    (hm : Function.Bijective fun c : R ↦ c • m) (hm' : (R ∙ m') = ⊤) :
    Function.Bijective fun c : R ↦ c • m' := by
  obtain ⟨a, rfl⟩ := hm.2 m'
  obtain ⟨b, hb⟩ := (span_singleton_eq_top_iff R (a • m)).1 hm' m
  have hba : b * a = 1 := hm.1 (by simpa [mul_smul] using hb)
  refine ⟨fun c c' hcc' ↦ ?_, fun x ↦ ?_⟩
  · have h : c * a = c' * a := hm.1 (by simpa only [mul_smul] using hcc')
    calc c = c * a * b := by rw [mul_assoc, mul_comm a, hba, mul_one]
      _ = c' := by rw [h, mul_assoc, mul_comm a, hba, mul_one]
  · obtain ⟨c, rfl⟩ := hm.2 x
    exact ⟨c * b, by simp only [← mul_smul, mul_assoc, hba, mul_one]⟩

end Submodule

end
