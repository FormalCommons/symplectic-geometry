/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Analysis.Convex.Basic

/-!
# Bilinear forms that are positive on chosen pairs of vectors

Two elementary facts about the taming condition `0 < B v (J v)`, stated for bilinear forms that
need not be alternating:

* `LinearMap.BilinForm.nondegenerate_of_apply_pos`: a real bilinear form `B` with
  `0 < B v (J v)` for every nonzero `v`, for an almost complex structure `J`, is nondegenerate.
* `LinearMap.BilinForm.sub_smul_add_smul_apply_pos`: if `0 < B₀ v w` and `0 < B₁ v w`, then
  `0 < ((1 - t) • B₀ + t • B₁) v w` for `t ∈ [0, 1]`, over any linearly ordered field. Applied
  to `w = J v`, this says that the forms taming one `J` form a convex set.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

namespace LinearMap.BilinForm

/-- A real bilinear form `B` with `B v (J v) > 0` for every nonzero `v`, for an almost complex
structure `J`, is nondegenerate. Neither symmetry nor alternation of `B` is needed: a vector `v`
that pairs to zero on the left with everything has `B v (J v) = 0`, and one that pairs to zero on
the right has `B (-J v) (J (-J v)) = B (-J v) v = 0`. -/
theorem nondegenerate_of_apply_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {J : TauCeti.AlmostComplexStructure V}
    (hJ : ∀ v, v ≠ 0 → 0 < B v (J v)) : B.Nondegenerate := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · by_contra h
    exact (hJ v h).ne' (hv (J v))
  · by_contra h
    have h' : -J v ≠ 0 := fun h0 ↦ h (by simpa using congrArg J (neg_eq_zero.1 h0))
    have hpos := hJ _ h'
    rw [map_neg J.toLinearMap, J.apply_apply, neg_neg] at hpos
    exact hpos.ne' (hv _)

/-- Positivity of one pairing is kept along the segment between two bilinear forms: if
`B₀ v w > 0` and `B₁ v w > 0`, then `((1 - t) B₀ + t B₁) v w > 0` for `t ∈ [0, 1]`. -/
theorem sub_smul_add_smul_apply_pos {R V : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup V] [Module R V] {B₀ B₁ : LinearMap.BilinForm R V}
    {v w : V} {t : R} (h₀ : 0 < B₀ v w) (h₁ : 0 < B₁ v w) (ht : t ∈ Set.Icc (0 : R) 1) :
    0 < ((1 - t) • B₀ + t • B₁) v w := by
  simpa using convex_Ioi (0 : R) h₀ h₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

end LinearMap.BilinForm

end
