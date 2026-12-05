/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Support

/-!
# The support of `∂bar`

The operator `∂bar` of an almost complex structure does not enlarge the topological support of a
smooth form (`TauCeti.SmoothAlmostComplexStructure.tsupport_delBar_subset`): it is a sum of type
projections, which act pointwise, of exterior derivatives, which are local. The proof follows Tau
Ceti's `TauCeti.RoughForm.tsupport_mextDeriv_subset` for the exterior derivative. Hence `∂bar`
of a compactly supported form is compactly supported
(`TauCeti.SmoothAlmostComplexStructure.isCompact_tsupport_delBar`).

## Main results

* `TauCeti.SmoothAlmostComplexStructure.tsupport_delBar_subset`: the support of `∂bar φ` lies in
  the support of `φ`.
* `TauCeti.SmoothAlmostComplexStructure.isCompact_tsupport_delBar`: `∂bar` preserves compact
  support.
* `TauCeti.SmoothAlmostComplexStructure.delBar_eq_zero_of_notMem_tsupport`: `∂bar φ` vanishes
  off the support of `φ`.
* `TauCeti.SmoothAlmostComplexStructure.delBar_ofFunction_eq_zero_of_notMem_tsupport`: `∂bar`
  of the `0`-form of a smooth function vanishes off the support of the function.
* `TauCeti.SmoothAlmostComplexStructure.delBar_eq_zero_of_eventually_eq_zero`: `∂bar φ` vanishes
  at a point near which `φ` vanishes.
* `TauCeti.SmoothAlmostComplexStructure.delBar_eq_zero_of_notMem_of_isClosed`: `∂bar φ` vanishes
  off a closed set off which `φ` vanishes.
* `TauCeti.SmoothAlmostComplexStructure.delBar_congr_of_eventuallyEq`: `∂bar φ` at a point only
  depends on the germ of `φ` there.

## References

* [P. Griffiths, J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978], Chapter 0,
  Section 2.
-/

public section

open Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ} (J : SmoothAlmostComplexStructure I M)

/-- `∂bar` does not enlarge the topological support of a smooth form. -/
theorem tsupport_delBar_subset (φ : SmoothForm I M F k) :
    _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) (J.delBar φ).val ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ.val := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ.val)
  by_contra hnot
  have hz : ∀ᶠ y in 𝓝 x, φ.val y = 0 :=
    Filter.mem_of_superset
      ((isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ.val).isOpen_compl.mem_nhds hnot)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin k]→L[ℝ] F) hy
  refine hx ?_
  rw [delBar_apply]
  simp only [coe_typeProjection, Submodule.coe_sum, Finset.sum_apply, mextDerivₗ_apply]
  refine Finset.sum_eq_zero fun pq _ ↦ ?_
  rw [mextDeriv_congr_of_eventuallyEq (η := 0) (hz.mono fun y hy ↦ by simp [hy]),
    mextDeriv_zero]
  exact map_zero _

/-- `∂bar` of a smooth form with compact topological support has compact topological support. -/
theorem isCompact_tsupport_delBar {φ : SmoothForm I M F k}
    (hφ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ.val)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) (J.delBar φ).val) :=
  hφ.of_isClosed_subset (isClosed_tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) _)
    (J.tsupport_delBar_subset φ)

/-- `∂bar φ` vanishes off the topological support of `φ`. -/
theorem delBar_eq_zero_of_notMem_tsupport {φ : SmoothForm I M F k} {x : M}
    (hx : x ∉ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ.val) : (J.delBar φ).val x = 0 :=
  image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) fun h ↦
    hx (J.tsupport_delBar_subset φ h)

/-- `∂bar` of the `0`-form of a smooth function `f` vanishes off the topological support of `f`. -/
theorem delBar_ofFunction_eq_zero_of_notMem_tsupport (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) {x : M}
    (hx : x ∉ tsupport f) : (J.delBar (SmoothForm.ofFunction f)).val x = 0 :=
  image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin (0 + 1)]→L[ℝ] F) fun h ↦ hx <| by
    simpa [SmoothForm.coe_ofFunction f, RoughForm.tsupport_ofFunction] using
      J.tsupport_delBar_subset (SmoothForm.ofFunction f) h

/-- `∂bar φ` vanishes at a point `x` near which `φ` vanishes. -/
theorem delBar_eq_zero_of_eventually_eq_zero {φ : SmoothForm I M F k} {x : M}
    (h : ∀ᶠ y in 𝓝 x, φ.val y = 0) : (J.delBar φ).val x = 0 :=
  -- The zero of the fibre is that of the alternating maps, up to the bundle synonym.
  J.delBar_eq_zero_of_notMem_tsupport (notMem_tsupport_iff_eventuallyEq.2 (h.mono fun _ hy ↦ hy))

/-- `∂bar φ` vanishes off a closed set `K` off which `φ` vanishes. -/
theorem delBar_eq_zero_of_notMem_of_isClosed {φ : SmoothForm I M F k} {K : Set M}
    (hK : IsClosed K) (hφ : ∀ x ∉ K, φ.val x = 0) {x : M} (hx : x ∉ K) :
    (J.delBar φ).val x = 0 :=
  J.delBar_eq_zero_of_eventually_eq_zero ((hK.isOpen_compl.eventually_mem hx).mono hφ)

/-- `∂bar φ` at a point `x` only depends on the germ of `φ` at `x`: smooth forms that agree near
`x` have the same `∂bar` at `x`. -/
theorem delBar_congr_of_eventuallyEq {φ η : SmoothForm I M F k} {x : M}
    (h : ∀ᶠ y in 𝓝 x, φ.val y = η.val y) : (J.delBar φ).val x = (J.delBar η).val x := by
  have h0 := J.delBar_eq_zero_of_eventually_eq_zero (φ := φ - η)
    (h.mono fun y hy ↦ sub_eq_zero.2 hy)
  rw [map_sub] at h0
  exact sub_eq_zero.1 h0

end TauCeti.SmoothAlmostComplexStructure
