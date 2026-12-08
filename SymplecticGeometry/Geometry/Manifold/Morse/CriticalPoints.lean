/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Jet
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.RegularValue.Open
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.Jet
import SymplecticGeometry.Topology.DiscreteSubset

/-!
# Finiteness of isolated critical points, and critical points in charts

If each critical point of a `C¹` function `f` in a compact set `K` is isolated among the critical
points of `f`, then `K` holds only finitely many critical points
(`TauCeti.finite_criticalPoints_inter_of_forall_eventually_notMem`), since the critical set is
closed (`TauCeti.isClosed_criticalPoints`). No Morse condition is assumed, so this
serves Morse functions, whose critical points are isolated because they are nondegenerate, as well
as generalized Morse functions, whose degenerate critical points are of birth–death type.

## Implementation notes

The statement is Tau Ceti's
`TauCeti.finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint`, with the
isolation of each critical point as the hypothesis in place of its nondegeneracy. The proof applies
`IsClosed.finite_inter_of_forall_eventually_notMem`, which holds for every closed set, to the
critical set.

The same isolation makes the critical set of a Morse function discrete
(`TauCeti.IsMorse.isDiscrete_criticalPoints`).

A function with no critical point in `f ⁻¹' t` has none in `f ⁻¹' s` for `s ⊆ t`
(`TauCeti.criticalPoints_inter_preimage_eq_empty_of_subset`).

The critical values of a `C¹` real function that is a closed map, such as a proper one, keep a
positive distance from each regular value, since its regular values form an open set (Tau Ceti's
`TauCeti.isOpen_setOf_isRegularValue_of_isClosedMap`). So below a regular value `c` there is an
interval `[c - s, c)` with no critical value
(`TauCeti.IsRegularValue.exists_pos_criticalPoints_inter_preimage_Icc_sub_eq`). For the same
reason, if every critical value of such a function lies below `c`, then all lie below some
`c' < c` (`TauCeti.exists_lt_criticalPoints_subset_preimage_Iio`).

By the chain rule, if `φ y` is a critical point of `f` and `f` and `φ` are differentiable there,
then `y` is a critical point of `f ∘ φ` (`TauCeti.mem_criticalPoints_comp`).

A differentiable real function `g` with no zero has the same critical points as `-log ∘ g`
(`TauCeti.criticalPoints_neg_log_comp`), by Tau Ceti's `TauCeti.mem_criticalPoints_scalar_comp_iff`,
since the derivative `-1/s` of `s ↦ -log s` vanishes nowhere.

Adding a constant to `f`, or subtracting one, does not change its critical points
(`TauCeti.criticalPoints_add_const`, `TauCeti.criticalPoints_sub_const`), by Tau Ceti's
`TauCeti.mvfderiv_add_const`.

On a boundaryless manifold, criticality at the point over `z` in the target of an extended chart
is the vanishing of the first chart jet `ContMDiffMap.chartIteratedFDeriv g a 1` at `z`
(`TauCeti.extChartAt_symm_mem_criticalPoints_iff`), by Tau Ceti's
`TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero`. This is how the open conditions on
critical points of `PositiveDirection.lean` and `ComplexNegativity.lean` are read on jets.

Read in a partial diffeomorphism `ψ` onto an open subset of a normed space, a real function has
zero derivative at `ψ x` exactly when `x` is one of its critical points
(`PartialDiffeomorph.fderiv_comp_symm_eq_zero_iff`), by Tau Ceti's
`IsLocalDiffeomorphAt.mem_criticalPoints_comp_iff` applied to `ψ.symm`.
-/

public section

open Set Filter ContMDiffMap
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {f : M → ℝ}

/-- If every critical point of a `C¹` function `f` in a compact set `K` has a punctured
neighbourhood free of critical points, then `K` contains only finitely many critical points
of `f`. Nothing is assumed about the critical points outside `K`. -/
theorem finite_criticalPoints_inter_of_forall_eventually_notMem (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∈ criticalPoints I f ∩ K, ∀ᶠ y in 𝓝[≠] x, y ∉ criticalPoints I f) :
    (criticalPoints I f ∩ K).Finite :=
  (isClosed_criticalPoints hf).finite_inter_of_forall_eventually_notMem hK h

/-- The critical points of a Morse function form a discrete set. -/
theorem IsMorse.isDiscrete_criticalPoints (hf : IsMorse I f) : IsDiscrete (criticalPoints I f) :=
  isDiscrete_iff_nhdsNE.2 fun _ hx ↦ inf_principal_eq_bot.2
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hx).eventually_notMem_criticalPoints

omit [IsManifold I 1 M] in
/-- If `f` has no critical point in `f ⁻¹' t`, then it has none in `f ⁻¹' s` for `s ⊆ t`. -/
theorem criticalPoints_inter_preimage_eq_empty_of_subset {s t : Set ℝ} (hst : s ⊆ t)
    (hc : criticalPoints I f ∩ f ⁻¹' t = ∅) : criticalPoints I f ∩ f ⁻¹' s = ∅ :=
  eq_empty_of_subset (inter_subset_inter_right _ (preimage_mono hst)) hc

/-- If `c` is a regular value of a `C¹` function `f : M → ℝ` that is a closed map, then for some
`s > 0` and every `b`, the critical points of `f` with value in `[c - s, b]` are those with value
in `[c, b]`. -/
theorem IsRegularValue.exists_pos_criticalPoints_inter_preimage_Icc_sub_eq {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) f c) {n : WithTop ℕ∞} (hf : ContMDiff I 𝓘(ℝ) n f) (hn : 1 ≤ n)
    (hcl : IsClosedMap f) :
    ∃ s, 0 < s ∧ ∀ b, criticalPoints I f ∩ f ⁻¹' Icc (c - s) b =
      criticalPoints I f ∩ f ⁻¹' Icc c b := by
  obtain ⟨s, hs, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_setOf_isRegularValue_of_isClosedMap hf hn hcl) c hc
  refine ⟨s / 2, half_pos hs, fun b ↦ ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Icc]
  refine ⟨fun hx ↦ ⟨hx.1, ?_, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩⟩
  by_contra! h
  refine isRegularValue_iff_notMem_image_criticalPoints.1 (hball ?_) ⟨x, hx.1, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.2.1]

/-- If every critical point of a `C¹` function `f : M → ℝ` that is a closed map takes a value
below `c`, then every critical point takes a value below some `c' < c`. -/
theorem exists_lt_criticalPoints_subset_preimage_Iio (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hcl : IsClosedMap f) {c : ℝ} (hc : criticalPoints I f ⊆ f ⁻¹' Iio c) :
    ∃ c' < c, criticalPoints I f ⊆ f ⁻¹' Iio c' := by
  have hc' : c ∈ (f '' criticalPoints I f)ᶜ := by
    rintro ⟨x, hx, rfl⟩
    exact lt_irrefl _ (hc hx)
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (hcl _ (isClosed_criticalPoints hf)).isOpen_compl c hc'
  refine ⟨c - r / 2, by linarith, fun x hx ↦ mem_Iio.2 ?_⟩
  by_contra! h
  refine hball ?_ ⟨x, hx, rfl⟩
  have : f x < c := hc hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

omit [IsManifold I 1 M] in
/-- If `φ y` is a critical point of `f`, where `f` is differentiable, and `φ` is differentiable
at `y`, then `y` is a critical point of `f ∘ φ`. -/
theorem mem_criticalPoints_comp {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {φ : M' → M} {y : M'} (hf : MDifferentiableAt I 𝓘(ℝ) f (φ y))
    (hφ : MDifferentiableAt I' I φ y) (hcrit : φ y ∈ criticalPoints I f) :
    y ∈ criticalPoints I' (f ∘ φ) := by
  rw [mem_criticalPoints_iff_mfderiv_eq_zero] at hcrit ⊢
  rw [mfderiv_comp y hf hφ, hcrit, ContinuousLinearMap.zero_comp]

omit [IsManifold I 1 M] in
/-- If `g` is differentiable and has no zero, then `y ↦ -log (g y)` has the same critical points
as `g`. -/
theorem criticalPoints_neg_log_comp {g : M → ℝ} (hg : MDifferentiable I 𝓘(ℝ) g)
    (hg₀ : ∀ x, g x ≠ 0) :
    criticalPoints I (fun y ↦ -Real.log (g y)) = criticalPoints I g :=
  Set.ext fun x ↦ mem_criticalPoints_scalar_comp_iff (φ := fun t ↦ -Real.log t) (hg x)
    (by simpa [Real.deriv_log] using hg₀ x)

omit [IsManifold I 1 M] in
/-- Adding a constant to a function does not change its critical points. -/
@[simp]
theorem criticalPoints_add_const (f : M → ℝ) (c : ℝ) :
    criticalPoints I (fun y ↦ f y + c) = criticalPoints I f :=
  Set.ext fun x ↦ by simp only [mem_criticalPoints, mvfderiv_add_const]

omit [IsManifold I 1 M] in
/-- Subtracting a constant from a function does not change its critical points. -/
@[simp]
theorem criticalPoints_sub_const (f : M → ℝ) (c : ℝ) :
    criticalPoints I (fun y ↦ f y - c) = criticalPoints I f := by
  simp only [sub_eq_add_neg, criticalPoints_add_const]

section Chart

omit [IsManifold I 1 M]

variable [I.Boundaryless] {n : WithTop ℕ∞} [IsManifold I n M]

/-- On a boundaryless manifold, the point of `M` over a point `z` of the target of the extended
chart at `a` is a critical point of a `C^n` function `g`, `n ≥ 1`, exactly when the first chart
jet of `g` at `a` vanishes at `z`. -/
theorem extChartAt_symm_mem_criticalPoints_iff (hn : ((1 : ℕ) : WithTop ℕ∞) ≤ n)
    (g : C^n⟮I, M; 𝓘(ℝ), ℝ⟯) (a : M) (z : (extChartAt I a).target) :
    (extChartAt I a).symm z ∈ criticalPoints I g ↔ chartIteratedFDeriv g a 1 hn z = 0 := by
  rw [mem_criticalPoints, mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
    (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn)
      (IsManifold.chart_mem_maximalAtlas a)) (extChartAt_symm_mem_chart_source z.property),
    ← extChartAt.eq_1, (extChartAt I a).right_inv z.property, chartIteratedFDeriv_one_eq_zero_iff]

end Chart

end TauCeti

/-- Read in a partial diffeomorphism `ψ` of class `C^n`, `n ≠ 0`, a real function `h` has zero
derivative at `ψ x`, for `x ∈ ψ.source`, exactly when its differential at `x` is zero. -/
theorem PartialDiffeomorph.fderiv_comp_symm_eq_zero_iff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : WithTop ℕ∞} (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) (hn : n ≠ 0)
    {h : M → ℝ} {x : M} (hx : x ∈ ψ.source) :
    fderiv ℝ (h ∘ ψ.symm) (ψ x) = 0 ↔ mfderiv I 𝓘(ℝ) h x = 0 := by
  rw [← TauCeti.mem_criticalPoints_iff_fderiv_eq_zero,
    (ψ.symm.isLocalDiffeomorphAt _ _ _ (ψ.map_source hx)).mem_criticalPoints_comp_iff
      (ENat.one_le_iff_ne_zero_withTop.2 hn),
    TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero]
  exact iff_of_eq (congrArg (fun z ↦ mfderiv I 𝓘(ℝ) h z = 0) (ψ.left_inv hx))

end
