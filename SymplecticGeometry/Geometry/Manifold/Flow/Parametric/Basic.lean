/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.Parametric
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# Smooth families of vector fields and their flows

For a family `v a` of vector fields on `M`, indexed by the points `a` of a manifold `N` and
jointly `C^n` in `(a, x)` with `1 ≤ n`, Tau Ceti's `TauCeti.contMDiffAt_flowOf_param` shows that
the flow `(a, t, x) ↦ flowOf (v a) t x` is `C^n` at every point where `(t, x)` lies in the flow
domain of `v a`. When every field of the family is complete, that is every point, and this file
states the global form; on a compact manifold every `C¹` field is complete, by Tau Ceti's
`TauCeti.isCompleteVectorField_of_compactSpace`. These are the autonomous counterparts of
`TauCeti.contMDiff_timeDependentFlowOf_param_of_complete` in
`SymplecticGeometry.Geometry.Manifold.Flow.TimeDependent`.

It also gives the simplest such family: a field perturbed by a finite family of fields,
`X₀ + ∑ i, s i • Y i` with parameter `s : ι → ℝ`. When the combinations of another family `Z`
are those of `Y` under a continuous linear map `R` of the parameters, the parameter derivative
for `Z` is that for `Y` composed with `R` (`TauCeti.mfderiv_flowOf_add_sum_smul_comp_eq`). This
is the analogue on a manifold of Tau Ceti's `TauCeti.fst_fderiv_perturbedFlow_inr_eq`
(`TauCeti/Analysis/Calculus/Morse/MorseSmale/Perturbation.lean`), proved here by the chain rule,
since the flow of one family is that of the other composed with `R`, where Tau Ceti compares the
two Duhamel integrals.

## Main declarations

* `ContMDiff.add_sum_smul_param`: the family `X₀ + ∑ i, s i • Y i` is jointly `C^n` in `(s, x)`.
  It is Tau Ceti's `ContMDiff.add_clm_apply_param` for the linear map `s ↦ ∑ i, s i • Y i x`.
* `TauCeti.contMDiff_flowOf_param`: the flow of a jointly `C^n` family of complete fields is `C^n`
  in the parameter, the time and the point.
* `TauCeti.contMDiff_flowOf_param_of_compactSpace`: the same on a compact manifold, with no
  completeness hypothesis.
* `TauCeti.contMDiff_flowOf_add_sum_smul`: on a compact manifold, the flow of the family
  `X₀ + ∑ i, s i • Y i` of `C^n` fields is `C^n` in the parameter, the time and the point.
* `TauCeti.mdifferentiable_flowOf_add_sum_smul`: for fixed time and point, that flow is
  differentiable in the parameter.
* `TauCeti.exists_pos_forall_flowOf_add_sum_smul_mem`: for small parameters, that flow keeps the
  time-`T` images of a compact set in an open set that contains its unperturbed images.
* `TauCeti.mfderiv_flowOf_add_sum_smul_eq_mfderiv_zero`: the derivative of that flow in the
  parameter at `s` is the derivative at `0` for the perturbations of `X₀ + ∑ i, s i • Y i`.
* `TauCeti.mfderiv_flowOf_add_sum_smul_comp_eq`: the parameter derivative for a family whose
  combinations are those of `Y` under a linear map `R` is that for `Y` composed with `R`.
-/

public section

open scoped ContDiff Manifold

section Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω} {X₀ : (x : M) → TangentSpace I x}
  {Y : ι → (x : M) → TangentSpace I x}

/-- **A field perturbed by a finite family of fields is a smooth family.** If `X₀` and every
`Y i` are `C^n` vector fields, the fields `X₀ + ∑ i, s i • Y i` form a family that is jointly
`C^n` in the parameter `s : ι → ℝ` and the point. -/
theorem ContMDiff.add_sum_smul_param
    (hX₀ : ContMDiff I I.tangent n (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent n (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I.tangent n
      (fun z : (ι → ℝ) × M ↦ (⟨z.2, (X₀ + ∑ i, z.1 i • Y i) z.2⟩ : TangentBundle I M)) := by
  have h := hX₀.add_clm_apply_param (Λ := ι → ℝ)
    (W := fun x ↦ ∑ i, (ContinuousLinearMap.proj i).smulRight (Y i x))
    fun s ↦ by
      simpa using ContMDiff.sum_section fun i _ ↦ (hY i).const_smul_section (a := s i)
  convert h using 3 with z
  simp [Finset.sum_apply]

end Family

namespace TauCeti

section Recentre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace I x} {Y : ι → (x : M) → TangentSpace I x}

/-- **Re-centring the parameter of a perturbed flow.** For every parameter `s`, the derivative at
`s` of `s' ↦ flowOf (X₀ + ∑ i, s' i • Y i) t x` is the derivative at `0` of the same map for the
perturbations `(X₀ + ∑ i, s i • Y i) + ∑ i, r i • Y i` of the field `X₀ + ∑ i, s i • Y i`. -/
theorem mfderiv_flowOf_add_sum_smul_eq_mfderiv_zero (s : ι → ℝ) (t : ℝ) (x : M) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) t x) s =
      mfderiv 𝓘(ℝ, ι → ℝ) I
        (fun r : ι → ℝ ↦ flowOf ((X₀ + ∑ i, s i • Y i) + ∑ i, r i • Y i) t x) 0 := by
  have h : (fun r : ι → ℝ ↦ flowOf ((X₀ + ∑ i, s i • Y i) + ∑ i, r i • Y i) t x) =
      fun r ↦ flowOf (X₀ + ∑ i, (r + s) i • Y i) t x := by
    funext r
    congr 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  rw [h, mfderiv_comp_add_right (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) t x) 0 s,
    zero_add]

end Recentre

variable {E H M F H₁ N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H₁] {J : ModelWithCorners ℝ F H₁}
  [TopologicalSpace N] [ChartedSpace H₁ N]
  [T2Space M] [BoundarylessManifold I M] [CompleteSpace E] [CompleteSpace F] [T2Space N]
  [BoundarylessManifold J N] [IsManifold I 1 M] [IsManifold J 1 N]
  {v : N → (x : M) → TangentSpace I x} {n : ℕ∞}

/-- **The flow of a smooth family of complete fields is smooth in the parameter.** If the family
`v` is jointly `C^n` in `(a, x)`, with `1 ≤ n`, and every field `v a` is complete, then the flow
`(a, t, x) ↦ flowOf (v a) t x` is `C^n` on `N × ℝ × M`. -/
theorem contMDiff_flowOf_param (hn : 1 ≤ n) [IsManifold I n M] [IsManifold J n N]
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hc : ∀ a, IsCompleteVectorField (v a)) :
    ContMDiff (J.prod (𝓘(ℝ).prod I)) I n (fun y : N × ℝ × M ↦ flowOf (v y.1) y.2.1 y.2.2) :=
  fun y ↦ contMDiffAt_flowOf_param hn hv ((hc y.1).mem_flowDomain y.2.1 y.2.2)

/-- **On a compact manifold, the flow of a smooth family is smooth in the parameter.** If `M` is
compact and the family `v` is jointly `C^n` in `(a, x)`, with `1 ≤ n`, then the flow
`(a, t, x) ↦ flowOf (v a) t x` is `C^n` on `N × ℝ × M`. Every field `v a` is complete by
`isCompleteVectorField_of_compactSpace`, so the flow is defined everywhere. -/
theorem contMDiff_flowOf_param_of_compactSpace [CompactSpace M] (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n N]
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M))) :
    ContMDiff (J.prod (𝓘(ℝ).prod I)) I n (fun y : N × ℝ × M ↦ flowOf (v y.1) y.2.1 y.2.2) :=
  contMDiff_flowOf_param hn hv fun a ↦
    isCompleteVectorField_of_compactSpace ((hv.apply_param a).of_le (mod_cast hn))

section AddSumSmul

variable [CompactSpace M] {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace I x}
  {Y : ι → (x : M) → TangentSpace I x}

/-- **The flow of a finite family of perturbations is `C^n` in the parameter.** On a compact
Hausdorff boundaryless `C^n` manifold, with `1 ≤ n`, let `X₀` and every `Y i` be `C^n` vector
fields. Each field `X₀ + ∑ i, s i • Y i` is complete by `isCompleteVectorField_of_compactSpace`,
so its flow is defined everywhere; the flow `(s, t, x) ↦ flowOf (X₀ + ∑ i, s i • Y i) t x` is
`C^n` on `(ι → ℝ) × ℝ × M`. -/
theorem contMDiff_flowOf_add_sum_smul (hn : 1 ≤ n) [IsManifold I n M]
    (hX₀ : ContMDiff I I.tangent n (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent n (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ).prod I)) I n
      (fun y : (ι → ℝ) × ℝ × M ↦ flowOf (X₀ + ∑ i, y.1 i • Y i) y.2.1 y.2.2) := by
  let v : (ι → ℝ) → (x : M) → TangentSpace I x := fun s ↦ X₀ + ∑ i, s i • Y i
  exact contMDiff_flowOf_param_of_compactSpace (v := v) hn (hX₀.add_sum_smul_param hY)

/-- **The flow of a finite family of perturbations is differentiable in the parameter.** In the
setting of `TauCeti.contMDiff_flowOf_add_sum_smul`, for each time `t` and point `x` the map
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) t x` is differentiable on `ι → ℝ`. -/
theorem mdifferentiable_flowOf_add_sum_smul (hn : 1 ≤ n) [IsManifold I n M]
    (hX₀ : ContMDiff I I.tangent n (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent n (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M))) (t : ℝ)
    (x : M) :
    MDifferentiable 𝓘(ℝ, ι → ℝ) I (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) t x) :=
  ((contMDiff_flowOf_add_sum_smul hn hX₀ hY).comp
    (contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const))).mdifferentiable
      (ENat.one_le_iff_ne_zero_withTop.1 (mod_cast hn))

/-- **Small parameters keep the time-`T` images of a compact set in an open set.** On a compact
Hausdorff boundaryless `C^n` manifold, with `1 ≤ n`, let `X₀` and every `Y i` be `C^n` vector
fields, `C` a compact set, `U` an open set and `T` a time such that `flowOf X₀ T x ∈ U` for every
`x ∈ C`. Then there is `δ > 0` such that `flowOf (X₀ + ∑ i, s i • Y i) T x ∈ U` for every `s` with
`‖s‖ < δ` and every `x ∈ C`. -/
theorem exists_pos_forall_flowOf_add_sum_smul_mem (hn : 1 ≤ n) [IsManifold I n M]
    (hX₀ : ContMDiff I I.tangent n (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent n (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M)))
    {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) {T : ℝ}
    (hCU : ∀ x ∈ C, flowOf X₀ T x ∈ U) :
    ∃ δ > 0, ∀ s : ι → ℝ, ‖s‖ < δ → ∀ x ∈ C, flowOf (X₀ + ∑ i, s i • Y i) T x ∈ U := by
  have hcont : Continuous fun z : (ι → ℝ) × M ↦ flowOf (X₀ + ∑ i, z.1 i • Y i) T z.2 :=
    (contMDiff_flowOf_add_sum_smul hn hX₀ hY).continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have h0 : X₀ + ∑ i, (0 : ι → ℝ) i • Y i = X₀ := by simp
  have hev := hC.eventually_forall_of_forall_eventually (x₀ := (0 : ι → ℝ))
    (P := fun s x ↦ flowOf (X₀ + ∑ i, s i • Y i) T x ∈ U) fun x hx ↦
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simp only [h0]; exact hCU x hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ, hδ, fun s hs ↦ hball (by rwa [dist_zero_right])⟩

/-- **The parameter derivative of a family written through another.** On a compact Hausdorff
boundaryless `C¹` manifold modelled on a complete space, let `X₀` and every `Y i` be `C¹` vector
fields, `Z : κ → _` a finite family of vector fields and `R : (κ → ℝ) →L[ℝ] (ι → ℝ)` a
continuous linear map with `∑ k, r k • Z k = ∑ i, R r i • Y i` for every `r`. Then for every
time `T`, point `x` and parameter `r`, the derivative at `R r` of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) T x`, composed with `R`, is the derivative at `r` of
`r' ↦ flowOf (X₀ + ∑ k, r' k • Z k) T x`. For instance, if
`Y = Sum.elim W Z` and `R` extends a parameter of `Z` by zero on the parameters of `W`, then at
`r = 0` the derivative at `0` for the whole family `Y`, restricted to the parameters of `Z`, is the
derivative at `0` for `Z`. -/
theorem mfderiv_flowOf_add_sum_smul_comp_eq {κ : Type*} [Fintype κ]
    {Z : κ → (x : M) → TangentSpace I x}
    (hX₀ : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M)))
    (R : (κ → ℝ) →L[ℝ] (ι → ℝ)) (hR : ∀ r : κ → ℝ, ∑ k, r k • Z k = ∑ i, R r i • Y i)
    (T : ℝ) (x : M) (r : κ → ℝ) :
    (mfderiv 𝓘(ℝ, ι → ℝ) I
        (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) (R r)).comp R =
      mfderiv 𝓘(ℝ, κ → ℝ) I (fun r : κ → ℝ ↦ flowOf (X₀ + ∑ k, r k • Z k) T x) r := by
  have hfun : (fun r : κ → ℝ ↦ flowOf (X₀ + ∑ k, r k • Z k) T x) =
      (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) ∘ R :=
    funext fun r ↦ by simp only [Function.comp_apply, hR]
  rw [hfun, mfderiv_comp r (mdifferentiable_flowOf_add_sum_smul le_rfl hX₀ hY T x _)
    R.mdifferentiableAt, R.mfderiv_eq]
  -- The two sides differ only in how the tangent spaces at `r` and `R r` are written, as the
  -- model spaces `κ → ℝ` and `ι → ℝ` or not.
  rfl

end AddSumSmul

end TauCeti

end
