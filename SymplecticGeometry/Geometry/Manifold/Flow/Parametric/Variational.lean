/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Flow.Parametric
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv.Velocity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The variational equation in the parameter of a family of vector fields

Let `V b` be a family of vector fields on a boundaryless manifold `M`, indexed by a Banach space
`Λ` and jointly `C¹` in `(b, y)`, and let `(t, x)` lie in the flow domain of `V a`. Read the flow
from `x` in an extended chart `e` whose source contains `flowOf (V a) t x`, and write
`Vᵇ = mpullback e.symm (V b)` for the coordinate field of `V b`. The derivative
`J(u) = ∂_b e(flowOf (V b) u x)` at `b = a`, a linear map `Λ →L[ℝ] E`, solves the inhomogeneous
linear equation

`J'(t) = ∂_b Vᵇ(q) + D(Vᵃ)(q) ∘ J(t)`, where `q = e(flowOf (V a) t x)`,

whose forcing term is the parameter derivative of the coordinate field
(`TauCeti.hasDerivAt_fderiv_extChartAt_flowOf_param`). The proof reads the flow in the chart as
`G(u, b) = e(flowOf (V b) u x)`, which is `C¹` near `(t, a)` by Tau Ceti's
`TauCeti.contMDiffAt_flowOf_param`, and whose velocity in `u` is `Vᵇ(G(u, b))`; that velocity is
`C¹`, since the coordinate fields of the family are jointly `C¹`
(`ContMDiffAt.contDiffAt_uncurry_mpullback_extChartAt_symm`). Tau Ceti's
`TauCeti.hasDerivAt_fderiv_slice_of_contDiffAt_velocity` then exchanges the derivatives in `u` and
in `b`. Tau Ceti's `TauCeti.hasFDerivAt_extChartAt_flowOf_param` is the first-order statement in
the same setting, and Tau Ceti's `TauCeti.hasDerivAt_mfderiv_extChartAt_flowOf_apply` is the
homogeneous equation for the derivative of the flow of one field in the point.

For the family `X₀ + ∑ i, s i • Y i` of `ContMDiff.add_sum_smul_param` on a compact manifold, at
`s = 0`, the forcing term in the direction `w` is `∑ i, w i • (Y i)ᵉ(q)`
(`TauCeti.hasDerivAt_mfderiv_extChartAt_flowOf_add_sum_smul`).

## Main declarations

* `TauCeti.hasDerivAt_fderiv_extChartAt_flowOf_param`: the parameter derivative of the flow of a
  jointly `C¹` family, read in a chart, solves the inhomogeneous variational equation.
* `TauCeti.hasDerivAt_mfderiv_extChartAt_flowOf_add_sum_smul`: its case for the family
  `X₀ + ∑ i, s i • Y i` at `s = 0`, with the derivatives on the manifold.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter V, Theorem 3.1
  (the derivative of the solution of an equation with respect to a parameter)
-/

public section

open Set Filter VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

/-- **The variational equation in the parameter, in a chart.** Let `V` be a family of vector
fields indexed by a Banach space `Λ`, jointly `C¹` in the parameter and the point, on a Hausdorff
`C²` manifold with a boundaryless model in a Banach space. Let `(t, x)` lie in the flow domain of
`V a`, and let `e` be an extended chart whose source contains `flowOf (V a) t x`. Then the
parameter derivative `J(u) = ∂_b e(flowOf (V b) u x)` at `b = a` has, at time `t`, the derivative
`∂_b Vᵇ(q) + D(Vᵃ)(q) ∘ J(t)`, where `Vᵇ` is the coordinate field of `V b` in `e`, its pullback
along `e.symm`, and `q = e(flowOf (V a) t x)`. -/
theorem hasDerivAt_fderiv_extChartAt_flowOf_param [IsManifold I 2 M] {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    {V : Λ → (y : M) → TangentSpace I y} {a : Λ} {t : ℝ} {x z : M}
    (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
      (fun p : Λ × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)))
    (hP : (t, x) ∈ flowDomain (V a)) (hz : flowOf (V a) t x ∈ (extChartAt I z).source) :
    HasDerivAt (fun u ↦ fderiv ℝ (fun b ↦ extChartAt I z (flowOf (V b) u x)) a)
      (fderiv ℝ (fun b ↦ show E from mpullback 𝓘(ℝ, E) I (extChartAt I z).symm (V b)
          (extChartAt I z (flowOf (V a) t x))) a +
        (fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I z).symm (V a))
          (extChartAt I z (flowOf (V a) t x))).comp
            (fderiv ℝ (fun b ↦ extChartAt I z (flowOf (V b) t x)) a)) t := by
  have : IsManifold I ((1 : ℕ∞) : WithTop ℕ∞) M := IsManifold.of_le (n := 2) (by norm_num)
  set e := extChartAt I z
  -- The coordinate fields of the family, the flow read in the chart, and its velocity.
  set F : Λ × E → E := fun p ↦ mpullback 𝓘(ℝ, E) I e.symm (V p.1) p.2
  set G : ℝ × Λ → E := fun p ↦ e (flowOf (V p.2) p.1 x)
  set g : ℝ × Λ → E := fun p ↦ F (p.2, G p)
  set q₀ := e (flowOf (V a) t x)
  have hin : ContMDiff 𝓘(ℝ, ℝ × Λ) (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) ∞
      (fun p : ℝ × Λ ↦ (p.2, p.1, x)) :=
    contDiff_snd.contMDiff.prodMk (contDiff_fst.contMDiff.prodMk contMDiff_const)
  have hfl := contMDiffAt_flowOf_param (n := 1) le_rfl hV hP
  -- Near `(t, a)`, the flow from `x` is defined and stays in the chart source.
  have hnear : ∀ᶠ p : ℝ × Λ in 𝓝 (t, a),
      (p.1, x) ∈ flowDomain (V p.2) ∧ flowOf (V p.2) p.1 x ∈ e.source := by
    have hc : Tendsto (fun p : ℝ × Λ ↦ (p.2, p.1, x)) (𝓝 (t, a)) (𝓝 (a, t, x)) :=
      hin.continuous.tendsto' _ _ rfl
    exact (hc.eventually (eventually_mem_flowDomain_param hV hP)).and
      (hc.eventually (hfl.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source z).mem_nhds hz)))
  have hG : ContDiffAt ℝ 1 G (t, a) := by
    have h := (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp (t, a)
      (hfl.comp (t, a) (hin.contMDiffAt.of_le (by simp)))
    exact contMDiffAt_iff_contDiffAt.1 h
  have hF : ContDiffAt ℝ 1 F (a, q₀) := by
    refine ContMDiffAt.contDiffAt_uncurry_mpullback_extChartAt_symm ?_ (n := 2) (by norm_num)
      (e.map_source hz)
    rw [e.left_inv hz]
    exact hV.contMDiffAt
  have hg : ContDiffAt ℝ 1 g (t, a) :=
    ContDiffAt.comp (g := F) (t, a) hF (contDiffAt_snd.prodMk hG)
  have hvel : ∀ᶠ p in 𝓝 (t, a), HasDerivAt (fun u ↦ G (u, p.2)) (g p) p.1 := by
    filter_upwards [hnear] with p hp
    have h := (isMIntegralCurveAt_flowOf (hV.apply_param p.2) hp.1).hasMFDerivAt
      |>.hasDerivAt_extChartAt_comp_mpullbackWithin hp.2
    rwa [I.range_eq_univ, mpullbackWithin_univ] at h
  have hGt : DifferentiableAt ℝ (fun b ↦ G (t, b)) a :=
    (hG.differentiableAt one_ne_zero).comp a
      (differentiableAt_const t |>.prodMk differentiableAt_id)
  refine (hasDerivAt_fderiv_slice_of_contDiffAt_velocity hGt hg hvel).congr_deriv ?_
  -- The chain rule for `b ↦ F (b, G (t, b))`, split along the two factors of `Λ × E`.
  have hFd : DifferentiableAt ℝ F (a, q₀) := hF.differentiableAt one_ne_zero
  have hchain : HasFDerivAt (fun b ↦ g (t, b))
      ((fderiv ℝ F (a, q₀)).comp ((ContinuousLinearMap.id ℝ Λ).prod
        (fderiv ℝ (fun b ↦ G (t, b)) a))) a :=
    HasFDerivAt.comp (g := F) a hFd.hasFDerivAt ((hasFDerivAt_id a).prodMk hGt.hasFDerivAt)
  rw [hchain.fderiv]
  have hl : fderiv ℝ (fun b ↦ F (b, q₀)) a = (fderiv ℝ F (a, q₀)).comp
      (ContinuousLinearMap.inl ℝ Λ E) := fderiv_slice_left hFd
  have hr : fderiv ℝ (fun w ↦ F (a, w)) q₀ = (fderiv ℝ F (a, q₀)).comp
      (ContinuousLinearMap.inr ℝ Λ E) := fderiv_slice_right hFd
  -- The two terms of the statement are the slices of `F` at `(a, q₀)`, written out.
  change _ = fderiv ℝ (fun b ↦ F (b, q₀)) a + (fderiv ℝ (fun w ↦ F (a, w)) q₀).comp
    (fderiv ℝ (fun b ↦ G (t, b)) a)
  rw [hl, hr]
  ext w
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add]
  simp

variable [IsManifold I ∞ M] [CompactSpace M] {ι : Type*} [Fintype ι]
  {X₀ : (x : M) → TangentSpace I x} {Y : ι → (x : M) → TangentSpace I x}

/-- **The variational equation of a finite family of perturbations, in a chart.** In the setting
of `TauCeti.contMDiff_flowOf_add_sum_smul`, write `φₛ = flowOf (X₀ + ∑ i, s i • Y i)` and let
`D u` be the derivative of `s ↦ φₛ(u, x)` at `s = 0` (it exists by
`TauCeti.mdifferentiable_flowOf_add_sum_smul`). Let `e = extChartAt I z` be an extended chart
whose source contains `φ₀(t, x) = flowOf X₀ t x`, and `w : ι → ℝ` a direction. Then the chart
reading `J(u) = de(D u w)` satisfies, at time `t`, the inhomogeneous linear equation
`J'(t) = D(X₀ᵉ)(e(φ₀(t, x))) J(t) + ∑ i, w i • (Y i)ᵉ(e(φ₀(t, x)))`, where `Vᵉ` is the
coordinate field of a field `V`, its pullback along `e.symm`. Since `φₛ(0, x) = x`, also
`J(0) = 0`. -/
theorem hasDerivAt_mfderiv_extChartAt_flowOf_add_sum_smul
    (hX₀ : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M))) {t : ℝ}
    {x z : M} (hz : flowOf X₀ t x ∈ (extChartAt I z).source) (w : ι → ℝ) :
    HasDerivAt (fun u ↦ (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (flowOf X₀ u x)
        (mfderiv 𝓘(ℝ, ι → ℝ) I (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) u x) 0 w) : E))
      ((fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I z).symm X₀) (extChartAt I z (flowOf X₀ t x))
          (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (flowOf X₀ t x)
            (mfderiv 𝓘(ℝ, ι → ℝ) I (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) t x) 0
              w)) : E) +
        ∑ i, w i • (show E from mpullback 𝓘(ℝ, E) I (extChartAt I z).symm (Y i)
          (extChartAt I z (flowOf X₀ t x)))) t := by
  set e := extChartAt I z
  set V : (ι → ℝ) → (y : M) → TangentSpace I y := fun s ↦ X₀ + ∑ i, s i • Y i
  have hV0 : V 0 = X₀ := by simp [V]
  have hv := hX₀.add_sum_smul_param hY
  have hv1 : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I.tangent 1
      (fun p : (ι → ℝ) × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)) := hv.of_le (by simp)
  have hP : (t, x) ∈ flowDomain (V 0) :=
    (isCompleteVectorField_of_compactSpace (hv1.apply_param 0)).mem_flowDomain t x
  have h := hasDerivAt_fderiv_extChartAt_flowOf_param hv1 hP (by rwa [hV0])
  have hw := h.clm_apply (hasDerivAt_const t w)
  -- The coordinate field of `V s` is that of `X₀` plus the combination of those of the `Y i`.
  have hpull : ∀ (s : ι → ℝ) (q : E), mpullback 𝓘(ℝ, E) I e.symm (V s) q =
      mpullback 𝓘(ℝ, E) I e.symm X₀ q + ∑ i, s i • mpullback 𝓘(ℝ, E) I e.symm (Y i) q :=
    fun s q ↦ by simp [V, mpullback_apply, Finset.sum_apply, map_sum]
  -- Read in the chart, the parameter derivative on the manifold is the derivative in `E`.
  have hJ : ∀ u, flowOf X₀ u x ∈ e.source →
      (mfderiv I 𝓘(ℝ, E) e (flowOf X₀ u x)
        (mfderiv 𝓘(ℝ, ι → ℝ) I (fun s : ι → ℝ ↦ flowOf (V s) u x) 0 w) : E) =
        fderiv ℝ (fun s ↦ e (flowOf (V s) u x)) 0 w := by
    intro u hu
    have hf : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I (fun s ↦ flowOf (V s) u x) 0 :=
      (mdifferentiable_flowOf_add_sum_smul hX₀ hY u x) 0
    have he : MDifferentiableAt I 𝓘(ℝ, E) e (flowOf (V 0) u x) :=
      mdifferentiableAt_extChartAt (by rwa [hV0, ← extChartAt_source I])
    have hc := mfderiv_comp_apply (x := (0 : ι → ℝ)) he hf w
    rw [mfderiv_eq_fderiv] at hc
    rw [← hV0]
    exact hc.symm
  refine (hw.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hc := (isMIntegralCurveAt_flowOf (hv1.apply_param 0) hP).continuousAt
    rw [hV0] at hc
    filter_upwards [hc.preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds hz)] with u hu using hJ u hu
  · rw [hJ t hz, map_zero, add_zero, add_apply, ContinuousLinearMap.comp_apply, hV0, add_comm]
    congr 1
    -- The parameter derivative of the coordinate field of `V s`, at `s = 0`.
    set q := e (flowOf X₀ t x)
    set P : ι → (ι → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
    have hd : HasFDerivAt (fun s : ι → ℝ ↦ show E from mpullback 𝓘(ℝ, E) I e.symm (V s) q)
        (∑ i, (P i).smulRight (show E from mpullback 𝓘(ℝ, E) I e.symm (Y i) q)) 0 := by
      simp only [hpull]
      refine ((hasFDerivAt_const _ _).add (HasFDerivAt.fun_sum fun i _ ↦
        ((P i).hasFDerivAt (x := 0)).smul_const
          (show E from mpullback 𝓘(ℝ, E) I e.symm (Y i) q))).congr_fderiv (zero_add _)
    rw [hd.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ ContinuousLinearMap.smulRight_apply ..

end TauCeti

end
