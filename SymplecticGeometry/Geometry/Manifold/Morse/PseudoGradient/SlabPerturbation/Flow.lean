/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Flow.Parametric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The flow of a finite-dimensional family of perturbations of a vector field

Let `X₀` be a smooth vector field and `Y : ι → _` a finite family of smooth vector fields on a
compact Hausdorff manifold `M` modelled on a finite-dimensional space. The fields
`X₀ + ∑ i, s i • Y i`, for `s : ι → ℝ`, form a jointly smooth family
(`ContMDiff.add_sum_smul_param`), so their flow `(s, t, x) ↦ flowOf (X₀ + ∑ i, s i • Y i) t x`
is smooth in all three variables, by `TauCeti.contMDiff_flowOf_param_of_compactSpace`; both are
in `SymplecticGeometry.Geometry.Manifold.Flow.Parametric`.

These perturbations are those of
`TauCeti.IsAdaptedPseudoGradient.exists_pos_forall_norm_lt_add_sum_smul`, which keep an
adapted pseudo-gradient adapted for small `s`. The flow of such a pseudo-gradient is its maximal
flow `flowOf` (`TauCeti.IsAdaptedPseudoGradient.flowOf_eq_flow`, in
`SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow`), so the smoothness in the
parameter applies to it.

The derivative `D u` of `s ↦ φₛ(u, x)` at `s = 0`, where `φₛ = flowOf (X₀ + ∑ i, s i • Y i)`,
solves the inhomogeneous variational equation along the orbit of `X₀` through `x`: read in an
extended chart `e`, the curve `J(u) = de(D u w)` satisfies
`J'(u) = D(X₀ᵉ)(e(φ₀(u, x))) J(u) + ∑ i, w i • (Y i)ᵉ(e(φ₀(u, x)))`, where `Vᵉ` is the chart
expression of a field `V`, its pullback along `e.symm`. The proof reads the flow in the chart as
a smooth map `Ψ(s, u) = e(φₛ(u, x))`. Its time derivative is the chart expression of the field
`X₀ + ∑ i, s i • Y i` along `Ψ`, and `J(u)` is its partial derivative in `s` in the direction
`w`; the equation then follows from the symmetry of the second derivative of `Ψ`
(`ContDiffAt.isSymmSndFDerivAt`). Its homogeneous form, for the spatial derivative of the flow of
one field, is Tau Ceti's `TauCeti.hasDerivAt_mfderiv_extChartAt_flowOf_apply`, which Tau Ceti
proves differently, by comparing with the flow of a cut-off field.

## Main declarations

* `TauCeti.contMDiff_flowOf_add_sum_smul`: on a compact manifold, the flow of the family is smooth
  in the parameter, the time and the point.
* `TauCeti.mdifferentiable_flowOf_add_sum_smul`: for fixed time and point, the flow is
  differentiable in the parameter.
* `TauCeti.hasDerivAt_mfderiv_extChartAt_flowOf_add_sum_smul`: the parameter derivative of the
  flow at `s = 0` solves the inhomogeneous variational equation along the orbit of `X₀`, in a
  chart.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter V, Theorem 3.1
  (the derivative of the solution of an equation with respect to a parameter)
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- **The flow of a finite family of perturbations is smooth in the parameter.** On a compact
Hausdorff manifold modelled on a finite-dimensional space, let `X₀` and every `Y i` be smooth
vector fields. Each field `X₀ + ∑ i, s i • Y i` is complete by
`isCompleteVectorField_of_compactSpace`, so its flow is defined everywhere; the flow
`(s, t, x) ↦ flowOf (X₀ + ∑ i, s i • Y i) t x` is smooth on `(ι → ℝ) × ℝ × M`. -/
theorem contMDiff_flowOf_add_sum_smul {ι : Type*} [Fintype ι]
    {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun y : (ι → ℝ) × ℝ × M ↦ flowOf (X₀ + ∑ i, y.1 i • Y i) y.2.1 y.2.2) := by
  let v : (ι → ℝ) → (x : M) → TangentSpace 𝓘(ℝ, E) x := fun s ↦ X₀ + ∑ i, s i • Y i
  exact contMDiff_flowOf_param_of_compactSpace (v := v) le_top (hX₀.add_sum_smul_param hY)

variable {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **The flow of a finite family of perturbations is differentiable in the parameter.** In the
setting of `TauCeti.contMDiff_flowOf_add_sum_smul`, for each time `t` and point `x` the map
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) t x` is differentiable on `ι → ℝ`. -/
theorem mdifferentiable_flowOf_add_sum_smul
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) (t : ℝ) (x : M) :
    MDifferentiable 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) t x) :=
  ((contMDiff_flowOf_add_sum_smul hX₀ hY).comp
    (contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const))).mdifferentiable (by simp)

/-- **The variational equation of a finite family of perturbations, in a chart.** In the setting
of `TauCeti.contMDiff_flowOf_add_sum_smul`, write `φₛ = flowOf (X₀ + ∑ i, s i • Y i)` and let
`D u` be the derivative of `s ↦ φₛ(u, x)` at `s = 0` (it exists by
`TauCeti.mdifferentiable_flowOf_add_sum_smul`). Let `e = extChartAt 𝓘(ℝ, E) z` be an extended
chart whose source contains `φ₀(t, x) = flowOf X₀ t x`, and `w : ι → ℝ` a direction. Then the
chart reading `J(u) = de(D u w)` satisfies, at time `t`, the inhomogeneous linear equation
`J'(t) = D(X₀ᵉ)(e(φ₀(t, x))) J(t) + ∑ i, w i • (Y i)ᵉ(e(φ₀(t, x)))`, where `Vᵉ` is the chart
expression of a field `V`, its pullback along `e.symm`. Since `φₛ(0, x) = x`, also `J(0) = 0`. -/
theorem hasDerivAt_mfderiv_extChartAt_flowOf_add_sum_smul
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) {t : ℝ} {x z : M}
    (hz : flowOf X₀ t x ∈ (extChartAt 𝓘(ℝ, E) z).source) (w : ι → ℝ) :
    HasDerivAt (fun u ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z) (flowOf X₀ u x)
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) u x) 0 w) :
          E))
      ((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm X₀
            (range 𝓘(ℝ, E))) (extChartAt 𝓘(ℝ, E) z (flowOf X₀ t x))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z) (flowOf X₀ t x)
            (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) t x) 0
              w)) : E) +
        ∑ i, w i • (show E from VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) z).symm (Y i) (range 𝓘(ℝ, E))
            (extChartAt 𝓘(ℝ, E) z (flowOf X₀ t x)))) t := by
  -- The chart expression of a perturbed field is the perturbation of the chart expressions.
  have hpull : ∀ (s : ι → ℝ) (q : E),
      VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm
        (X₀ + ∑ i, s i • Y i) (range 𝓘(ℝ, E)) q =
      VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm X₀
          (range 𝓘(ℝ, E)) q +
        ∑ i, s i • VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm
          (Y i) (range 𝓘(ℝ, E)) q := fun s q ↦ by
    simp [VectorField.mpullbackWithin_apply, Finset.sum_apply, map_sum]
  set e := extChartAt 𝓘(ℝ, E) z
  set A : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X₀ (range 𝓘(ℝ, E))
  set B : ι → E → E := fun i ↦
    VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Y i) (range 𝓘(ℝ, E))
  have hv := hX₀.add_sum_smul_param hY
  -- The flow from `x` as a function of the parameter and the time, and its chart reading.
  let F : (ι → ℝ) × ℝ × M → M := fun y ↦ flowOf (X₀ + ∑ i, y.1 i • Y i) y.2.1 y.2.2
  let g : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ × M := fun p ↦ (p.1, p.2, x)
  let φ : (ι → ℝ) × ℝ → M := F ∘ g
  let Ψ : (ι → ℝ) × ℝ → E := fun p ↦ e (φ p)
  have h0 : ∀ u, φ (0, u) = flowOf X₀ u x := fun u ↦ by simp [φ, F, g]
  have hfl : ContMDiff (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞ F :=
    contMDiff_flowOf_add_sum_smul hX₀ hY
  have hg : ContMDiff 𝓘(ℝ, (ι → ℝ) × ℝ) (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ, E))) ∞ g :=
    contDiff_fst.contMDiff.prodMk (contDiff_snd.contMDiff.prodMk contMDiff_const)
  have hφ : ContMDiff 𝓘(ℝ, (ι → ℝ) × ℝ) 𝓘(ℝ, E) ∞ φ := hfl.comp hg
  have hU : IsOpen (φ ⁻¹' e.source) := (isOpen_extChartAt_source z).preimage hφ.continuous
  have hp₀ : ((0 : ι → ℝ), t) ∈ φ ⁻¹' e.source := by simpa [h0] using hz
  have hΨ : ∀ p ∈ φ ⁻¹' e.source, ContDiffAt ℝ ∞ Ψ p := fun p hp ↦
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])).comp p (hφ p))
  -- At fixed parameter, the time derivative of the chart reading is the chart field.
  have hF : ∀ p ∈ φ ⁻¹' e.source, fderiv ℝ Ψ p (0, 1) = A (Ψ p) + ∑ i, p.1 i • B i (Ψ p) := by
    intro p hp
    have hvp : CMDiff 1 (fun y ↦ (⟨y, (X₀ + ∑ i, p.1 i • Y i) y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
      (hv.apply_param (v := fun s ↦ X₀ + ∑ i, s i • Y i) p.1).of_le (by simp)
    have h1 : HasDerivAt (fun u ↦ Ψ (p.1, u)) (fderiv ℝ Ψ p (0, 1)) p.2 := by
      exact ((hΨ p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have h2 := (isMIntegralCurveAt_flowOf hvp
      ((isCompleteVectorField_of_compactSpace hvp).mem_flowDomain p.2 x)).hasMFDerivAt
      |>.hasDerivAt_extChartAt_comp_mpullbackWithin hp
    rw [h1.unique h2]
    exact hpull p.1 _
  -- The parameter derivative of the flow, read in the chart, is the partial derivative of `Ψ`.
  have hJ : ∀ u, ((0 : ι → ℝ), u) ∈ φ ⁻¹' e.source →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (flowOf X₀ u x)
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) u x) 0 w) :
          E) = fderiv ℝ Ψ (0, u) (w, 0) := by
    intro u hu
    have hfun : (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) u x) = φ ∘ fun s ↦ (s, u) := rfl
    have hs : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι → ℝ) × ℝ) ∞ (fun s : ι → ℝ ↦ (s, u)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have hf :=
      ((hφ.comp hs).contMDiffAt.mdifferentiableAt (x := (0 : ι → ℝ)) (by simp)).hasMFDerivAt
    have he := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := z)
      (by rwa [← extChartAt_source 𝓘(ℝ, E)] : φ (0, u) ∈ (chartAt E z).source)).hasMFDerivAt
    have h2 := ((hΨ _ hu).differentiableAt (by simp)).hasFDerivAt.comp (0 : ι → ℝ)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ι → ℝ) u)
    rw [← h0 u, hfun]
    refine (mfderiv_comp_apply (x := (0 : ι → ℝ)) he.mdifferentiableAt hf.mdifferentiableAt
      w).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun h2.fderiv w
  -- The second derivative of `Ψ` at `(0, t)` is symmetric.
  set p₀ : (ι → ℝ) × ℝ := (0, t)
  have hΨ₀ := hΨ p₀ hp₀
  have hG : DifferentiableAt ℝ (fderiv ℝ Ψ) p₀ :=
    (hΨ₀.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsymm := hΨ₀.isSymmSndFDerivAt (by simp)
  -- The chart fields are differentiable at the chart image of `φ p₀`.
  have hq₀ : φ p₀ ∈ e.source := hp₀
  have hdiff : ∀ {V : (x : M) → TangentSpace 𝓘(ℝ, E) x},
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) →
      DifferentiableAt ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V
        (range 𝓘(ℝ, E))) (Ψ p₀) := fun hV ↦
    (MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem
      (hV.mdifferentiableAt (x := φ p₀) (by simp)) hq₀).differentiableAt (by simp)
  -- The derivative of the time derivative `p ↦ A (Ψ p) + ∑ i, p.1 i • B i (Ψ p)` at `p₀`.
  have hFd : HasFDerivAt (fun p : (ι → ℝ) × ℝ ↦ A (Ψ p) + ∑ i, p.1 i • B i (Ψ p))
      ((fderiv ℝ A (Ψ p₀)).comp (fderiv ℝ Ψ p₀) + ∑ i, (p₀.1 i • (fderiv ℝ (B i) (Ψ p₀)).comp
        (fderiv ℝ Ψ p₀) + ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)).smulRight (B i (Ψ p₀)))) p₀ := by
    refine ((hdiff hX₀).hasFDerivAt.comp p₀ (hΨ₀.differentiableAt (by simp)).hasFDerivAt).add
      (HasFDerivAt.fun_sum fun i _ ↦ ?_)
    exact ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)).hasFDerivAt.smul
      ((hdiff (hY i)).hasFDerivAt.comp p₀ (hΨ₀.differentiableAt (by simp)).hasFDerivAt)
  -- Near `p₀`, the time derivative of `Ψ` is given by `hF`; compare the two derivatives at `p₀`.
  have hEq : (fun p ↦ fderiv ℝ Ψ p (0, 1)) =ᶠ[𝓝 p₀]
      fun p ↦ A (Ψ p) + ∑ i, p.1 i • B i (Ψ p) :=
    Filter.eventually_of_mem (hU.mem_nhds hp₀) hF
  have hGd : HasFDerivAt (fun p ↦ fderiv ℝ Ψ p (0, 1))
      ((fderiv ℝ (fderiv ℝ Ψ) p₀).flip (0, 1)) p₀ := by
    simpa using hG.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ι → ℝ), (1 : ℝ)) p₀)
  have hL := DFunLike.congr_fun (hGd.unique (hFd.congr_of_eventuallyEq hEq)) (w, 0)
  -- The derivative in time of the partial derivative `u ↦ ∂ₛΨ(0, u) w`.
  have hc : HasDerivAt (fun u ↦ fderiv ℝ Ψ (0, u) (w, 0))
      (fderiv ℝ (fderiv ℝ Ψ) p₀ (0, 1) (w, 0)) t := by
    have h := hG.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ι → ℝ)).prodMk (hasDerivAt_id t))
    simpa using h.clm_apply (hasDerivAt_const t ((w, 0) : (ι → ℝ) × ℝ))
  refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hp₀)] with u hu using hJ u hu
  · rw [hsymm, hJ t hp₀, ← h0 t]
    simp only [ContinuousLinearMap.flip_apply] at hL
    rw [hL]
    simp [p₀, Ψ, B]
    -- What is left differs only by the `show E from` ascription of the statement and the
    -- evaluation of `smulRight` at `(w, 0)`, which `simp` does not see through the tangent spaces.
    rfl

end TauCeti

end
