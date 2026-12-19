/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Geometry.Manifold.Flow.Linearization
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The negative gradient field read in a chart at a critical point

Let `M` be a boundaryless manifold modelled on a real normed space `E`, `X` a vector field on `M`
vanishing at `c` and differentiable there, and `A` its chart derivative at `c`
(`TauCeti.vectorFieldChartDerivative`). Let `q` be a chart of the maximal `C¹` atlas with `c` in
its source whose derivative at `c`, read in the extended chart `e` at `c`, is the identity, as for
the box chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`). This file reads `X` through
`q`: it gives a map `V : E → E` with `V (q c) = 0` and derivative `A` at `q c`, such that every
curve moving with the velocity of `X`, read through `q`, moves with velocity `V` while it stays
near `c`. So, read in `q`, the integral curves of `X` near `c` solve
`γ' = A (γ - q c) + o(γ - q c)`.

The map is `V z = T w (W w)` with `w = e (q.symm z)`, where `W` is the coordinate field of `X` in
`e` and `T w` the derivative at `w` of the change of charts `q ∘ e.symm`. Its derivative at `q c`
is that of `w ↦ T w (W w)` at `e c`, since `e ∘ q.symm` is tangent to the identity at `q c`
(`OpenPartialHomeomorph.hasFDerivAt_extChartAt_comp_symm`). As `W` vanishes at `e c`, only the
continuity of `T` at `e c` is needed to differentiate `w ↦ T w (W w)` there
(`HasFDerivWithinAt.clm_apply_of_eq_zero` of Tau Ceti), and `T (e c)` is the identity. This is the
argument of Tau Ceti's `TauCeti.hasFDerivAt_mpullback_extChartAt_symm_of_eq_zero`, which does the
same for a change between two extended charts. Along a curve, the chain rule for `q ∘ e.symm`
applied to the curve read in `e` gives the velocity.

## Main results

* `SymplecticGeometry.exists_hasFDerivAt_and_hasDerivAt_comp_of_eq_zero`: a vector field read
  through a chart tangent to the extended chart at a zero `c`, with derivative its chart
  derivative at `q c`.
* `SymplecticGeometry.exists_hasFDerivAt_and_hasDerivAt_comp_negGradientFlow`: the same for the
  negative gradient field of `f` at a critical point, along the orbits of the negative gradient
  flow.
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

section VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- **A vector field read in a chart at a zero.** Let `X` be a vector field vanishing at `c` and
differentiable there, with chart derivative `A` at `c`, and let `q` be a chart of the maximal `C¹`
atlas with `c` in its source whose derivative at `c`, read in the extended chart at `c`, is the
identity. Then there is a map `V : E → E` with `V (q c) = 0` and derivative `A` at `q c`, and a
neighbourhood `U` of `c`, such that every curve `γ` with velocity `X (γ t)` at a time `t` with
`γ t ∈ U` has, read through `q`, velocity `V (q (γ t))` at `t`. -/
theorem exists_hasFDerivAt_and_hasDerivAt_comp_of_eq_zero {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {c : M}
    (hX : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (fun y ↦ (X y : TangentBundle 𝓘(ℝ, E) M)) c)
    (hXc : X c = 0) {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) X c)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c)) :
    ∃ V : E → E, V (q c) = 0 ∧ HasFDerivAt V A (q c) ∧
      ∃ U ∈ 𝓝 c, ∀ (γ : ℝ → M) (t : ℝ), γ t ∈ U →
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))) →
        HasDerivAt (q ∘ γ) (V (q (γ t))) t := by
  set e := extChartAt 𝓘(ℝ, E) c
  set W : E → E := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X
  set T : E → E →L[ℝ] E := fderiv ℝ (q ∘ e.symm)
  have hcs : q.symm (q c) = c := q.left_inv hcq
  -- The change of charts `q ∘ e.symm` is `C¹` at the image of each point where both are defined.
  have hT {y : M} (hye : y ∈ e.source) (hyq : y ∈ q.source) :
      ContDiffAt ℝ 1 (q ∘ e.symm) (e y) := by
    have h₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm (e y) :=
      (contMDiffOn_extChartAt_symm c).contMDiffAt
        (extChartAt_target_mem_nhds' (e.map_source hye))
    have h₂ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 q (e.symm (e y)) := by
      rw [e.left_inv hye]
      exact (contMDiffOn_of_mem_maximalAtlas hq).contMDiffAt (q.open_source.mem_nhds hyq)
    exact contMDiffAt_iff_contDiffAt.1 (h₂.comp _ h₁)
  -- The coordinate field `W` of `X` in `e` vanishes at `e c`, with derivative `A` there.
  have hW : HasFDerivAt W A (e c) := by
    have h := hX.differentiableAt_mpullbackWithin_extChartAt_symm
    rw [modelWithCornersSelf_coe, range_id, mpullbackWithin_univ] at h
    convert h.hasFDerivAt
    exact ContinuousLinearMap.coe_injective (by rw [hA, vectorFieldChartDerivative_def])
  have hW₀ : W (e c) = 0 := by
    simp only [W, e]
    rw [mpullback_extChartAt_symm_apply_eq_mfderiv X (mem_extChartAt_source c)
      (by simp), hXc]
    exact map_zero _
  have hTc₀ : T (e c) = ContinuousLinearMap.id ℝ E := hqd.fderiv
  refine ⟨fun z ↦ T (e (q.symm z)) (W (e (q.symm z))), by simp only [hcs, hW₀, map_zero], ?_,
    e.source ∩ q.source, inter_mem (extChartAt_source_mem_nhds c) (q.open_source.mem_nhds hcq),
    ?_⟩
  · -- As `W (e c) = 0`, only the continuity of `T` at `e c` enters the derivative.
    have hTc : ContinuousAt T (e c) :=
      ((hT (mem_extChartAt_source c) hcq).fderiv_right (m := 0) (by norm_num)).continuousAt
    have h₁ := (HasFDerivWithinAt.clm_apply_of_eq_zero hTc.continuousWithinAt
      hW.hasFDerivWithinAt hW₀).hasFDerivAt univ_mem
    rw [hTc₀, ContinuousLinearMap.id_comp] at h₁
    have h₂ := q.hasFDerivAt_extChartAt_comp_symm hcq hqd
    have h₁' : HasFDerivAt (fun w ↦ T w (W w)) A ((e ∘ q.symm) (q c)) := by
      rwa [Function.comp_apply, hcs]
    exact h₁'.comp (q c) h₂
  · rintro γ t ⟨hte, htq⟩ hγ
    have h₁ := hγ.hasDerivAt_extChartAt_comp_mpullbackWithin hte
    rw [modelWithCornersSelf_coe, range_id, mpullbackWithin_univ] at h₁
    have h₂ := ((hT hte htq).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h₁
    refine (h₂.congr_of_eventuallyEq ?_).congr_deriv (by beta_reduce; rw [q.left_inv htq])
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hte)]
      with s (hs : γ s ∈ e.source)
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℝ, E) c).left_inv hs]

end VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The negative gradient field read in a chart at a critical point.** Let `c` be a critical
point of a `C²` function `f`, `A` the chart derivative of `-∇f` at `c` for the metric `g`, and
`q` a chart of the maximal `C¹` atlas with `c` in its source whose derivative at `c`, read in the
extended chart at `c`, is the identity. Then there is a map `V : E → E` with `V (q c) = 0` and
derivative `A` at `q c`, and a neighbourhood `U` of `c`, such that whenever the negative gradient
flow carries `x` into `U` at time `s`, the orbit of `x` read through `q` has velocity
`V (q (negGradientFlow g hf s x))` at `s`. -/
theorem exists_hasFDerivAt_and_hasDerivAt_comp_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c)) :
    ∃ V : E → E, V (q c) = 0 ∧ HasFDerivAt V A (q c) ∧
      ∃ U ∈ 𝓝 c, ∀ x s, negGradientFlow g hf s x ∈ U →
        HasDerivAt (fun s ↦ q (negGradientFlow g hf s x)) (V (q (negGradientFlow g hf s x))) s := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hX := ((g.contMDiff_neg_mgradient hf) c).mdifferentiableAt one_ne_zero
  obtain ⟨V, hV₀, hV, U, hU, hγ⟩ := exists_hasFDerivAt_and_hasDerivAt_comp_of_eq_zero hX
    (neg_mgradient_eq_zero_of_mem_criticalPoints hc) hA hq hcq hqd
  exact ⟨V, hV₀, hV, U, hU, fun x s hs ↦
    hγ (fun s ↦ negGradientFlow g hf s x) s hs (isMIntegralCurve_negGradientFlow g hf x s)⟩

end SymplecticGeometry

end
