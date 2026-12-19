/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.ODE.ConeCondition
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Trapping
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization

/-!
# A passage through a box at a critical point stays in the box

Let `a` be a nondegenerate critical point of a `C²` function `f` on a compact boundaryless
manifold modelled on a finite-dimensional real space `E`, `g` a smooth Riemannian metric, `A` the
chart derivative at `a` of `-∇f`, `P` a projection commuting with `A`, and `q` a chart at `a`
with `q a = 0` whose derivative at `a`, read in the extended chart at `a`, is the identity, such
as the chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Measure the
two components of a point `z` by `‖L₁ (P z)‖` and `‖L₂ ((1 - P) z)‖`, with the norms of
`SymplecticGeometry.exists_pos_forall_eq_zero_of_negGradientFlow_comp_symm_eq`: `L₁`, `L₂` map
into inner product spaces, and `A` is negative definite on the range of `P` and positive definite
on its kernel for the inner products `⟪L₁ u, L₁ v⟫` and `⟪L₂ u, L₂ v⟫`. This file shows that for
small `r`, a piece of an orbit of the negative gradient flow that starts and ends in the box
`{z | ‖L₁ (P z)‖ ≤ r, ‖L₂ ((1 - P) z)‖ ≤ r}`, read in `q`, lies in that box at every time in
between. In particular this holds for a passage from near the stable factor to near the unstable
factor.

The argument has two steps.

* The piece of orbit stays near `a` (`Flow.exists_mem_nhds_forall_apply_mem_of_apply_mem`, since
  a nondegenerate critical point is an isolated rest point): at a time where `f` is at least `f a`
  by trapping from its start, and at a time where `f` is at most `f a` by trapping backwards from
  its end.
* Near `a`, read in `q`, the orbit is a solution of `γ' = V γ` for the coordinate field `V` of
  `-∇f`, which vanishes at `0` with derivative `A`, and it avoids `0` unless it is constant there.
  By `ContinuousLinearMap.exists_pos_forall_norm_le_max_norm`, which rests on the cone condition
  for `V` and for `-V`, both components along it are at most the larger of `‖L₁ (P ·)‖` at its
  start and `‖L₂ ((1 - P) ·)‖` at its end.

This is the counterpart, for a field that is not linear and norms that are not Euclidean, of Tau
Ceti's `TauCeti.IsAdaptedPseudoGradient.forall_norm_splitQuadraticFlow_le_of_flow_eq`, whose proof
uses the explicit linear flow of a Morse chart. Some hypothesis on the norms is needed, as the
example in the module docstring of
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Entrance` shows: for an arbitrary norm
the stable component need not decrease along orbits, even of a linear flow.

## Main results

* `SymplecticGeometry.exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq`: a passage
  through a small box stays in it, for such norms.
* `SymplecticGeometry.exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq_of_metric`: the
  case of the norm of the metric at `a` on both factors. It uses
  `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_pos_inner_apply_le_of_neg_mgradient`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (boxes at the critical points, there in Morse charts for
  a metric that is Euclidean there; here for any metric).
-/

public section

open Bundle Filter Function Metric NormedSpace Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold InnerProductSpace Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

/-- **A passage through a box at a critical point stays in the box.** For a smooth Riemannian
metric `g`, let `a` be a nondegenerate critical point of `f`, `A` the chart derivative at `a` of
`-∇f`, `P` a projection commuting with `A`, and `q` a chart of the maximal `C¹` atlas with `a` in
its source, `q a = 0`, and derivative the identity at `a` when read in the extended chart at `a`.
Let `L₁`, `L₂` be continuous linear maps into inner product spaces and `c > 0` with
`⟪L₁ (P v), L₁ (A (P v))⟫ ≤ -c * ‖P v‖ ^ 2` and
`c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫` for every `v`. Then there is
`r₀ > 0` such that for every `r ≤ r₀`, if `z` and `z'` both lie in the box
`‖L₁ (P ·)‖ ≤ r`, `‖L₂ ((1 - P) ·)‖ ≤ r` and the negative gradient flow carries `q.symm z` to
`q.symm z'` in time `t`, then at every time `s ∈ [0, t]` the orbit of `q.symm z` lies in the
source of `q` and its image under `q` lies in the box.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.forall_norm_splitQuadraticFlow_le_of_flow_eq` is the
statement for a Morse chart in which the field is linear and the norms are Euclidean. -/
theorem exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (haq : a ∈ q.source) (hqa : q a = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) a a))
    (L₁ : E →L[ℝ] F₁) (L₂ : E →L[ℝ] F₂) {c : ℝ} (hc : 0 < c)
    (hL₁A : ∀ v, ⟪L₁ (P v), L₁ (A (P v))⟫_ℝ ≤ -c * ‖P v‖ ^ 2)
    (hL₂A : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫_ℝ) :
    ∃ r₀ > 0, ∀ r, r ≤ r₀ → ∀ z z' t,
      ‖L₁ (P z)‖ ≤ r → ‖L₂ ((1 - P) z)‖ ≤ r → ‖L₁ (P z')‖ ≤ r → ‖L₂ ((1 - P) z')‖ ≤ r →
      negGradientFlow g hf t (q.symm z) = q.symm z' →
      ∀ s ∈ Icc 0 t, negGradientFlow g hf s (q.symm z) ∈ q.source ∧
        ‖L₁ (P (q (negGradientFlow g hf s (q.symm z))))‖ ≤ r ∧
        ‖L₂ ((1 - P) (q (negGradientFlow g hf s (q.symm z))))‖ ≤ r := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcrit := ha.mem_criticalPoints
  set φ := negGradientFlow g hf
  have hφa (s : ℝ) : φ s a = a := negGradientFlow_eq_self g hf hcrit s
  have h0t : (0 : E) ∈ q.target := hqa ▸ q.map_source haq
  have hqs0 : q.symm 0 = a := by rw [← hqa, q.left_inv haq]
  -- By `hL₁A` and `hL₂A`, `L₁` and `L₂` vanish on no nonzero vector of the range of `P` and of
  -- `1 - P` respectively.
  have hL₁ (v : E) (h : L₁ (P v) = 0) : P v = 0 := by
    have h' := hL₁A v
    rw [h, inner_zero_left] at h'
    exact norm_eq_zero.1 <| (pow_eq_zero_iff two_ne_zero).1 <|
      le_antisymm (by nlinarith) (sq_nonneg _)
  have hL₂ (v : E) (h : L₂ ((1 - P) v) = 0) : (1 - P) v = 0 := by
    have h' := hL₂A v
    rw [h, inner_zero_left] at h'
    exact norm_eq_zero.1 <| (pow_eq_zero_iff two_ne_zero).1 <|
      le_antisymm (by nlinarith) (sq_nonneg _)
  -- The two norms against the norm of `E`.
  obtain ⟨C₁, hC₁, hC₁L⟩ := (L₁ : E →ₗ[ℝ] F₁).exists_forall_mem_norm_le_mul_norm_apply
    (V := LinearMap.range (P : E →ₗ[ℝ] E)) fun _ ⟨v, hv⟩ h0 ↦ by
      subst hv
      simpa using hL₁ v (by simpa using h0)
  obtain ⟨C₂, hC₂, hC₂L⟩ := (L₂ : E →ₗ[ℝ] F₂).exists_forall_mem_norm_le_mul_norm_apply
    (V := LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) fun _ ⟨v, hv⟩ h0 ↦ by
      subst hv
      simpa using hL₂ v (by simpa using h0)
  have hC₁P (z : E) : ‖P z‖ ≤ C₁ * ‖L₁ (P z)‖ := by
    simpa using hC₁L _ (LinearMap.mem_range_self _ z)
  have hC₂P (z : E) : ‖(1 - P) z‖ ≤ C₂ * ‖L₂ ((1 - P) z)‖ := by
    simpa using hC₂L _ (LinearMap.mem_range_self _ z)
  -- The coordinate field of `-∇f` in `q` vanishes at `0` with derivative `A`.
  obtain ⟨hV0, hVd⟩ := mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt g hf hcrit hA hq haq hqd
  rw [hqa] at hV0 hVd
  -- The coordinate field, as a map of `E` (its values lie in tangent spaces of `E`, which are
  -- `E` by definition).
  let V : E → E := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f)
  have hV0' : V 0 = 0 := hV0
  have hVd' : HasFDerivAt V A 0 := hVd
  -- Near `0`, solutions of `γ' = V γ` that avoid `0` stay in the box of their two ends.
  obtain ⟨R, hR, hbox⟩ := ContinuousLinearMap.exists_pos_forall_norm_le_max_norm hV0' hVd' hP
    hAP L₁ L₂ hc hL₁A hL₂A
  -- Pieces of orbits from near `a` to near `a` stay where the cone conditions hold.
  set U := q.source ∩ q ⁻¹' ball 0 R
  have hU : U ∈ 𝓝 a := inter_mem (q.open_source.mem_nhds haq)
    ((q.continuousAt haq).preimage_mem_nhds (by rw [hqa]; exact ball_mem_nhds 0 hR))
  have hisol : ∀ᶠ y in 𝓝 a, (∀ t, φ t y = y) → y = a :=
    eventually_forall_negGradientFlow_eq_self_imp_eq g hf
      (eventually_eq_of_mem_criticalPoints (hf.contMDiffAt.of_le one_le_two) fun _ ↦ ha)
  obtain ⟨W, hW, hWU⟩ := Flow.exists_mem_nhds_forall_apply_mem_of_apply_mem hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) hφa hisol hU
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (inter_mem (q.open_target.mem_nhds h0t)
    ((q.continuousAt_symm h0t).preimage_mem_nhds (by rw [hqs0]; exact hW)))
  set r₀ := ε / (C₁ + C₂ + 1)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀ε : r₀ * (C₁ + C₂ + 1) = ε := div_mul_cancel₀ _ (by positivity)
  -- The box of radius `r ≤ r₀` lies where the trapping lemmas apply.
  have hpt (r : ℝ) (hrr : r ≤ r₀) (z : E) (h1 : ‖L₁ (P z)‖ ≤ r) (h2 : ‖L₂ ((1 - P) z)‖ ≤ r) :
      z ∈ q.target ∧ q.symm z ∈ W := by
    refine hεW (mem_ball_zero_iff.2 ?_)
    have e1 : ‖P z‖ ≤ C₁ * r₀ := (hC₁P z).trans (mul_le_mul_of_nonneg_left (h1.trans hrr) hC₁.le)
    have e2 : ‖(1 - P) z‖ ≤ C₂ * r₀ :=
      (hC₂P z).trans (mul_le_mul_of_nonneg_left (h2.trans hrr) hC₂.le)
    have e3 : ‖z‖ ≤ ‖P z‖ + ‖(1 - P) z‖ :=
      calc ‖z‖ = ‖P z + (1 - P) z‖ := by simp
        _ ≤ ‖P z‖ + ‖(1 - P) z‖ := norm_add_le _ _
    nlinarith
  refine ⟨r₀, hr₀, fun r hrr z z' t h1 h2 h1' h2' hzz' ↦ ?_⟩
  obtain ⟨hzt, hzW⟩ := hpt r hrr z h1 h2
  obtain ⟨hz't, hz'W⟩ := hpt r hrr z' h1' h2'
  -- The orbit of `a` itself is constant.
  by_cases hz0 : z = 0
  · subst hz0
    intro s _
    rw [hqs0, hφa, hqa]
    exact ⟨haq, h1, h2⟩
  -- Otherwise the orbit never meets `a`.
  have hne (s : ℝ) : φ s (q.symm z) ≠ a := fun h ↦ hz0 <| by
    have hya : q.symm z = a := by
      rw [← Flow.map_zero_apply φ (q.symm z), ← neg_add_cancel s, Flow.map_add, h, hφa]
    rw [← q.right_inv hzt, hya, hqa]
  -- The piece of orbit stays in `U`.
  have hU' (s : ℝ) (hs : s ∈ Icc 0 t) : φ s (q.symm z) ∈ U :=
    hWU _ hzW t (hzz' ▸ hz'W) s hs
  -- The orbit read in `q`.
  set γ : ℝ → E := fun s ↦ q (φ s (q.symm z))
  have hγ (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt γ (V (γ s)) s :=
    hasDerivAt_comp_negGradientFlow g hf hq (hU' s hs).1
  have hγR (s : ℝ) (hs : s ∈ Icc 0 t) : ‖γ s‖ < R := mem_ball_zero_iff.1 (hU' s hs).2
  have hγ0 (s : ℝ) (hs : s ∈ Icc 0 t) : γ s ≠ 0 := fun h0 ↦
    hne s (q.injOn (hU' s hs).1 haq (h0.trans hqa.symm))
  have hγ0' : γ 0 = z := by simp only [γ, Flow.map_zero_apply, q.right_inv hzt]
  have hγt : γ t = z' := by simp only [γ, hzz', q.right_inv hz't]
  have hm : max ‖L₁ (P (γ 0))‖ ‖L₂ ((1 - P) (γ t))‖ ≤ r := by
    rw [hγ0', hγt]
    exact max_le h1 h2'
  intro s hs
  obtain ⟨hb₁, hb₂⟩ := hbox γ 0 t hγ hγR hγ0 s hs
  exact ⟨(hU' s hs).1, hb₁.trans hm, hb₂.trans hm⟩

/-- **A passage through a box at a critical point stays in the box, for the metric at the
critical point.** With the hypotheses of
`exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq` on `g`, `a`, `A` and `q`, let `P` be
a projection commuting with `A` such that `exp (t • A)` contracts the range of `P` exponentially
forward in time and the kernel of `P` exponentially backward in time, and measure both components
`P z` and `(1 - P) z` by the norm of the metric at `a`, on the tangent space at `a`. Then there is
`r₀ > 0` such that for every `r ≤ r₀`, if `z` and `z'` both satisfy `‖P ·‖ ≤ r` and
`‖(1 - P) ·‖ ≤ r` for that norm and the negative gradient flow carries `q.symm z` to `q.symm z'` in
time `t`, then at every time `s ∈ [0, t]` the orbit of `q.symm z` lies in the source of `q`
and its image under `q` satisfies the same two bounds. -/
theorem exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq_of_metric
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (haq : a ∈ q.source) (hqa : q a = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) a a)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ r₀ > 0, ∀ r, r ≤ r₀ → ∀ z z' t,
      ‖(show TangentSpace 𝓘(ℝ, E) a from P z)‖ ≤ r →
      ‖(show TangentSpace 𝓘(ℝ, E) a from (1 - P) z)‖ ≤ r →
      ‖(show TangentSpace 𝓘(ℝ, E) a from P z')‖ ≤ r →
      ‖(show TangentSpace 𝓘(ℝ, E) a from (1 - P) z')‖ ≤ r →
      negGradientFlow g hf t (q.symm z) = q.symm z' →
      ∀ s ∈ Icc 0 t, negGradientFlow g hf s (q.symm z) ∈ q.source ∧
        ‖(show TangentSpace 𝓘(ℝ, E) a from P (q (negGradientFlow g hf s (q.symm z))))‖ ≤ r ∧
        ‖(show TangentSpace 𝓘(ℝ, E) a from
          (1 - P) (q (negGradientFlow g hf s (q.symm z))))‖ ≤ r := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The tangent space at `a` is `E` with the inner product of `g` at `a`; `ι` is the identity
  -- of `E`, so `ι v` is `v` read in the tangent space, by definition.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) a :=
    (LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) a).toContinuousLinearEquiv
  obtain ⟨c, hc, h₁, h₂⟩ :=
    ha.exists_pos_inner_apply_le_of_neg_mgradient g hA hP hAP hα hs hu
  exact exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq g hf ha hA hP hAP hq haq hqa
    hqd (ι : E →L[ℝ] TangentSpace 𝓘(ℝ, E) a) (ι : E →L[ℝ] TangentSpace 𝓘(ℝ, E) a) hc h₁ h₂

end SymplecticGeometry

end
