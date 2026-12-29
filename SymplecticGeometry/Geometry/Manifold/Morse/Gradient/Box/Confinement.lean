/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Tangent
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound
import SymplecticGeometry.Analysis.ODE.ConeCondition
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Trapping
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Breaking
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Topology.VectorBundle.Riemannian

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
* `NegGradientBoxChart.exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq`:
  the same in the coordinates of a box chart `B`, where the box is
  `closedBall 0 r ×ˢ closedBall 0 r` in `B.stable × B.unstable`, normed as subspaces of the
  tangent space at the critical point with the metric there.
* `NegGradientBoxChart.exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq_of_pos`:
  the same for the norms of any Riemannian structure, with a change of radius: a passage between
  two points of a small enough box stays in a given box. It rests on the equivalence of the norms
  of two Riemannian structures (`Bundle.RiemannianMetric.exists_pos_norm_le_mul_norm`).
* `SymplecticGeometry.exists_isNegGradientBallChart_eventually_forall_nonpos_mem_ball`: there is
  a box chart on a ball at a nondegenerate critical point `p` such that, for every point of the
  unstable set of `p` near `p`, the whole backward orbit stays in the open ball of the chart. The
  backward orbit enters a small box, and a passage from there to the point stays in it.
* `NegGradientBoxChart.eventually_exists_eventually_forall_mem_box_of_tendsto`: passages
  `φ u pₙ`, `u ∈ [0, tₙ]`, through a small open box of a box chart, with `pₙ → p₀`, `tₙ → ∞`
  and `φ tₙ pₙ → p₁`, lie in any given smaller open box for `u ∈ [T, tₙ - T]`, for some `T` and
  large `n`. The forward orbit of `p₀` and the backward orbit of `p₁` stay, as limits of the
  passages, in a closed box where `c` is the only critical point, so they tend to `c`
  (`exists_mem_stableSet_negGradientFlow_of_forall_mem`); the passages are in the smaller box at
  the times `T` and `tₙ - T` by continuity of the flow, and in between by the confinement above.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (boxes at the critical points, there in Morse charts for
  a metric that is Euclidean there; here for any metric).
-/

public section

open Bundle Filter Function Metric NormedSpace Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold InnerProductSpace NNReal Topology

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
  -- By `hL₁A`, `hL₂A` and Cauchy–Schwarz, `L₁` and `L₂` are bounded below on the range of `P`
  -- and of `1 - P` respectively.
  have hC₁ (v : E) : ‖P v‖ ≤ ‖L₁‖ * ‖A‖ / c * ‖L₁ (P v)‖ :=
    L₁.norm_le_mul_norm_apply_of_inner_le_neg_mul_norm_sq A hc (hL₁A v)
  have hC₂ (v : E) : ‖(1 - P) v‖ ≤ ‖L₂‖ * ‖A‖ / c * ‖L₂ ((1 - P) v)‖ :=
    L₂.norm_le_mul_norm_apply_of_mul_norm_sq_le_inner A hc (hL₂A v)
  -- Read in `q`, the orbits solve `γ' = V γ` for a map `V` vanishing at `0` with derivative `A`.
  obtain ⟨V, hV0, hVd, hγV⟩ :=
    exists_eq_zero_hasFDerivAt_hasDerivAt_comp_negGradientFlow g hf hcrit hA hq haq hqa hqd
  -- Near `0`, solutions of `γ' = V γ` that avoid `0` stay in the box of their two ends.
  obtain ⟨R, hR, hbox⟩ := ContinuousLinearMap.exists_pos_forall_norm_le_max_norm hV0 hVd hP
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
  -- The box of radius `r ≤ r₀` lies where the trapping lemmas apply.
  obtain ⟨r₀, hr₀, hpt⟩ : ∃ r₀ > 0, ∀ r ≤ r₀, ∀ z, ‖L₁ (P z)‖ ≤ r →
      ‖L₂ ((1 - P) z)‖ ≤ r → z ∈ q.target ∧ q.symm z ∈ W := by
    simpa using LinearMap.exists_pos_forall_mem_of_norm_apply_le L₁ L₂ (P : E →ₗ[ℝ] E)
      (by simpa using hC₁) (by simpa using hC₂)
      (inter_mem (q.open_target.mem_nhds h0t)
        ((q.continuousAt_symm h0t).preimage_mem_nhds (by rw [hqs0]; exact hW)))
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
    have hya : q.symm z = a := Flow.eq_of_fixed_of_mem_orbit hφa ⟨s, h⟩
    rw [← q.right_inv hzt, hya, hqa]
  -- The piece of orbit stays in `U`.
  have hU' (s : ℝ) (hs : s ∈ Icc 0 t) : φ s (q.symm z) ∈ U :=
    hWU _ hzW t (hzz' ▸ hz'W) s hs
  -- The orbit read in `q`.
  set γ : ℝ → E := fun s ↦ q (φ s (q.symm z))
  have hγ (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt γ (V (γ s)) s :=
    hγV _ s (hU' s hs).1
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
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (haq : a ∈ q.source) (hqa : q a = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) a a)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ r₀ > 0, ∀ r, r ≤ r₀ → ∀ z z' t,
      ‖(tangentSpaceCastModel 𝓘(ℝ, E) a).symm (P z)‖ ≤ r →
      ‖(tangentSpaceCastModel 𝓘(ℝ, E) a).symm ((1 - P) z)‖ ≤ r →
      ‖(tangentSpaceCastModel 𝓘(ℝ, E) a).symm (P z')‖ ≤ r →
      ‖(tangentSpaceCastModel 𝓘(ℝ, E) a).symm ((1 - P) z')‖ ≤ r →
      negGradientFlow g hf t (q.symm z) = q.symm z' →
      ∀ s ∈ Icc 0 t, negGradientFlow g hf s (q.symm z) ∈ q.source ∧
        ‖(tangentSpaceCastModel 𝓘(ℝ, E) a).symm
          (P (q (negGradientFlow g hf s (q.symm z))))‖ ≤ r ∧
        ‖(tangentSpaceCastModel 𝓘(ℝ, E) a).symm
          ((1 - P) (q (negGradientFlow g hf s (q.symm z))))‖ ≤ r := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The tangent space at `a` is `E` with the inner product of `g` at `a`, read through `ι`.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) a := (tangentSpaceCastModel 𝓘(ℝ, E) a).symm
  obtain ⟨c, hc, h₁, h₂⟩ :=
    ha.exists_pos_inner_apply_le_of_neg_mgradient g hA hP hAP hα hs hu
  simpa only [ContinuousLinearEquiv.coe_coe] using
    exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq g hf ha hA hP hAP hq haq hqa hqd
      (ι : E →L[ℝ] TangentSpace 𝓘(ℝ, E) a) (ι : E →L[ℝ] TangentSpace 𝓘(ℝ, E) a) hc
      (by simpa only [ContinuousLinearEquiv.coe_coe] using h₁)
      (by simpa only [ContinuousLinearEquiv.coe_coe] using h₂)

variable {g} in
/-- **Near a critical point, backward orbits in the unstable set stay in a ball chart.** At a
nondegenerate critical point `p` of `f` there is a box chart on a ball `(q, P, ρ)` at `p` such
that every point `z` of the unstable set of `p` close enough to `p` has its whole backward orbit
in the open ball of radius `ρ`: for every `u ≤ 0`, the image of `z` at time `u` lies in the
source of `q` and is sent by `q` to a point of norm less than `ρ`. -/
theorem exists_isNegGradientBallChart_eventually_forall_nonpos_mem_ball
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    ∃ (q : OpenPartialHomeomorph M E) (P : E →L[ℝ] E) (ρ : ℝ),
      IsNegGradientBallChart g hf p q P ρ ∧
      ∀ᶠ z in 𝓝 p, z ∈ (negGradientFlow g hf).unstableSet p → ∀ u ≤ 0,
        negGradientFlow g hf u z ∈ q.source ∧ ‖q (negGradientFlow g hf u z)‖ < ρ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    hp.exists_projection_exponential_bounds_neg_mgradient g (A := LinearMap.toContinuousLinearMap
      (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)) rfl
  obtain ⟨q, ρ, h⟩ :=
    exists_isNegGradientBallChart_of_exponential_bounds (hf := hf) hp rfl hP hAP hα hs hu
  obtain ⟨r₀, hr₀, hconf⟩ := exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq_of_metric
    g hf hp rfl hP hAP hα hs hu h.mem_maximalAtlas h.mem_source h.apply_self h.hasFDerivAt
  -- Both components are measured with the metric at `p`, read through `ι`.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) p := (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
  have hι (v : E) : ‖v‖ ≤ ‖(ι.symm : TangentSpace 𝓘(ℝ, E) p →L[ℝ] E)‖ * ‖ι v‖ := by
    simpa using (ι.symm : TangentSpace 𝓘(ℝ, E) p →L[ℝ] E).le_opNorm (ι v)
  -- A small box lies in the open ball of radius `ρ`.
  obtain ⟨r₁, hr₁, hball⟩ := LinearMap.exists_pos_forall_mem_of_norm_apply_le ι ι
    (P : E →ₗ[ℝ] E) (fun v ↦ hι _) (fun v ↦ hι _) (ball_mem_nhds (0 : E) h.pos)
  set r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  set box : Set E := {w | ‖ι (P w)‖ ≤ r ∧ ‖ι ((1 - P) w)‖ ≤ r}
  have hbox : box ∈ 𝓝 (0 : E) := by
    have hc₁ : Continuous fun w : E ↦ ‖ι (P w)‖ := by fun_prop
    have hc₂ : Continuous fun w : E ↦ ‖ι ((1 - P) w)‖ := by fun_prop
    exact inter_mem
      (hc₁.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by simpa using hr)))
      (hc₂.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by simpa using hr)))
  -- The points near `p` lie in the source of `q` and are read in the box.
  have hV : q.source ∩ q ⁻¹' box ∈ 𝓝 p := inter_mem (q.open_source.mem_nhds h.mem_source)
    ((q.continuousAt h.mem_source).preimage_mem_nhds (by rw [h.apply_self]; exact hbox))
  refine ⟨q, P, ρ, h, Filter.mem_of_superset hV fun z hz hzu u hu0 ↦ ?_⟩
  -- The backward orbit of `z` enters the box before time `u`.
  obtain ⟨u', ⟨hu's, hu'b⟩, hu'u⟩ :=
    (((Flow.mem_unstableSet.1 hzu).eventually hV).and (eventually_le_atBot u)).exists
  have hzz : φ (-u') (q.symm (q (φ u' z))) = q.symm (q z) := by
    rw [q.left_inv hu's, q.left_inv hz.1, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  obtain ⟨hsrc, h₁, h₂⟩ := hconf r (min_le_left _ _) _ _ _ hu'b.1 hu'b.2 hz.2.1 hz.2.2 hzz
    (u - u') ⟨by linarith, by linarith⟩
  rw [q.left_inv hu's, ← Flow.map_add, sub_add_cancel] at hsrc h₁ h₂
  exact ⟨hsrc, mem_ball_zero_iff.1 (hball r (min_le_right _ _) _ h₁ h₂)⟩

namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M}

/-- **A passage through a box chart stays in the box, in box coordinates.** Let `B` be a box chart
at a nondegenerate critical point `c`, and give `B.stable` and `B.unstable` the norms of the metric
`g` at `c`. Then there is `r₀ > 0` such that for every `r ≤ r₀`, if `z` and `z'` lie in the box
`closedBall 0 r ×ˢ closedBall 0 r` of `B.stable × B.unstable` and the negative gradient flow
carries `B.read z` to `B.read z'` in time `t`, then at every time `s ∈ [0, t]` the orbit of
`B.read z` is `B.read y` for some `y` in the same box with `B.addL y ∈ B.q.target`, so that the
orbit point lies in the chart's image of the box. -/
theorem exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq
    (B : NegGradientBoxChart g hf c) (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ r₀ > 0, ∀ r, r ≤ r₀ →
      ∀ z ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
      ∀ z' ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r, ∀ t,
      negGradientFlow g hf t (B.read z) = B.read z' →
      ∀ s ∈ Icc 0 t, ∃ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
        B.addL y ∈ B.q.target ∧ negGradientFlow g hf s (B.read z) = B.read y := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
  -- A pair lies in the box of radius `r` exactly when its image `v` under `B.addL` has both
  -- components `P v` and `(1 - P) v` of norm at most `r` for the metric at `c`.
  have hbox (r : ℝ) (v : E) :
      B.addLEquiv.symm v ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r ↔
        ‖ι (B.P v)‖ ≤ r ∧ ‖ι ((1 - B.P) v)‖ ≤ r := by
    simp [mem_prod, ← Submodule.norm_coe,
      coe_addLEquiv_symm_apply_fst, coe_addLEquiv_symm_apply_snd, ι]
  obtain ⟨K, α, hα, hs, hu⟩ := B.exists_dichotomy
  obtain ⟨r₀, hr₀, h⟩ := exists_pos_forall_mem_box_of_negGradientFlow_comp_symm_eq_of_metric g hf
    hc B.coe_A B.isIdempotentElem_P B.commute_A_P hα hs hu B.mem_maximalAtlas_one B.mem_source
    B.apply_self B.hasFDerivAt
  refine ⟨r₀, hr₀, fun r hr z hz z' hz' t hzz' s hst ↦ ?_⟩
  rw [← B.addLEquiv_symm_addL z, hbox] at hz
  rw [← B.addLEquiv_symm_addL z', hbox] at hz'
  rw [read_def, read_def] at hzz'
  obtain ⟨hsrc, h₁, h₂⟩ := h r hr _ _ t hz.1 hz.2 hz'.1 hz'.2 hzz' s hst
  rw [read_def]
  exact ⟨B.addLEquiv.symm (B.q (negGradientFlow g hf s (B.q.symm (B.addL z)))),
    (hbox r _).2 ⟨h₁, h₂⟩, by simpa using B.q.map_source hsrc,
    (B.read_eq_of_addL_eq_apply hsrc (B.addL_addLEquiv_symm _)).symm⟩

/-- **A passage through a small box chart stays in a given box, for any Riemannian structure.**
Let `B` be a box chart at a nondegenerate critical point `c`, give `B.stable` and `B.unstable`
the norms of the ambient Riemannian structure, which need not be that of `g`, and let `r > 0`.
Then there is `ε > 0` such that if `z` and `z'` lie in the box
`closedBall 0 ε ×ˢ closedBall 0 ε` of `B.stable × B.unstable` and the negative gradient flow carries
`B.read z` to `B.read z'` in time `t`, then at every time `s ∈ [0, t]` the orbit of `B.read z`
is `B.read y` for some `y` in the box `closedBall 0 r ×ˢ closedBall 0 r` with
`B.addL y ∈ B.q.target`. This follows from
`NegGradientBoxChart.exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq`, since the norms
of the two structures on the tangent space at `c` are equivalent
(`Bundle.RiemannianMetric.exists_pos_norm_le_mul_norm`). -/
theorem exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq_of_pos
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (B : NegGradientBoxChart g hf c) (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ z ∈ closedBall (0 : B.stable) ε ×ˢ closedBall (0 : B.unstable) ε,
      ∀ z' ∈ closedBall (0 : B.stable) ε ×ˢ closedBall (0 : B.unstable) ε, ∀ t,
      negGradientFlow g hf t (B.read z) = B.read z' →
      ∀ s ∈ Icc 0 t, ∃ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
        B.addL y ∈ B.q.target ∧ negGradientFlow g hf s (B.read z) = B.read y := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    RiemannianMetric.exists_pos_norm_le_mul_norm g.toRiemannianMetric inst.g c
  obtain ⟨C₂, hC₂, h₂⟩ :=
    RiemannianMetric.exists_pos_norm_le_mul_norm inst.g g.toRiemannianMetric c
  -- A box of radius `ρ / C₁` for the ambient norms lies in the box of radius `ρ` for those of
  -- `g`, and a box of radius `ρ` for the norms of `g` in the box of radius `C₂ * ρ`.
  have to_g (ρ : ℝ) (z : B.stable × B.unstable)
      (hz : z ∈ closedBall (0 : B.stable) (ρ / C₁) ×ˢ closedBall (0 : B.unstable) (ρ / C₁)) :
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      z ∈ closedBall (0 : B.stable) ρ ×ˢ closedBall (0 : B.unstable) ρ := by
    simp only [mem_prod, mem_closedBall_zero_iff, ← Submodule.norm_coe, le_div_iff₀ hC₁] at hz
    have h₁₁ : _ ≤ ρ := (h₁ z.1).trans (by linarith)
    have h₁₂ : _ ≤ ρ := (h₁ z.2).trans (by linarith)
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    simpa [mem_prod, ← Submodule.norm_coe] using And.intro h₁₁ h₁₂
  have to_amb (ρ : ℝ) (y : B.stable × B.unstable)
      (hy : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.toRiemannianMetric⟩
      y ∈ closedBall (0 : B.stable) ρ ×ˢ closedBall (0 : B.unstable) ρ) :
      y ∈ closedBall (0 : B.stable) (C₂ * ρ) ×ˢ closedBall (0 : B.unstable) (C₂ * ρ) := by
    have hy' : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.toRiemannianMetric⟩
        ‖(y.1 : TangentSpace 𝓘(ℝ, E) c)‖ ≤ ρ ∧ ‖(y.2 : TangentSpace 𝓘(ℝ, E) c)‖ ≤ ρ := by
      let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      simpa [mem_prod, ← Submodule.norm_coe] using hy
    simp only [mem_prod, mem_closedBall_zero_iff, ← Submodule.norm_coe]
    exact ⟨(h₂ _).trans (by gcongr; exact hy'.1), (h₂ _).trans (by gcongr; exact hy'.2)⟩
  obtain ⟨r₀, hr₀, hconf⟩ := B.exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq hc
  set ρ := min r₀ (r / C₂)
  refine ⟨ρ / C₁, by positivity, fun z hz z' hz' t hzz' s hs ↦ ?_⟩
  obtain ⟨y, hy, hyq, hys⟩ :=
    hconf ρ (min_le_left _ _) z (to_g ρ z hz) z' (to_g ρ z' hz') t hzz' s hs
  have hρ : C₂ * ρ ≤ r :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₂.le).trans_eq (mul_div_cancel₀ _ hC₂.ne')
  exact ⟨y, (by gcongr : closedBall (0 : B.stable) (C₂ * ρ) ×ˢ closedBall (0 : B.unstable) (C₂ * ρ)
    ⊆ closedBall 0 r ×ˢ closedBall 0 r) (to_amb ρ y hy), hyq, hys⟩

/-- **A passage through a box chart spends a bounded time outside every smaller box.** Let `B` be
a box chart at a nondegenerate critical point `c`, with `B.stable` and `B.unstable` normed by the
metric `g` at `c`, and `φ` the negative gradient flow. Then for every small `δ > 0` the following
holds. Let `pₙ → p₀` along a filter, and times `tₙ → ∞` such that `φ tₙ pₙ` tends to a point `p₁`
and eventually the orbit `φ u pₙ`, `u ∈ [0, tₙ]`, stays in the source of `B.q` with readings in
the open box of radius `δ`. Then for every `δ' > 0` there is a time `T ≥ 0` such that eventually,
for every `u ∈ [T, tₙ - T]`, the point `φ u pₙ` lies in the source of `B.q` with reading in the
open box of radius `δ'`. -/
theorem eventually_exists_eventually_forall_mem_box_of_tendsto
    (B : NegGradientBoxChart g hf c) (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    {ι : Type*} {l : Filter ι} [l.NeBot] :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p : ι → M) (p₀ p₁ : M) (t : ι → ℝ),
      Tendsto p l (𝓝 p₀) → Tendsto t l atTop →
      Tendsto (fun n ↦ negGradientFlow g hf (t n) (p n)) l (𝓝 p₁) →
      (∀ᶠ n in l, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (p n) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (p n))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ∀ δ' > 0, ∃ T ≥ (0 : ℝ), ∀ᶠ n in l, ∀ u ∈ Icc T (t n - T),
        negGradientFlow g hf u (p n) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (p n))) ∈
          ball (0 : B.stable) δ' ×ˢ ball (0 : B.unstable) δ' := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  -- A closed box `K` around `c` in which `c` is the only critical point.
  have hU : {y | y ∈ criticalPoints 𝓘(ℝ, E) f → y = c} ∈ 𝓝 c :=
    eventually_eq_of_mem_criticalPoints (hf.contMDiffAt.of_le one_le_two) fun _ ↦ hc
  have h0t : (0 : E) ∈ B.q.target := by
    rw [← B.apply_self]
    exact B.q.map_source B.mem_source
  have hqs0 : B.q.symm 0 = c := by rw [← B.apply_self, B.q.left_inv B.mem_source]
  have hs : B.q.target ∩ B.q.symm ⁻¹' {y | y ∈ criticalPoints 𝓘(ℝ, E) f → y = c} ∈ 𝓝 (0 : E) :=
    inter_mem (B.q.open_target.mem_nhds h0t)
      ((B.q.continuousAt_symm h0t).preimage_mem_nhds (by rwa [hqs0]))
  obtain ⟨δ₀, hmaps, hδ₀⟩ := ((B.eventually_mapsTo_addL hs).and self_mem_nhdsWithin).exists
  set K := B.read '' (closedBall (0 : B.stable) δ₀ ×ˢ closedBall (0 : B.unstable) δ₀)
  have hK : IsClosed K :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (B.continuousOn_read (hmaps.mono_right inter_subset_left))).isClosed
  have hKc : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f ∩ K, y = c := by
    rintro _ ⟨hy, z, hz, rfl⟩
    rw [read_def] at hy ⊢
    exact (hmaps hz).2 hy
  have hfin : (criticalPoints 𝓘(ℝ, E) f ∩ K).Finite :=
    (finite_singleton c).subset fun y hy ↦ hKc y hy
  filter_upwards [Ioc_mem_nhdsGT (mem_Ioi.1 hδ₀)] with δ hδ p p₀ p₁ t hp ht hp₁
    hpass δ' hδ'
  -- The points of the passages lie in `K`.
  have hmemK {x : M} (hx : x ∈ B.q.source)
      (hxδ : B.addLEquiv.symm (B.q x) ∈ ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) :
      x ∈ K :=
    ⟨_, ⟨closedBall_subset_closedBall hδ.2 (ball_subset_closedBall hxδ.1),
      closedBall_subset_closedBall hδ.2 (ball_subset_closedBall hxδ.2)⟩,
      B.read_eq_of_addL_eq_apply hx (B.addL_addLEquiv_symm _)⟩
  -- As limits of the passages, the forward orbit of `p₀` and the backward orbit of `p₁` stay in
  -- `K`, so they tend to `c`.
  have hfw (u : ℝ) (hu : 0 ≤ u) : φ u p₀ ∈ K :=
    hK.mem_of_tendsto (((φ.continuous_toFun u).tendsto _).comp hp) <| by
      filter_upwards [hpass, ht.eventually_ge_atTop u] with n hn hun
      exact hmemK (hn u ⟨hu, hun⟩).1 (hn u ⟨hu, hun⟩).2
  have hbw (u : ℝ) (hu : u ≤ 0) : φ u p₁ ∈ K := by
    refine hK.mem_of_tendsto (((φ.continuous_toFun u).tendsto _).comp hp₁) ?_
    filter_upwards [hpass, ht.eventually_ge_atTop (-u)] with n hn hun
    have h := hn (u + t n) ⟨by linarith, by linarith⟩
    rw [Flow.map_add] at h
    exact hmemK h.1 h.2
  obtain ⟨c₀, hc₀, hstab⟩ := exists_mem_stableSet_negGradientFlow_of_forall_mem g hf hK hfin hfw
  obtain ⟨c₁, hc₁, hunst⟩ :=
    exists_mem_unstableSet_negGradientFlow_of_forall_mem g hf hK hfin hbw
  rw [hKc c₀ hc₀] at hstab
  rw [hKc c₁ hc₁] at hunst
  -- A box of radius `r` small enough for the confinement and below `δ'`.
  obtain ⟨r₀, hr₀, hconf⟩ := B.exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq hc
  set r := min r₀ (δ' / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hδ')
  have hrδ' : r < δ' := (min_le_right _ _).trans_lt (half_lt_self hδ')
  set V := B.q.source ∩ B.q ⁻¹' (B.addLEquiv.symm ⁻¹' (ball (0 : B.stable) r ×ˢ
    ball (0 : B.unstable) r))
  have hVo : IsOpen V := B.q.isOpen_inter_preimage
    ((isOpen_ball.prod isOpen_ball).preimage B.addLEquiv.symm.continuous)
  have hcV : c ∈ V := ⟨B.mem_source, by simp [B.apply_self, hr]⟩
  -- The limit orbits enter that box by a time `T`, and so do the passages, for large `n`, at the
  -- times `T` and `tₙ - T`.
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((Flow.mem_stableSet.1 hstab).eventually
    (hVo.mem_nhds hcV))
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 ((Flow.mem_unstableSet.1 hunst).eventually
    (hVo.mem_nhds hcV))
  set T := max (max T₁ (-T₂)) 0
  refine ⟨T, le_max_right _ _, ?_⟩
  have h₁ : ∀ᶠ n in l, φ T (p n) ∈ V :=
    (((φ.continuous_toFun T).tendsto _).comp hp).eventually
      (hVo.mem_nhds (hT₁ T ((le_max_left _ _).trans (le_max_left _ _))))
  have h₂ : ∀ᶠ n in l, φ (t n - T) (p n) ∈ V := by
    have := (((φ.continuous_toFun (-T)).tendsto _).comp hp₁).eventually
      (hVo.mem_nhds (hT₂ (-T) (by linarith [(le_max_right T₁ (-T₂)).trans (le_max_left _ 0)])))
    filter_upwards [this] with n hn
    rwa [Function.comp_apply, ← Flow.map_add, neg_add_eq_sub] at hn
  filter_upwards [h₁, h₂] with n hn₁ hn₂ u hu
  -- In between, the confinement keeps the passage in the closed box of radius `r`.
  have hbox {x : M} (hx : x ∈ V) : B.addLEquiv.symm (B.q x) ∈
      closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r :=
    ⟨ball_subset_closedBall hx.2.1, ball_subset_closedBall hx.2.2⟩
  have hread {x : M} (hx : x ∈ V) : B.read (B.addLEquiv.symm (B.q x)) = x :=
    B.read_eq_of_addL_eq_apply hx.1 (B.addL_addLEquiv_symm _)
  have hflow : φ (t n - T - T) (B.read (B.addLEquiv.symm (B.q (φ T (p n))))) =
      B.read (B.addLEquiv.symm (B.q (φ (t n - T) (p n)))) := by
    rw [hread hn₁, hread hn₂, ← Flow.map_add, sub_add_cancel]
  obtain ⟨y, hy, hyq, hyu⟩ := hconf r (min_le_left _ _) _ (hbox hn₁) _ (hbox hn₂) _ hflow (u - T)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [hread hn₁, ← Flow.map_add, sub_add_cancel] at hyu
  rw [hyu, B.addLEquiv_symm_q_read hyq]
  exact ⟨B.read_mem_source hyq, closedBall_subset_ball hrδ' hy.1,
    closedBall_subset_ball hrδ' hy.2⟩

end NegGradientBoxChart

end SymplecticGeometry

end
