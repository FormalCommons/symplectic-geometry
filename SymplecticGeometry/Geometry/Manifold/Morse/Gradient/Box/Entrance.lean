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
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Faces
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization

/-!
# An orbit meets the entrance face of a box at most once

Let `a` be a nondegenerate critical point of a `C²` function `f` on a compact boundaryless
manifold modelled on a finite-dimensional real space `E`, `g` a smooth Riemannian metric, `A` the
chart derivative at `a` of `-∇f`, `P` a projection giving an exponential dichotomy of `A`, and `q`
a chart at `a` with `q a = 0` whose derivative at `a`, read in the extended chart at `a`, is the
identity, such as the chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`.
Measure the two components of a point `z` by `‖L₁ (P z)‖` and `‖L₂ ((1 - P) z)‖`, for continuous
linear maps `L₁`, `L₂` into inner product spaces, injective on the range and on the kernel of `P`,
such that `A` is negative definite on the range of `P` and positive definite on its kernel for
the inner products `⟪L₁ u, L₁ v⟫` and `⟪L₂ u, L₂ v⟫`. This file shows that for small boxes no
orbit of the negative gradient flow passes twice through the entrance face
`{‖L₁ (P z)‖ = r, ‖L₂ ((1 - P) z)‖ ≤ δ * r}`, and that the norm of the metric at `a` is such a
norm.

The argument: on that face `f` is above `f a`
(`SymplecticGeometry.exists_pos_forall_lt_comp_symm_and_comp_symm_lt`), so between two passages
the orbit stays at or above the level of `a`, hence near `a`
(`Flow.exists_mem_nhds_forall_apply_mem_of_le`, since a nondegenerate critical point is an
isolated rest point). Read in `q`, the orbit is then a solution of `γ' = V γ` for the coordinate
field `V` of `-∇f`, which vanishes at `0` with derivative `A`
(`SymplecticGeometry.mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt`), and it avoids `0`.
At the second passage it lies in the cone `ν₂ < ν₁`, so `ν₁ = ‖L₁ (P ·)‖ ^ 2` strictly decreases
along it (`ContinuousLinearMap.exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq`), which is
absurd since `ν₁` is `r ^ 2` at both passages.

For the metric at `a`, the hypotheses on the norms hold by
`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_pos_inner_apply_le_of_neg_mgradient`, in
`SymplecticGeometry.Geometry.Manifold.Morse.Linearization`: there `g_a (v, A v)` is minus the
second derivative of `f` at `a` read in the extended chart, which is positive definite on the
range of `P` and negative definite on its kernel.

Some hypothesis on the norms is needed: for an arbitrary norm, the stable component need not
shrink along the orbits of a linear flow. For `A = diag(-1, -10)` on `ℝ²`, all of it stable, and
the positive definite form `Q (x, y) = x² + 1.8 * x * y + y²`, the derivative of `Q` along
`t ↦ exp (t • A) v` is `-2 * x² - 19.8 * x * y - 20 * y²`, which is `2.68 > 0` at
`v = (1, -0.6)`.

## Main results

* `SymplecticGeometry.exists_pos_forall_norm_lt_of_negGradientFlow`: near `a`, along an orbit
  that ends in the cone `‖L₂ ((1 - P) ·)‖ < ‖L₁ (P ·)‖`, the stable component decreases.
* `SymplecticGeometry.exists_pos_forall_eq_zero_of_negGradientFlow_comp_symm_eq`: an orbit meets
  the entrance face at most once, for such norms.
* `SymplecticGeometry.exists_pos_forall_eq_zero_of_negGradientFlow_comp_symm_eq_of_metric`: the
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

/-- **The stable component decreases along orbits in the cone near a critical point.** For a
smooth Riemannian metric `g`, let `a` be a critical point of `f`, `A` the chart derivative at `a`
of `-∇f`, `P` a projection commuting with `A`, and `q` a chart of the maximal `C¹` atlas with `a`
in its source, `q a = 0`, and derivative the identity at `a` when read in the extended chart at
`a`. Let `L₁`, `L₂` be continuous linear maps into inner product spaces, `L₂` vanishing on no
nonzero vector of the range of `1 - P`, and `c > 0` with
`⟪L₁ (P v), L₁ (A (P v))⟫ ≤ -c * ‖P v‖ ^ 2` and
`c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫` for every `v`. Then there is `R > 0`
such that, if for `t > 0` the negative gradient flow keeps `y` in the source of `q`, in
`q ⁻¹' ball 0 R` and away from `a` for all times in `[0, t]`, and `w = q (φ t y)` satisfies
`‖L₂ ((1 - P) w)‖ < ‖L₁ (P w)‖`, then `‖L₁ (P w)‖ < ‖L₁ (P (q y))‖`. -/
theorem exists_pos_forall_norm_lt_of_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (hcrit : a ∈ criticalPoints 𝓘(ℝ, E) f) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (haq : a ∈ q.source) (hqa : q a = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) a a))
    (L₁ : E →L[ℝ] F₁) (L₂ : E →L[ℝ] F₂) (hL₂ : ∀ v, L₂ ((1 - P) v) = 0 → (1 - P) v = 0)
    {c : ℝ} (hc : 0 < c) (hL₁A : ∀ v, ⟪L₁ (P v), L₁ (A (P v))⟫_ℝ ≤ -c * ‖P v‖ ^ 2)
    (hL₂A : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫_ℝ) :
    ∃ R > 0, ∀ y t, 0 < t →
      (∀ s ∈ Icc 0 t, negGradientFlow g hf s y ∈ q.source ∧
        ‖q (negGradientFlow g hf s y)‖ < R ∧ negGradientFlow g hf s y ≠ a) →
      ‖L₂ ((1 - P) (q (negGradientFlow g hf t y)))‖ < ‖L₁ (P (q (negGradientFlow g hf t y)))‖ →
      ‖L₁ (P (q (negGradientFlow g hf t y)))‖ < ‖L₁ (P (q y))‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The coordinate field of `-∇f` in `q` vanishes at `0` with derivative `A`.
  obtain ⟨hV0, hVd⟩ := mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt g hf hcrit hA hq haq hqd
  rw [hqa] at hV0 hVd
  -- The coordinate field, as a map of `E` (its values lie in tangent spaces of `E`, which are
  -- `E` by definition).
  let V : E → E := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f)
  have hV0' : V 0 = 0 := hV0
  have hVd' : HasFDerivAt V A 0 := hVd
  obtain ⟨R, hR, hcone⟩ :=
    ContinuousLinearMap.exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq hV0' hVd' hP hAP L₁
      L₂ hL₂ hc hL₁A hL₂A
  refine ⟨R, hR, fun y t ht hU hlt ↦ ?_⟩
  obtain ⟨-, hanti⟩ := hcone (fun s ↦ q (negGradientFlow g hf s y)) 0 t
    (fun s hs ↦ hasDerivAt_comp_negGradientFlow g hf hq (hU s hs).1) (fun s hs ↦ (hU s hs).2.1)
    (fun s hs h0 ↦ (hU s hs).2.2 (q.injOn (hU s hs).1 haq (h0.trans hqa.symm)))
  have h := hanti (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero) (left_mem_Icc.2 ht.le)
    (right_mem_Icc.2 ht.le) ht
  simp only [Flow.map_zero_apply] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

/-- **An orbit meets the entrance face of a box at most once.** For a smooth Riemannian metric
`g`, let `a` be a nondegenerate critical point of `f`, `A` the chart derivative at `a` of `-∇f`,
and `P` a projection commuting with `A` such that `exp (t • A)` contracts the range of `P`
exponentially forward in time and the kernel of `P` exponentially backward in time. Let `q` be a
chart of the maximal `C¹` atlas with `a` in its source, `q a = 0`, and derivative the identity at
`a` when read in the extended chart at `a`. Let `L₁`, `L₂` be continuous linear maps into inner
product spaces that vanish on no nonzero vector of the range of `P` and of `1 - P` respectively,
and `c > 0` with `⟪L₁ (P v), L₁ (A (P v))⟫ ≤ -c * ‖P v‖ ^ 2` and
`c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫` for every `v`. Then there are
`r₀ > 0` and `δ > 0` such that for every `0 < r ≤ r₀`, if `z` and `z'` both satisfy
`‖L₁ (P ·)‖ = r` and `‖L₂ ((1 - P) ·)‖ ≤ δ * r`, and the negative gradient flow carries
`q.symm z` to `q.symm z'` in time `t`, then `t = 0`.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.eq_of_flow_eq_of_norm_fst_eq` is the statement for a
Morse chart in which the field is linear and the norms are Euclidean. -/
theorem exists_pos_forall_eq_zero_of_negGradientFlow_comp_symm_eq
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
      (extChartAt 𝓘(ℝ, E) a a))
    (L₁ : E →L[ℝ] F₁) (L₂ : E →L[ℝ] F₂) (hL₁ : ∀ v, L₁ (P v) = 0 → P v = 0)
    (hL₂ : ∀ v, L₂ ((1 - P) v) = 0 → (1 - P) v = 0) {c : ℝ} (hc : 0 < c)
    (hL₁A : ∀ v, ⟪L₁ (P v), L₁ (A (P v))⟫_ℝ ≤ -c * ‖P v‖ ^ 2)
    (hL₂A : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫_ℝ) :
    ∃ r₀ > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ z z' t,
      ‖L₁ (P z)‖ = r → ‖L₂ ((1 - P) z)‖ ≤ δ * r → ‖L₁ (P z')‖ = r → ‖L₂ ((1 - P) z')‖ ≤ δ * r →
      negGradientFlow g hf t (q.symm z) = q.symm z' → t = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcrit := ha.mem_criticalPoints
  set φ := negGradientFlow g hf
  have h0t : (0 : E) ∈ q.target := hqa ▸ q.map_source haq
  have hqs0 : q.symm 0 = a := by rw [← hqa, q.left_inv haq]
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
  -- Near `a`, the stable component decreases along orbits that end in the cone.
  obtain ⟨R, hR, hdec⟩ := exists_pos_forall_norm_lt_of_negGradientFlow g hf hcrit hA hP hAP hq haq
    hqa hqd L₁ L₂ hL₂ hc hL₁A hL₂A
  -- The face inequalities.
  obtain ⟨r₁, hr₁, δ₁, hδ₁, hface⟩ :=
    exists_pos_forall_lt_comp_symm_and_comp_symm_lt g ha hA hP hAP hα hs hu haq hqa hqd L₁ L₂ hL₁
      hL₂
  -- Orbits starting near `a` and staying at or above the level of `a` stay where `hdec` holds.
  set U := q.source ∩ q ⁻¹' ball 0 R
  have hU : U ∈ 𝓝 a := inter_mem (q.open_source.mem_nhds haq)
    ((q.continuousAt haq).preimage_mem_nhds (by rw [hqa]; exact ball_mem_nhds 0 hR))
  have hisol : ∀ᶠ y in 𝓝 a, (∀ t, φ t y = y) → y = a :=
    eventually_forall_negGradientFlow_eq_self_imp_eq g hf
      (eventually_eq_of_mem_criticalPoints (hf.contMDiffAt.of_le one_le_two) fun _ ↦ ha)
  obtain ⟨W, hW, hWU⟩ := Flow.exists_mem_nhds_forall_apply_mem_of_le hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) (negGradientFlow_eq_self g hf hcrit) hisol hU
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (inter_mem (q.open_target.mem_nhds h0t)
    ((q.continuousAt_symm h0t).preimage_mem_nhds (by rw [hqs0]; exact hW)))
  set δ := min δ₁ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₁ (by norm_num)
  set r₀ := min r₁ (ε / (C₁ + C₂ + 1))
  have hr₀ : 0 < r₀ := lt_min hr₁ (by positivity)
  -- A point of the entrance face of a box of radius `r ≤ r₀`.
  have hpt (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀) (z : E) (h1 : ‖L₁ (P z)‖ = r)
      (h2 : ‖L₂ ((1 - P) z)‖ ≤ δ * r) : z ∈ q.target ∧ q.symm z ∈ W ∧ f a < f (q.symm z) := by
    have hzε : z ∈ ball (0 : E) ε := by
      rw [mem_ball_zero_iff]
      have hr₀ε : r * (C₁ + C₂ + 1) ≤ ε :=
        (le_div_iff₀ (by positivity)).1 (hrr.trans (min_le_right _ _))
      have hδr : δ * r ≤ r := mul_le_of_le_one_left hr.le ((min_le_right _ _).trans (by norm_num))
      calc ‖z‖ = ‖P z + (1 - P) z‖ := by simp
        _ ≤ ‖P z‖ + ‖(1 - P) z‖ := norm_add_le _ _
        _ ≤ C₁ * r + C₂ * r := by
          gcongr
          · exact h1 ▸ hC₁P z
          · exact (hC₂P z).trans (mul_le_mul_of_nonneg_left (h2.trans hδr) hC₂.le)
        _ < r * (C₁ + C₂ + 1) := by nlinarith
        _ ≤ ε := hr₀ε
    obtain ⟨hzt, hzW⟩ := hεW hzε
    exact ⟨hzt, hzW, (hface r hr (hrr.trans (min_le_left _ _)) z).1 h1
      (h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))⟩
  -- An orbit from the face back to the face in positive time contradicts `hdec`.
  have hpos (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀) (z z' : E) (t : ℝ) (h1 : ‖L₁ (P z)‖ = r)
      (h2 : ‖L₂ ((1 - P) z)‖ ≤ δ * r) (h1' : ‖L₁ (P z')‖ = r)
      (h2' : ‖L₂ ((1 - P) z')‖ ≤ δ * r) (hzz' : φ t (q.symm z) = q.symm z') : ¬ 0 < t := by
    intro ht
    obtain ⟨hzt, hzW, -⟩ := hpt r hr hrr z h1 h2
    obtain ⟨hz't, -, hfz'⟩ := hpt r hr hrr z' h1' h2'
    have hlev (s : ℝ) (hs : s ∈ Icc 0 t) : f a < f (φ s (q.symm z)) :=
      hfz'.trans_le (by rw [← hzz']; exact antitone_negGradientFlow g hf _ hs.2)
    have hδr : δ * r < r := mul_lt_of_lt_one_left hr ((min_le_right _ _).trans_lt (by norm_num))
    have h := hdec (q.symm z) t ht (fun s hs ↦ by
        have hU' : φ s (q.symm z) ∈ U := hWU _ hzW s hs.1 (hlev s hs).le
        exact ⟨hU'.1, mem_ball_zero_iff.1 hU'.2, fun h ↦ (hlev s hs).ne' (by rw [h])⟩)
      (by rw [hzz', q.right_inv hz't, h1']; exact h2'.trans_lt hδr)
    rw [hzz', q.right_inv hz't, q.right_inv hzt, h1, h1'] at h
    exact lt_irrefl r h
  refine ⟨r₀, hr₀, δ, hδ, fun r hr hrr z z' t h1 h2 h1' h2' hzz' ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht | ht | ht
  · -- In negative time, the flow carries `q.symm z'` back to `q.symm z` in positive time.
    refine absurd (neg_pos.2 ht) (hpos r hr hrr z' z (-t) h1' h2' h1 h2 ?_)
    rw [← hzz', ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  · exact ht
  · exact absurd ht (hpos r hr hrr z z' t h1 h2 h1' h2' hzz')

/-- **An orbit meets the entrance face of a box at most once, for the metric at the critical
point.** With the hypotheses of `exists_pos_forall_eq_zero_of_negGradientFlow_comp_symm_eq` on
`g`, `a`, `A`, `P` and `q`, measure both components `P z` and `(1 - P) z` by the norm of the
metric at `a`, on the tangent space at `a`. Then there are `r₀ > 0` and `δ > 0` such that for
every `0 < r ≤ r₀`, if `z` and `z'` both satisfy `‖P ·‖ = r` and `‖(1 - P) ·‖ ≤ δ * r` for that
norm, and the negative gradient flow carries `q.symm z` to `q.symm z'` in time `t`, then
`t = 0`. -/
theorem exists_pos_forall_eq_zero_of_negGradientFlow_comp_symm_eq_of_metric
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
    ∃ r₀ > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ z z' t,
      ‖(show TangentSpace 𝓘(ℝ, E) a from P z)‖ = r →
      ‖(show TangentSpace 𝓘(ℝ, E) a from (1 - P) z)‖ ≤ δ * r →
      ‖(show TangentSpace 𝓘(ℝ, E) a from P z')‖ = r →
      ‖(show TangentSpace 𝓘(ℝ, E) a from (1 - P) z')‖ ≤ δ * r →
      negGradientFlow g hf t (q.symm z) = q.symm z' → t = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The tangent space at `a` is `E` with the inner product of `g` at `a`; `ι` is the identity
  -- of `E`, so `ι v` is `v` read in the tangent space, by definition.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) a :=
    (LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) a).toContinuousLinearEquiv
  obtain ⟨c, hc, h₁, h₂⟩ :=
    ha.exists_pos_inner_apply_le_of_neg_mgradient g hA hP hAP hα hs hu
  exact exists_pos_forall_eq_zero_of_negGradientFlow_comp_symm_eq g hf ha hA hP hAP hα hs hu hq
    haq hqa hqd (ι : E →L[ℝ] TangentSpace 𝓘(ℝ, E) a) ι
    (fun _ h ↦ ι.injective (h.trans (map_zero ι).symm))
    (fun _ h ↦ ι.injective (h.trans (map_zero ι).symm)) hc h₁ h₂

end SymplecticGeometry

end
