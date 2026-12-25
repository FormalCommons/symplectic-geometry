/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalSolution
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.ChristoffelMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.SectionAlongMap.Hom
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.ODE.ExistUnique

/-!
# Uniqueness for linear equations along a curve

Let `cov` be a covariant derivative on `TM`, `γ : ℝ → M` a curve and `A t` an endomorphism of
`T_(γ t) M` for each parameter `t`. This file proves that solutions of the linear equation
`D V / dt + A V = 0`, where `D / dt` is Tau Ceti's `CovariantDerivative.alongCurve`, are
determined on a preconnected parameter set by their value at one parameter. No metric and no
torsion condition is put on `cov`: it need only be continuous.

In the trivialization of `TM` at a point `x`, the equation reads `v' = -P(t) v` for the chart
reading `v` of `V`, where `P(t)` is `A t` read in the trivialization plus the Christoffel term
`Γ(γ t)(·, c'(t))` of `cov` along the chart reading `c` of `γ`
(`CovariantDerivative.hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero`). This follows from
the chart form of `D V / dt + A V`, `CovariantDerivative.alongCurve_add_apply_eq_symmL`, with
the reading of `A t` written by `TauCeti.Manifold.sectionCoord_clm_eq_inCoordinates`.
Near each parameter `t₁`, in the chart at `γ t₁`, the coefficient `P` is bounded, since `A`
and `γ'` are continuous there and the Christoffel map of a continuous connection is continuous
(`CovariantDerivative.continuousAt_christoffelMap`). Tau Ceti's uniqueness theorem for Lipschitz
ODEs, `ODE.eqOn_Icc_of_lipschitzOnWith`, then shows
that two solutions agree near `t₁` exactly when they agree at `t₁`, and
`IsPreconnected.induction₂` spreads this over the parameter set. The metric case with `A = 0` is
Tau Ceti's `CovariantDerivative.IsMetricCompatible.eq_of_alongCurve_eq_zero_of_mdifferentiableAt`,
which compares inner products instead.

## Main results

* `CovariantDerivative.hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero`: the linear ODE that the
  chart reading of a solution satisfies.
* `CovariantDerivative.alongCurve_add_add_eq_zero`: the sum of two solutions at a parameter is a
  solution there.
* `CovariantDerivative.eq_of_alongCurve_add_eq_zero`: two solutions on a preconnected parameter
  set that agree at one parameter agree on the whole set.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
-/

public section

open Bundle Filter Set TauCeti.Manifold
open scoped Manifold Topology ContDiff NNReal

namespace CovariantDerivative

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The equation `D V / dt + A V = 0` in a chart.** Let `V` be a field along `γ` whose lift to
the tangent bundle is differentiable at `t`, and suppose that `D V / dt + A t (V t) = 0` at `t`.
Then in the trivialization of `TM` at any `x` whose base set contains `γ t`, the reading `v` of
`V` has derivative `-(Â(t) + Γ(γ t)(·, c'(t))) (v t)` at `t`, where `Â(t)` is `A t` read in the
trivialization, `Γ` is the Christoffel map of `cov` there, and `c` is the reading of `γ` in the
chart at `x`. -/
theorem hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero {γ : 𝕜 → M}
    {V : ∀ t, TangentSpace I (γ t)} {A : ∀ t, TangentSpace I (γ t) →L[𝕜] TangentSpace I (γ t)}
    {x : M} {t : 𝕜} (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hV : MDifferentiableAt 𝓘(𝕜) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t)
    (h : cov.alongCurve γ V t + A t (V t) = 0) :
    HasDerivAt (sectionCoord 𝕜 (F := E) γ V x)
      (-(ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x (γ t) x
            (γ t) (A t) +
          (christoffelMap (Module.finBasis 𝕜 E)
            (cov.isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) x).baseSet)) (γ t)).flip
            (deriv (extChartAt I x ∘ γ) t))
        (sectionCoord 𝕜 (F := E) γ V x t)) t := by
  set e := trivializationAt E (TangentSpace I) x
  have hγ : MDifferentiableAt 𝓘(𝕜) I γ t := (mdifferentiableAt_proj (TangentSpace I)).comp t hV
  -- Read the equation in the trivialization at `x`.
  have hcoord := congrArg (e.continuousLinearMapAt 𝕜 (γ t))
    (alongCurve_add_apply_eq_symmL cov V A hx hγ hV)
  rw [h, map_zero, e.continuousLinearMapAt_symmL hx,
    sectionCoord_clm_eq_inCoordinates γ A hx hx] at hcoord
  convert (differentiableAt_sectionCoord γ V hV hx).hasDerivAt using 1
  simp only [add_apply, ContinuousLinearMap.flip_apply]
  rw [neg_eq_iff_add_eq_zero, hcoord]
  abel

/-- The sum of two solutions of `cov.alongCurve γ V + A V = 0` at `s`, both differentiable at `s`
into the tangent bundle, is a solution at `s`. -/
theorem alongCurve_add_add_eq_zero {γ : 𝕜 → M}
    {A : ∀ s, TangentSpace I (γ s) →L[𝕜] TangentSpace I (γ s)} {V W : ∀ s, TangentSpace I (γ s)}
    {s : 𝕜} (hV : MDifferentiableAt 𝓘(𝕜) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s)
    (hW : MDifferentiableAt 𝓘(𝕜) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s)
    (hV₀ : cov.alongCurve γ V s + A s (V s) = 0) (hW₀ : cov.alongCurve γ W s + A s (W s) = 0) :
    cov.alongCurve γ (fun r ↦ V r + W r) s + A s (V s + W s) = 0 := by
  have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)
  rw [alongCurve_add cov γ V W (differentiableAt_sectionCoord γ V hV hx)
    (differentiableAt_sectionCoord γ W hW hx), map_add]
  linear_combination (norm := module) hV₀ + hW₀

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 0]

/-- Near a parameter `t₁` where the data are regular, two solutions of `D V / dt + A V = 0` on a
preconnected set `S` agree at a parameter of `S` close to `t₁` if and only if they agree at
`t₁`. -/
private lemma eventually_eq_iff_of_alongCurve_add_eq_zero {γ : ℝ → M}
    {A : ∀ t, TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t)} {S : Set ℝ}
    (hS : IsPreconnected S) {t₁ : ℝ} (ht₁ : t₁ ∈ S) (hγ : ContMDiffAt 𝓘(ℝ) I 1 γ t₁)
    (hA : ContinuousAt (fun t ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ t) (A t)) t₁)
    {V W : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t)
    (hW : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) t)
    (hV₀ : ∀ t ∈ S, cov.alongCurve γ V t + A t (V t) = 0)
    (hW₀ : ∀ t ∈ S, cov.alongCurve γ W t + A t (W t) = 0) :
    ∀ᶠ t in 𝓝[S] t₁, (V t₁ = W t₁ ↔ V t = W t) := by
  set x := γ t₁
  set e := trivializationAt E (TangentSpace I) x
  set hcov : IsCovariantDerivativeOn E cov e.baseSet := cov.isCovariantDerivativeOn
  set P : ℝ → E →L[ℝ] E := fun t ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x (γ t) x (γ t) (A t) +
      (christoffelMap (Module.finBasis ℝ E) hcov (γ t)).flip (deriv (extChartAt I x ∘ γ) t)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  -- The coefficient `P` is continuous at `t₁`.
  have hc : ContDiffAt ℝ 1 (extChartAt I x ∘ γ) t₁ :=
    (contMDiffAt_extChartAt.comp t₁ hγ).contDiffAt
  have hΓ := cov.continuousAt_christoffelMap (Module.finBasis ℝ E) e hx
  have hP : ContinuousAt P t₁ :=
    ((continuousAt_hom_bundle (σ := RingHom.id ℝ) _).1 hA).2.add
      ((((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.continuousAt.comp
        (hΓ.comp hγ.continuousAt)) :).clm_apply (hc.continuousAt_deriv one_ne_zero))
  -- On a small interval around `t₁`, `γ` stays in the base set and `P` is bounded.
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (Filter.Eventually.and (hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx))
      (hP.norm.eventually (gt_mem_nhds (lt_add_one ‖P t₁‖))))
  set K : ℝ≥0 := ⟨‖P t₁‖ + 1, by positivity⟩
  set J := Ioo (t₁ - ε) (t₁ + ε)
  have hJ : ∀ t ∈ J, γ t ∈ e.baseSet ∧ ‖P t‖ < ‖P t₁‖ + 1 := fun t ht ↦
    hball t (by rwa [Real.ball_eq_Ioo])
  have hlip : ∀ t ∈ J, LipschitzOnWith K (⇑(-P t)) univ := fun t ht ↦
    ((-P t).lipschitzWith.weaken (by
      rw [← NNReal.coe_le_coe, coe_nnNorm, norm_neg]; exact (hJ t ht).2.le)).lipschitzOnWith
  -- The chart readings solve `v' = -P v` on `J ∩ S`.
  have hode : ∀ {U : ∀ t, TangentSpace I (γ t)},
      (∀ t ∈ S, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (U r)) t) →
      (∀ t ∈ S, cov.alongCurve γ U t + A t (U t) = 0) → ∀ t ∈ J ∩ S,
        HasDerivAt (sectionCoord ℝ (F := E) γ U x) ((-P t) (sectionCoord ℝ (F := E) γ U x t)) t :=
    fun hU hU₀ t ht ↦ hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero cov (hJ t ht.1).1
      (hU t ht.2) (hU₀ t ht.2)
  set f := sectionCoord ℝ (F := E) γ V x
  set g := sectionCoord ℝ (F := E) γ W x
  have hf := hode hV hV₀
  have hg := hode hW hW₀
  -- Two readings that agree at one parameter of `J ∩ S` agree at every other.
  have hprop : ∀ r₁ ∈ J ∩ S, ∀ r₂ ∈ J ∩ S, r₁ ≤ r₂ → (f r₁ = g r₁ ↔ f r₂ = g r₂) := by
    intro r₁ h₁ r₂ h₂ hr
    have hsub : Icc r₁ r₂ ⊆ J ∩ S :=
      subset_inter (Icc_subset_Ioo h₁.1.1 h₂.1.2) (hS.Icc_subset h₁.2 h₂.2)
    have key : ∀ c ∈ Icc r₁ r₂, f c = g c → EqOn f g (Icc r₁ r₂) := fun c hc ↦
      ODE.eqOn_Icc_of_lipschitzOnWith (v := fun t ↦ ⇑(-P t)) (s := fun _ ↦ univ)
        (fun r hr ↦ hlip r (hsub (Ioo_subset_Icc_self hr)).1) hc
        (fun r hr ↦ (hf r (hsub hr)).continuousAt.continuousWithinAt)
        (fun r hr ↦ hf r (hsub (Ioo_subset_Icc_self hr))) (fun _ _ ↦ mem_univ _)
        (fun r hr ↦ (hg r (hsub hr)).continuousAt.continuousWithinAt)
        (fun r hr ↦ hg r (hsub (Ioo_subset_Icc_self hr))) (fun _ _ ↦ mem_univ _)
    exact ⟨fun h ↦ key _ (left_mem_Icc.2 hr) h (right_mem_Icc.2 hr),
      fun h ↦ key _ (right_mem_Icc.2 hr) h (left_mem_Icc.2 hr)⟩
  -- In the base set, two fields agree exactly where their readings agree.
  have hread : ∀ t, γ t ∈ e.baseSet → (V t = W t ↔ f t = g t) := fun t ht ↦ by
    simp only [f, g, sectionCoord_apply]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have h' := congrArg (e.symmL ℝ (γ t)) h
    rwa [e.symmL_continuousLinearMapAt ht, e.symmL_continuousLinearMapAt ht] at h'
  have hJ₁ : t₁ ∈ J := ⟨by linarith, by linarith⟩
  filter_upwards [inter_mem_nhdsWithin S (Ioo_mem_nhds (by linarith) (by linarith) :
    J ∈ 𝓝 t₁)] with t ht
  have ht' : t ∈ J ∩ S := ⟨ht.2, ht.1⟩
  rw [hread t₁ hx, hread t (hJ t ht'.1).1]
  rcases le_total t₁ t with h | h
  · exact hprop t₁ ⟨hJ₁, ht₁⟩ t ht' h
  · exact (hprop t ht' t₁ ⟨hJ₁, ht₁⟩ h).symm

/-- **Uniqueness for `D V / dt + A V = 0` on a preconnected set.** Let `cov` be a continuous
covariant derivative on `TM`, `γ : ℝ → M` a curve that is `C¹` at every parameter of a
preconnected set `S`, and `A t` an endomorphism of `T_(γ t) M` for each `t`, continuous in `t` as
a map into the endomorphism bundle at every parameter of `S`. If two fields `V` and `W` along `γ`
have lifts to `TM` that are differentiable at every parameter of `S`, both solve
`D V / dt + A t (V t) = 0` at every parameter of `S`, and agree at one parameter `a ∈ S`, then
they agree at every parameter `b ∈ S`. No metric and no torsion condition is assumed.

do Carmo [doCarmo1992] shows, with parallel transport, that a parallel field along a smooth curve
on an interval is determined by its value at one parameter. This theorem differs from it by the
zero-order term `A`, by asking `γ` to be only `C¹` near `S`, and by allowing any preconnected
parameter set. -/
theorem eq_of_alongCurve_add_eq_zero {γ : ℝ → M}
    {A : ∀ t, TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t)} {S : Set ℝ}
    (hS : IsPreconnected S) (hγ : ∀ t ∈ S, ContMDiffAt 𝓘(ℝ) I 1 γ t)
    (hA : ∀ t ∈ S, ContinuousAt (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ r) (A r)) t)
    {V W : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t)
    (hW : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) t)
    (hV₀ : ∀ t ∈ S, cov.alongCurve γ V t + A t (V t) = 0)
    (hW₀ : ∀ t ∈ S, cov.alongCurve γ W t + A t (W t) = 0)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hinit : V a = W a) : V b = W b :=
  (hS.induction₂ (fun r₁ r₂ ↦ (V r₁ = W r₁ ↔ V r₂ = W r₂))
    (fun t ht ↦ eventually_eq_iff_of_alongCurve_add_eq_zero cov hS ht (hγ t ht) (hA t ht)
      hV hW hV₀ hW₀)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) ha hb).1 hinit

end CovariantDerivative

end
