/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Analysis.ODE.Propagator
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearEquation
import SymplecticGeometry.Geometry.Manifold.VectorBundle.SectionAlongMap.Hom
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-!
# Solutions of the equation of parallel transport for a family of curves, in one chart

Let `c : ℝ × F → M` be a smooth family of curves `s ↦ c (s, t)` in `M`, with parameters `t` in a
finite-dimensional real normed space `F`, let `cov` be a smooth covariant derivative on `TM` and
let `A p` be endomorphisms of `T_(c p) M` that form a smooth map into the bundle of endomorphisms
of `TM`. Let `V p ∈ T_(c p) M` be such that for every `t` the field `s ↦ V (s, t)` along
`s ↦ c (s, t)` solves

`cov.alongCurve (c (·, t)) (V (·, t)) s + A (s, t) (V (s, t)) = 0`

for every `s`. This file proves a local form of smooth dependence on the parameter: around each
`(s₁, t₁)` there is an open set `J ∋ s₁` such that if `t ↦ (c (s', t), V (s', t))` is smooth at
`t₁` for one `s' ∈ J`, then `p ↦ (c p, V p)` is smooth at `(s, t₁)` for every `s ∈ J`
(`CovariantDerivative.exists_isOpen_forall_contMDiffAt_of_alongCurve_add_eq_zero`).

The proof reads the equation in the trivialization of `TM` at `c (s₁, t₁)`, by
`CovariantDerivative.hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero`
(`AlongCurve/LinearEquation.lean`): there the reading of `V (·, t)` solves `y' = Q (s, t) y`,
where `-Q (s, t)` is the reading of `A (s, t)` plus the Christoffel map of `cov` at `c (s, t)`
applied to the partial derivative in `s` of the chart reading of `c`. The coefficient `Q` is
smooth jointly in `(s, t)` near `(s₁, t₁)` and agrees there with a globally smooth coefficient
(Tau Ceti's `ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional`), as in the proof of
`CovariantDerivative.exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero`
(`AlongCurve/LocalSolution.lean`) for one curve. On a box `J × W` where the two agree, the reading
at `(s, t)` is the propagator from `s'` to `s` applied to the reading at `(s', t)`
(`TauCeti.eq_propagator_apply_of_hasDerivAt`), and the propagator is smooth in the parameter and
both times (`SymplecticGeometry.contDiff_parametric_propagator`).

## Main results

* `CovariantDerivative.exists_isOpen_forall_contMDiffAt_of_alongCurve_add_eq_zero`: smoothness
  of a family of solutions in `(s, t)` at `(s, t₁)` follows, for `s` near `s₁`, from smoothness
  in `t` at `t₁` of its values at one parameter near `s₁`.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Bundle Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Smoothness in a parameter spreads along the curves, in one chart.** Let `cov` be a smooth
covariant derivative on `TM`, `c : ℝ × F → M` a smooth family of curves `s ↦ c (s, t)`, and
`A p : T_(c p) M →L[ℝ] T_(c p) M` endomorphisms that form a smooth map into the bundle of
endomorphisms of `TM`. Let `V p ∈ T_(c p) M` be such that for every `t` the field
`s ↦ V (s, t)` along `s ↦ c (s, t)` is differentiable as a map into the tangent bundle and
solves `cov.alongCurve (c (·, t)) (V (·, t)) s + A (s, t) (V (s, t)) = 0` for every `s`.
Then every `(s₁, t₁)` has an open neighbourhood `J` of `s₁` in `ℝ` such that, if
`t ↦ (c (s', t), V (s', t))` is smooth at `t₁` for some `s' ∈ J`, the map `p ↦ (c p, V p)` into
the tangent bundle is smooth at `(s, t₁)` for every `s ∈ J`. -/
theorem exists_isOpen_forall_contMDiffAt_of_alongCurve_add_eq_zero
    [ContMDiffCovariantDerivative cov ∞]
    {c : ℝ × F → M} (hc : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ c)
    {A : ∀ p, TangentSpace I (c p) →L[ℝ] TangentSpace I (c p)}
    (hA : ContMDiff 𝓘(ℝ, ℝ × F) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (c p) (A p)))
    {V : ∀ p, TangentSpace I (c p)}
    (hV : ∀ s t, MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (c (r, t)) (V (r, t))) s)
    (hV₀ : ∀ s t,
      cov.alongCurve (fun r ↦ c (r, t)) (fun r ↦ V (r, t)) s + A (s, t) (V (s, t)) = 0)
    (s₁ : ℝ) (t₁ : F) :
    ∃ J : Set ℝ, IsOpen J ∧ s₁ ∈ J ∧ ∀ s' ∈ J,
      ContMDiffAt 𝓘(ℝ, F) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c (s', t)) (V (s', t))) t₁ →
      ∀ s ∈ J, ContMDiffAt 𝓘(ℝ, ℝ × F) I.tangent ∞ (fun p ↦ TotalSpace.mk' E (c p) (V p))
        (s, t₁) := by
  let x := c (s₁, t₁)
  set e := trivializationAt E (TangentSpace I) x
  set O := c ⁻¹' e.baseSet
  have hO : IsOpen O := e.open_baseSet.preimage hc.continuous
  have hp₁ : (s₁, t₁) ∈ O := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  -- The reading of `V` in the trivialization at `x`.
  set y : ℝ × F → E := sectionCoord ℝ (F := E) c V x
  -- The chart reading of `c` and its partial derivative in `s`.
  set u : ℝ × F → E := extChartAt I x ∘ c
  have hu : ContDiffOn ℝ ∞ u O := fun p hp ↦
    ((contMDiffAt_extChartAt' (by
      rw [← TangentBundle.trivializationAt_baseSet (I := I)]; exact hp)).comp p
        (hc p)).contDiffAt.contDiffWithinAt
  set u' : ℝ × F → E := fun p ↦ fderiv ℝ u p (1, 0)
  have hu' : ContDiffOn ℝ ∞ u' O :=
    (hu.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
  have hderiv (s : ℝ) (t : F) (h : (s, t) ∈ O) :
      deriv (extChartAt I x ∘ fun r ↦ c (r, t)) s = u' (s, t) := by
    have hd : HasFDerivAt u (fderiv ℝ u (s, t)) (s, t) :=
      (((hu _ h).differentiableWithinAt (by simp)).differentiableAt
        (hO.mem_nhds h)).hasFDerivAt
    exact (hd.comp_hasDerivAt (f := fun r ↦ (r, t)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv
  -- The Christoffel term and the reading of `A`.
  set Γ := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
  have hΓ : ContDiffOn ℝ ∞ (fun p ↦ Γ (c p)) O := by
    have := contMDiffCovariantDerivativeOn_of_isOpen cov e.open_baseSet (n := ∞)
    have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
      .of_le (n := ∞) (by simp)
    have h := contMDiffOn_christoffelMap (n := ∞) (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet))
    exact contMDiffOn_iff_contDiffOn.1 (h.comp hc.contMDiffOn fun p hp ↦ hp)
  set Â : ℝ × F → E →L[ℝ] E := sectionCoord ℝ (F := E →L[ℝ] E)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) c A x
  have hÂ : ContDiffOn ℝ ∞ Â O := fun p hp ↦
    (contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffWithinAt_sectionCoord_iff
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) c A (hc p).contMDiffWithinAt
        (by simp only [hom_trivializationAt_baseSet]; exact ⟨hp, hp⟩)).2
          (hA p).contMDiffWithinAt)).mono (subset_univ _)
  -- The coefficient of the equation in the chart.
  set Q : ℝ × F → E →L[ℝ] E := fun p ↦ -(Â p + (Γ (c p)).flip (u' p))
  have hQ : ContDiffOn ℝ ∞ Q O :=
    (hÂ.add (((ContinuousLinearMap.flipₗᵢ ℝ E E E).contDiff.comp_contDiffOn hΓ).clm_apply
      hu')).neg
  have hy (s : ℝ) (t : F) (h : (s, t) ∈ O) :
      HasDerivAt (fun r ↦ y (r, t)) (Q (s, t) (y (s, t))) s := by
    have hcoord : sectionCoord ℝ (F := E) (fun r ↦ c (r, t)) (fun r ↦ V (r, t)) x =
        fun r ↦ y (r, t) :=
      sectionCoord_comp c V (fun r ↦ (r, t)) x
    have := hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero cov (A := fun r ↦ A (r, t)) h
      (hV s t) (hV₀ s t)
    rwa [hderiv s t h, ← sectionCoord_clm_eq_inCoordinates c A h h, hcoord] at this
  -- A globally smooth coefficient that agrees with `Q` near `(s₁, t₁)`, and a box where they
  -- agree.
  obtain ⟨g, hg, -, hgQ⟩ :=
    hQ.exists_contDiff_eventuallyEq_of_finiteDimensional (hO.mem_nhds hp₁)
  obtain ⟨J₀, W, hJ₀, hs₁J₀, hW, ht₁W, hJW⟩ :=
    mem_nhds_prod_iff'.1 (inter_mem hgQ (hO.mem_nhds hp₁))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ₀ s₁ hs₁J₀
  have hbox : Metric.ball s₁ ε ×ˢ W ⊆ {p | g p = Q p} ∩ O :=
    (prod_mono hball subset_rfl).trans hJW
  refine ⟨Metric.ball s₁ ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
    fun s' hs' hsm s hs ↦ ?_⟩
  -- On the box, the reading at `(r, t)` is the propagator from `s'` to `r` applied to the
  -- reading at `(s', t)`.
  have hprop : ∀ p ∈ Metric.ball s₁ ε ×ˢ W,
      y p = TauCeti.propagator (fun r ↦ g (r, p.2)) p.1 s' (y (s', p.2)) := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    have hsub : uIcc s' r ⊆ Metric.ball s₁ ε := (convex_ball s₁ ε).ordConnected.uIcc_subset hs' hr
    refine TauCeti.eq_propagator_apply_of_hasDerivAt (P := fun q ↦ g (q, t))
      (x := fun q ↦ y (q, t))
      (hg.continuous.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
      left_mem_uIcc right_mem_uIcc (fun q hq ↦ ?_)
    have hqt := hbox (mk_mem_prod (hsub (by rwa [Icc_min_max] at hq)) ht)
    have hgq : g (q, t) = Q (q, t) := hqt.1
    rw [hgq]
    exact hy q t hqt.2
  -- The reading at `(s', ·)` is smooth at `t₁`.
  have hy' : ContDiffAt ℝ ∞ (fun t ↦ y (s', t)) t₁ := by
    have hcoord : sectionCoord ℝ (F := E) (fun t ↦ c (s', t)) (fun t ↦ V (s', t)) x =
        fun t ↦ y (s', t) :=
      sectionCoord_comp c V (fun t ↦ (s', t)) x
    have h := (contMDiffWithinAt_sectionCoord_iff (s := univ) (fun t ↦ c (s', t))
      (fun t ↦ V (s', t))
      (hc.comp (contDiff_const.prodMk contDiff_id).contMDiff t₁).contMDiffWithinAt
      (hbox (mk_mem_prod hs' ht₁W)).2).2 hsm.contMDiffWithinAt
    rw [hcoord, contMDiffWithinAt_univ] at h
    exact contMDiffAt_iff_contDiffAt.1 h
  have hF : ContDiffAt ℝ ∞
      (fun p : ℝ × F ↦ TauCeti.propagator (fun r ↦ g (r, p.2)) p.1 s' (y (s', p.2))) (s, t₁) := by
    have h := SymplecticGeometry.contDiff_parametric_propagator (g := fun t r ↦ g (r, t))
      (hg.comp (contDiff_snd.prodMk contDiff_fst))
    exact (h.comp (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))).contDiffAt.clm_apply
      (hy'.comp (f := Prod.snd) (s, t₁) contDiffAt_snd)
  have hyC : ContDiffAt ℝ ∞ y (s, t₁) :=
    hF.congr_of_eventuallyEq (eventually_of_mem
      ((Metric.isOpen_ball.prod hW).mem_nhds ⟨hs, ht₁W⟩) hprop)
  exact contMDiffWithinAt_univ.1 ((contMDiffWithinAt_sectionCoord_iff (s := univ) c V
    (hc _).contMDiffWithinAt (hbox (mk_mem_prod hs ht₁W)).2).1
      (contMDiffAt_iff_contDiffAt.2 hyC).contMDiffWithinAt)

end CovariantDerivative

end
