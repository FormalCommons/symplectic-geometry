/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Analysis.ODE.Propagator
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.ChartCoefficient
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearEquation
import SymplecticGeometry.Geometry.Manifold.VectorBundle.SectionAlongMap.Hom
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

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
smooth jointly in `(s, t)` on the preimage of the base set
(`CovariantDerivative.contDiffOn_neg_sectionCoord_add_christoffelMap_flip_fderiv`,
`AlongCurve/ChartCoefficient.lean`), and agrees near `(s₁, t₁)` with a globally smooth
coefficient (Tau Ceti's `ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional`), as in
the proof of `CovariantDerivative.exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero`
(`AlongCurve/LocalSolution.lean`) for one curve. On a box `J × W` where the two agree, the reading
solves a linear equation with a smooth coefficient, so smoothness in `t` at one time spreads to
joint smoothness by `SymplecticGeometry.contDiffAt_of_hasDerivAt_clm_apply`
(`Analysis/ODE/Propagator.lean`).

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
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Smoothness in a parameter spreads along the curves, in one chart.** Let `cov` be a
covariant derivative on `TM` that is smooth on the base set of each trivialization
`trivializationAt E (TangentSpace I) x`, `c : ℝ × F → M` a smooth family of curves
`s ↦ c (s, t)`, and `A p : T_(c p) M →L[ℝ] T_(c p) M` endomorphisms that form a smooth map into
the bundle of endomorphisms of `TM`. Let `V p ∈ T_(c p) M` be such that for every `t` the field
`s ↦ V (s, t)` along `s ↦ c (s, t)` is differentiable as a map into the tangent bundle and
solves `cov.alongCurve (c (·, t)) (V (·, t)) s + A (s, t) (V (s, t)) = 0` for every `s`.
Then every `(s₁, t₁)` has an open neighbourhood `J` of `s₁` in `ℝ` such that, if
`t ↦ (c (s', t), V (s', t))` is smooth at `t₁` for some `s' ∈ J`, the map `p ↦ (c p, V p)` into
the tangent bundle is smooth at `(s, t₁)` for every `s ∈ J`. -/
theorem exists_isOpen_forall_contMDiffAt_of_alongCurve_add_eq_zero
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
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
  -- The reading of `V` in the trivialization at `x`, and the coefficient of its equation.
  set y : ℝ × F → E := sectionCoord ℝ (F := E) c V x
  set Q : ℝ × F → E →L[ℝ] E := fun p ↦ -(sectionCoord ℝ (F := E →L[ℝ] E)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) c A x p +
    (christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
      (c p)).flip (fderiv ℝ (extChartAt I x ∘ c) p (1, 0)))
  have hQ : ContDiffOn ℝ ∞ Q O :=
    contDiffOn_neg_sectionCoord_add_christoffelMap_flip_fderiv cov (hcov x) hc hA (1, 0)
  -- The derivative in `s` of the chart reading of `c (·, t)` is its partial derivative.
  have hderiv (s : ℝ) (t : F) (h : (s, t) ∈ O) :
      deriv (extChartAt I x ∘ fun r ↦ c (r, t)) s =
        fderiv ℝ (extChartAt I x ∘ c) (s, t) (1, 0) := by
    have hd : DifferentiableAt ℝ (extChartAt I x ∘ c) (s, t) :=
      ((contMDiffAt_extChartAt' (by
        rw [← TangentBundle.trivializationAt_baseSet (I := I)]; exact h)).comp _
          (hc _)).contDiffAt.differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun r ↦ (r, t)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv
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
  -- On the box, the reading solves `y' = g y`, so it is smooth at `(s, t₁)`.
  have hyC : ContDiffAt ℝ ∞ y (s, t₁) :=
    SymplecticGeometry.contDiffAt_of_hasDerivAt_clm_apply hg Metric.isOpen_ball
      (convex_ball s₁ ε) hW (fun r hr t ht ↦ by
        have hrt := hbox (mk_mem_prod hr ht)
        rw [show g (r, t) = Q (r, t) from hrt.1]
        exact hy r t hrt.2) hs' ht₁W hy' hs
  exact contMDiffWithinAt_univ.1 ((contMDiffWithinAt_sectionCoord_iff (s := univ) c V
    (hc _).contMDiffWithinAt (hbox (mk_mem_prod hs ht₁W)).2).1
      (contMDiffAt_iff_contDiffAt.2 hyC).contMDiffWithinAt)

end CovariantDerivative

end
