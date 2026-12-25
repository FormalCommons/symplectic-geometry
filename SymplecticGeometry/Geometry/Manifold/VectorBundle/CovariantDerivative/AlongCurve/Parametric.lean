/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Transport
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Analysis.ODE.Propagator
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.ChartCoefficient
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearEquation
import SymplecticGeometry.Geometry.Manifold.VectorBundle.SectionAlongMap.Hom
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Smooth dependence on a family of curves of solutions of the equation of parallel transport

Let `c : ℝ × F → M` be a smooth family of curves `s ↦ c (s, t)` in `M`, with parameters `t` in a
finite-dimensional real normed space `F`, let `cov` be a smooth covariant derivative on `TM` and
let `A p` be endomorphisms of `T_(c p) M` that form a smooth map into the bundle of endomorphisms
of `TM`. Let `V p ∈ T_(c p) M` be such that for every `t` the field `s ↦ V (s, t)` along
`s ↦ c (s, t)` solves

`cov.alongCurve (c (·, t)) (V (·, t)) s + A (s, t) (V (s, t)) = 0`

for every `s`. This file proves that `p ↦ (c p, V p)` is smooth into the tangent bundle as soon
as `t ↦ (c (s₀, t), V (s₀, t))` is smooth for one `s₀`
(`CovariantDerivative.contMDiff_of_alongCurve_add_eq_zero`), and hence that the transport of
`CovariantDerivative.transportAlongCurve` is smooth in the curve parameter and the time
(`CovariantDerivative.contMDiff_transportAlongCurve_prod`).

The first step is local, in one chart: around each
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

The global statement needs no cover of a compact interval by charts. For fixed `t₁`, the set of
`s` at which the family is smooth at `(s, t₁)` is open and closed by the local step, applied at
one of its points or at a point of its complement, and it contains `s₀`; since `ℝ` is connected,
it is all of `ℝ`.

## Main results

* `CovariantDerivative.exists_isOpen_forall_contMDiffAt_of_alongCurve_add_eq_zero`: smoothness
  of a family of solutions in `(s, t)` at `(s, t₁)` follows, for `s` near `s₁`, from smoothness
  in `t` at `t₁` of its values at one parameter near `s₁`.
* `CovariantDerivative.contMDiff_of_alongCurve_add_eq_zero`: a family of solutions that is
  smooth in `t` at one parameter `s₀` is smooth in `(s, t)`.
* `CovariantDerivative.contMDiff_transportAlongCurve_prod`: the transport from `s₀` to `s` along
  `s ↦ c (s, t)` of a vector depending smoothly on `t` is smooth in `(s, t)`.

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

/-- **Smooth dependence of solutions on a parameter.** Let `cov` be a covariant derivative on `TM`
that is smooth on the base set of each trivialization `trivializationAt E (TangentSpace I) x`,
`c : ℝ × F → M` a smooth family of curves `s ↦ c (s, t)`, and
`A p : T_(c p) M →L[ℝ] T_(c p) M` endomorphisms that form a smooth map into the bundle of
endomorphisms of `TM`. Let `V p ∈ T_(c p) M` be such that for every `t` the field
`s ↦ V (s, t)` along `s ↦ c (s, t)` is differentiable as a map into the tangent bundle and solves
`cov.alongCurve (c (·, t)) (V (·, t)) s + A (s, t) (V (s, t)) = 0` for every `s`. If
`t ↦ (c (s₀, t), V (s₀, t))` is smooth for one `s₀`, then `p ↦ (c p, V p)` is smooth into the
tangent bundle. -/
theorem contMDiff_of_alongCurve_add_eq_zero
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
    {s₀ : ℝ}
    (hVs₀ : ContMDiff 𝓘(ℝ, F) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c (s₀, t)) (V (s₀, t)))) :
    ContMDiff 𝓘(ℝ, ℝ × F) I.tangent ∞ (fun p ↦ TotalSpace.mk' E (c p) (V p)) := by
  rintro ⟨s, t₁⟩
  -- The parameters `s` at which the family is smooth at `(s, t₁)` form a clopen set.
  let S : Set ℝ :=
    {s | ContMDiffAt 𝓘(ℝ, ℝ × F) I.tangent ∞ (fun p ↦ TotalSpace.mk' E (c p) (V p)) (s, t₁)}
  have hloc (s : ℝ) := exists_isOpen_forall_contMDiffAt_of_alongCurve_add_eq_zero cov hcov hc hA
    hV hV₀ s t₁
  have hslice {s' : ℝ} (h : s' ∈ S) :
      ContMDiffAt 𝓘(ℝ, F) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c (s', t)) (V (s', t))) t₁ :=
    h.comp t₁ ((contDiff_const.prodMk contDiff_id).contMDiff t₁)
  have hopen : IsOpen S := isOpen_iff_forall_mem_open.2 fun s hs ↦ by
    obtain ⟨J, hJ, hsJ, h⟩ := hloc s
    exact ⟨J, fun s' hs' ↦ h s hsJ (hslice hs) s' hs', hJ, hsJ⟩
  have hclosed : IsClosed S := isOpen_compl_iff.1 <| isOpen_iff_forall_mem_open.2 fun s hs ↦ by
    obtain ⟨J, hJ, hsJ, h⟩ := hloc s
    exact ⟨J, fun s' hs' hs'S ↦ hs (h s' hs' (hslice hs'S) s hsJ), hJ, hsJ⟩
  have hs₀ : s₀ ∈ S := by
    obtain ⟨J, -, hs₀J, h⟩ := hloc s₀
    exact h s₀ hs₀J (hVs₀ t₁) s₀ hs₀J
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s₀, hs₀⟩) s

/-- **Smooth dependence of transport on a family of curves.** Let `cov` be a smooth covariant
derivative on `TM`, `c : ℝ × F → M` a smooth family of curves `s ↦ c (s, t)`, and
`A p : T_(c p) M →L[ℝ] T_(c p) M` endomorphisms that form a smooth map into the bundle of
endomorphisms of `TM`. Let `V₀ t ∈ T_(c (s₀, t)) M` be such that `t ↦ (c (s₀, t), V₀ t)` is
smooth into the tangent bundle. Then the transport of `V₀ t` from `s₀` to `s` along
`s ↦ c (s, t)`, for the equation `cov.alongCurve (c (·, t)) V + A (·, t) V = 0`, is smooth in
`(s, t)` as a map into the tangent bundle. For `A = 0` this is the smooth dependence of parallel
transport on the family of curves. -/
theorem contMDiff_transportAlongCurve_prod [T2Space M] [ContMDiffCovariantDerivative cov ∞]
    {c : ℝ × F → M} (hc : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ c)
    {A : ∀ p, TangentSpace I (c p) →L[ℝ] TangentSpace I (c p)}
    (hA : ContMDiff 𝓘(ℝ, ℝ × F) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (c p) (A p)))
    (s₀ : ℝ) {V₀ : ∀ t, TangentSpace I (c (s₀, t))}
    (hV₀ : ContMDiff 𝓘(ℝ, F) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c (s₀, t)) (V₀ t))) :
    ContMDiff 𝓘(ℝ, ℝ × F) I.tangent ∞ (fun p ↦ TotalSpace.mk' E (c p)
      (cov.transportAlongCurve (γ := fun s ↦ c (s, p.2)) (A := fun s ↦ A (s, p.2))
        (hc.comp (contDiff_id.prodMk contDiff_const).contMDiff)
        (hA.comp (contDiff_id.prodMk contDiff_const).contMDiff) s₀ p.1 (V₀ p.2))) := by
  have hγ (t : F) : ContMDiff 𝓘(ℝ) I ∞ fun s ↦ c (s, t) :=
    hc.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hAt (t : F) : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (c (s, t)) (A (s, t))) :=
    hA.comp (contDiff_id.prodMk contDiff_const).contMDiff
  refine contMDiff_of_alongCurve_add_eq_zero cov (fun x ↦
    contMDiffCovariantDerivativeOn_of_isOpen cov
      (trivializationAt E (TangentSpace I) x).open_baseSet) hc hA
    (V := fun p ↦ cov.transportAlongCurve (hγ p.2) (hAt p.2) s₀ p.1 (V₀ p.2))
    (fun s t ↦ (contMDiff_transportAlongCurve cov (hγ t) (hAt t) s₀ (V₀ t) s).mdifferentiableAt
      (by simp))
    (fun s t ↦ alongCurve_transportAlongCurve_add_eq_zero cov (hγ t) (hAt t) s₀ (V₀ t) s)
    (s₀ := s₀) ?_
  simpa only [transportAlongCurve_apply_self] using hV₀

end CovariantDerivative

end
