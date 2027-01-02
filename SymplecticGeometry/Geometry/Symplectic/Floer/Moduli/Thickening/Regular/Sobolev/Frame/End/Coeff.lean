/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.HalfCylinder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Unitary
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.CovariantLinearization.ThroughMap
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.TorsionFree
import SymplecticGeometry.Geometry.Symplectic.Floer.CovariantLinearization.Germ
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Ends
import SymplecticGeometry.Analysis.Sobolev.JetOperator

/-!
# The coefficient field of a cylinder frame near an end, through the chart reading

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`. Near an end of the cylinder, read in a periodic family of charts `κ` along the orbit of that
end, `x.cylinderMap i (s, t) = κ (t, v (s, t))`. Suppose that the frame there is
`Φ (s, t) = G (t, v (s, t))` for a map `G` on `ℝ × F` that is invertible, smooth into the tangent
bundle over `κ` on each vector and of period one in `t` on `univ ×ˢ ball 0 ρ'`. This file shows
that the coefficient field `Φ.frameCoeff` is then, near that end, `Θ (t, v (s, t), Dv (s, t))` for
a map `Θ` that is smooth on `(univ ×ˢ ball 0 ρ') ×ˢ univ` and of period one in `t`. This is the
form in which bounds on the derivatives of `v` become bounds on those of the coefficient field.

## Main results

* `CylinderFrame.frameCoeffOf_eq_firstOrderJetCoeff_floerFrameCoeffAlong`: at a point where the
  Floer data of the flow line are those of a vertex, the frozen term vanishes, and the map and
  the frame are read through `κ`, `G` and `v` near the point, the coefficient field is Tau Ceti's
  `TauCeti.firstOrderJetCoeff` for `∂ₛ + i ∂ₜ` and the coefficient
  `TauCeti.SmoothTwoForm.floerFrameCoeffAlong` at `((t, v (s, t)), Dv (s, t))`.
* `CylinderFrame.exists_frameCoeffOf_eq_of_eventually`: the same along a filter of times, with
  `Θ` smooth and periodic.
* `CylinderFrame.eventually_forall_loopChart_atTop` and
  `CylinderFrame.eventually_forall_loopChart_atBot`: the hypotheses of the previous result
  at the two ends, from chart data in the sense of `IsLoopChartAtTop` and `IsLoopChartAtBot`.
* `CylinderFrame.exists_frameCoeff_eq_atTop`, `CylinderFrame.exists_frameCoeff_eq_atBot`: the
  coefficient field at the two ends, for such chart data.
* `CylinderFrame.exists_frameCoeff_eq_atTop_of_eq_cylinderUnitaryNormalization` and
  `CylinderFrame.exists_frameCoeff_eq_atBot_of_eq_cylinderUnitaryNormalization`:
  the same for the unitary normalization `x.cylinderUnitaryNormalization i e Φ₀` of a frame
  `Φ₀ (s, t) = G (t, v (s, t))` as `exists_complexFrame_eventually_eq_apply_loopChart`
  (`Sobolev/Frame/End/Basic.lean`) gives it, the frame of `nonempty_cylinderFrame`.

## Proof

Far enough along the end, `CylinderFrame.zeroOrderCoeff_eq_floerFrameCoeff_of_eq`
(`Frame/Limit/Ends.lean`) removes the frozen term and replaces the data of the flow line by those
of the vertex, which depend on `t` only; the facts it needs hold there by
`PreTrajectory.eventually_J_curve_eq_atTop`,
`PreTrajectory.eventually_flowLineHamiltonian_eq_atTop` and
`ThickenedTrajectory.eventually_cylinderFrozenDeriv_eq_zero_atTop`. Tau Ceti's coefficient
depends only on the germs of the map and the frame
(`TauCeti.SmoothTwoForm.floerFrameCoeff_eq_of_eventuallyEq`), so the map and the frame may be
replaced by `z ↦ κ (z.2, v z)` and `z ↦ G (z.2, v z)`, and
`TauCeti.SmoothTwoForm.floerFrameCoeff_eq_floerFrameCoeffAlong` reads the coefficient through
`v`. Its smoothness is `TauCeti.SmoothTwoForm.contDiffOn_floerFrameCoeffAlong`, and its period
`TauCeti.SmoothTwoForm.floerFrameCoeffAlong_add_of_forall_eq` with `τ = (1, 0)`. For the unitary
normalization, `Ĝ (t, y)`, the normalization of `G (t, y)` at `κ (t, y)` for the structure of the
vertex, has the properties asked of `G`, as in the proof of
`exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization` (`Frame/End/Limit.lean`).

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator
  of a Floer cylinder near its ends).
-/

public section

open CovariantDerivative Filter Set TauCeti Topology
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} {i : Fin (x.domain.length + 1)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F)
variable (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))

/-- **The coefficient field at a point, read through a chart.** Let `(s, t)` be a point where the
structure along the flow line is that of a vertex `k`, the Hamiltonian along it is
`-σ.vertexH k`, and the covariant derivative of the frozen perturbation field vanishes. Let `v`
be differentiable at `(s, t)`, `G (t, v (s, t))` invertible, each `p ↦ (κ p, G p a)`
differentiable at `(t, v (s, t))` as a map into the tangent bundle, and near `(s, t)` let
`x.cylinderMap i z = κ (z.2, v z)` and `Φ z = G (z.2, v z)`. Then the coefficient field of `Φ`
for `cov` at `(s, t)` is Tau Ceti's `TauCeti.firstOrderJetCoeff` for `∂ₛ + i ∂ₜ` and the
coefficient `TauCeti.SmoothTwoForm.floerFrameCoeffAlong` for the data of the vertex, at the point
`(t, v (s, t))` and the derivative of `v` at `(s, t)`. -/
theorem frameCoeffOf_eq_firstOrderJetCoeff_floerFrameCoeffAlong [FiniteDimensional ℂ F]
    {k : Fin (n + 1)} {κ : ℝ × F → M} {v : ℝ × ℝ → F} {G : ℝ × F → F →L[ℝ] E} {s t : ℝ}
    (hJ : σ.J ((x.flowLine i).curve s) = σ.vertexJ k)
    (hH : σ.flowLineHamiltonian (x.flowLine i) (s, t) = -σ.vertexH k t)
    (hZ : x.cylinderFrozenDeriv i (s, t) cov = 0) (hv : DifferentiableAt ℝ v (s, t))
    (hGi : (G (t, v (s, t))).IsInvertible)
    (hG : ∀ a, MDifferentiableAt 𝓘(ℝ, ℝ × F) I.tangent
      (fun p ↦ (⟨κ p, G p a⟩ : TangentBundle I M)) (t, v (s, t)))
    (hl : ∀ᶠ z in 𝓝 (s, t), x.cylinderMap i z = κ (z.2, v z) ∧ Φ z = G (z.2, v z)) :
    Φ.frameCoeffOf cov (s, t) =
      firstOrderJetCoeff (Complex.I • ContinuousLinearMap.id ℝ F)
        (ω.floerFrameCoeffAlong cov (fun _ y ↦ (σ.vertexJ k).toEndomorphism y) (fun _ _ ↦ 0)
          (fun t ↦ -σ.vertexH k t) κ G ((t, v (s, t)), fderiv ℝ v (s, t))) := by
  rw [frameCoeffOf_def, Φ.zeroOrderCoeff_eq_floerFrameCoeff_of_eq cov hJ hH hZ]
  congr 1
  refine (SmoothTwoForm.floerFrameCoeff_eq_of_eventuallyEq ω cov _ _ _
    (u' := fun z ↦ κ (z.2, v z)) (Φ' := fun z ↦ G (z.2, v z))
    (hl.mono fun _ hz ↦ hz.1) (hl.mono fun _ hz ↦ heq_of_eq hz.2)).trans ?_
  exact ω.floerFrameCoeff_eq_floerFrameCoeffAlong cov (fun _ y ↦ (σ.vertexJ k).toEndomorphism y)
    (fun _ _ ↦ 0) (fun t ↦ -σ.vertexH k t) κ G (z := (s, t)) hv hGi hG

/-- **The coefficient field along a filter of times, as a function of the chart reading.** Let
`G : ℝ × F → (F →L[ℝ] E)` be invertible and smooth into the tangent bundle over `κ` on each
vector on `univ ×ˢ ball 0 ρ'`, and `κ` and `G` of period one in `t`. Suppose that for `s` far
out along `l` and every `t`, the Floer data of the flow line at `(s, t)` are those of the vertex
`k`, the frozen term vanishes, `v` is differentiable at `(s, t)` with `‖v (s, t)‖ < ρ'`, and near
`(s, t)`, `x.cylinderMap i z = κ (z.2, v z)` and `Φ z = G (z.2, v z)`. Then for a smooth
connection `cov` there is `Θ`, smooth on `(univ ×ˢ ball 0 ρ') ×ˢ univ` and of period one in `t`,
with `Φ.frameCoeffOf cov (s, t) = Θ ((t, v (s, t)), Dv (s, t))` for `s` far out along `l`. -/
theorem exists_frameCoeffOf_eq_of_eventually [FiniteDimensional ℂ F]
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] {l : Filter ℝ} {k : Fin (n + 1)}
    {κ : ℝ × F → M} (hκper : ∀ t y, κ (t + 1, y) = κ (t, y)) {v : ℝ × ℝ → F} {ρ' : ℝ}
    {G : ℝ × F → F →L[ℝ] E} (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ'))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hl : ∀ᶠ s in l, ∀ t, σ.J ((x.flowLine i).curve s) = σ.vertexJ k ∧
      σ.flowLineHamiltonian (x.flowLine i) (s, t) = -σ.vertexH k t ∧
      x.cylinderFrozenDeriv i (s, t) cov = 0 ∧ DifferentiableAt ℝ v (s, t) ∧ ‖v (s, t)‖ < ρ' ∧
      ∀ᶠ z in 𝓝 (s, t), x.cylinderMap i z = κ (z.2, v z) ∧ Φ z = G (z.2, v z)) :
    ∃ Θ : (ℝ × F) × (ℝ × ℝ →L[ℝ] F) → F × F × F →L[ℝ] F,
      ContDiffOn ℝ (⊤ : ℕ∞) Θ ((univ ×ˢ Metric.ball (0 : F) ρ') ×ˢ univ) ∧
      (∀ t y L, Θ ((t + 1, y), L) = Θ ((t, y), L)) ∧
      ∀ᶠ s in l, ∀ t, ‖v (s, t)‖ < ρ' ∧
        Φ.frameCoeffOf cov (s, t) = Θ ((t, v (s, t)), fderiv ℝ v (s, t)) := by
  have := Φ.finiteDimensional
  have hO : IsOpen (univ ×ˢ Metric.ball (0 : F) ρ' : Set (ℝ × F)) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hk : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  refine ⟨fun q ↦ firstOrderJetCoeff (Complex.I • ContinuousLinearMap.id ℝ F)
    (ω.floerFrameCoeffAlong cov (fun _ y ↦ (σ.vertexJ k).toEndomorphism y) (fun _ _ ↦ 0)
      (fun t ↦ -σ.vertexH k t) κ G q), ?_, fun t y L ↦ ?_, ?_⟩
  · refine (contDiff_firstOrderJetCoeff (A := fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ F)
      contDiff_const contDiff_id).comp_contDiffOn ?_
    exact ω.contDiffOn_floerFrameCoeffAlong cov hO hGinv
      (((σ.vertexJ k).toEndomorphism.contMDiff.comp contMDiff_snd).of_le hk)
      (((ω.contMDiff_hamiltonianVectorField_const 0).comp contMDiff_snd).of_le hk)
      ((σ.contMDiff_hamiltonianVectorField_neg_vertexH k).of_le hk) fun w ↦ (hGsm w).of_le hk
  · have hper := ω.floerFrameCoeffAlong_add_of_forall_eq cov (τ := ((1, 0) : ℝ × F))
      (J' := fun _ y ↦ (σ.vertexJ k).toEndomorphism y) (K's := fun _ _ ↦ 0)
      (K' := fun t ↦ -σ.vertexH k t) (κ := κ) (G := G) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun t ↦ by simp only [σ.periodic_vertexH k t])
      (fun ⟨t, y⟩ a ↦ by
        simp only [Prod.mk_add_mk, add_zero, Bundle.TotalSpace.mk.injEq, hκper, true_and]
        rw [hGper]
        exact HEq.rfl) ((t, y), L)
    simp only [Prod.mk_add_mk, add_zero] at hper
    simp only [hper]
  · filter_upwards [hl] with s hs t
    obtain ⟨hJ, hH, hZ, hv, hρ, hz⟩ := hs t
    have hp : ((t, v (s, t)) : ℝ × F) ∈ univ ×ˢ Metric.ball (0 : F) ρ' :=
      ⟨mem_univ _, mem_ball_zero_iff.2 hρ⟩
    refine ⟨hρ, Φ.frameCoeffOf_eq_firstOrderJetCoeff_floerFrameCoeffAlong cov hJ hH hZ hv
      (hGinv _ hp) (fun a ↦ ?_) hz⟩
    exact ((hGsm a).contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)

/-- The eventual hypotheses of `exists_frameCoeffOf_eq_of_eventually` at `+∞`, from chart data
and the form `Φ (s, t) = G (t, v (s, t))` of the frame for `s ≥ S`. -/
theorem eventually_forall_loopChart_atTop [FiniteDimensional ℂ F] {ρ : ℝ} {ψ : ℝ → F →L[ℝ] E}
    {κ : ℝ × F → M}
    {a : ℝ} {v : ℝ × ℝ → F}
    (h : IsLoopChartAtTop ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val
      (x.cylinderMap i) ρ ψ κ a v) {S ρ' : ℝ} {G : ℝ × F → F →L[ℝ] E}
    (hΦ : ∀ s ≥ S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ (s, t) = G (t, v (s, t))) :
    ∀ᶠ s in atTop, ∀ t, σ.J ((x.flowLine i).curve s) = σ.vertexJ (x.orbit i.succ).1 ∧
      σ.flowLineHamiltonian (x.flowLine i) (s, t) = -σ.vertexH (x.orbit i.succ).1 t ∧
      x.cylinderFrozenDeriv i (s, t) cov = 0 ∧ DifferentiableAt ℝ v (s, t) ∧ ‖v (s, t)‖ < ρ' ∧
      ∀ᶠ z in 𝓝 (s, t), x.cylinderMap i z = κ (z.2, v z) ∧ Φ z = G (z.2, v z) := by
  have hv : DifferentiableOn ℝ v (Ioi a ×ˢ univ) := h.contDiffOn.differentiableOn (by simp)
  filter_upwards [x.eventually_J_curve_eq_atTop i, x.eventually_flowLineHamiltonian_eq_atTop i,
    x.eventually_cylinderFrozenDeriv_eq_zero_atTop i cov, eventually_gt_atTop (max a S)]
    with s hJ hH hZ hs t
  have has : a < s ∧ S < s := max_lt_iff.1 hs
  refine ⟨hJ, hH t, hZ t, hv.differentiableAt (prod_mem_nhds (Ioi_mem_nhds has.1) univ_mem),
    (hΦ s has.2.le t).1, ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
    (show max a S < ((s, t) : ℝ × ℝ).1 from hs)] with ⟨s', t'⟩ hs'
  have has' : a < s' ∧ S < s' := max_lt_iff.1 hs'
  exact ⟨h.apply_eq s' has'.1 t', (hΦ s' has'.2.le t').2⟩

/-- The eventual hypotheses of `exists_frameCoeffOf_eq_of_eventually` at `-∞`, from chart data
and the form `Φ (s, t) = G (t, v (s, t))` of the frame for `s ≤ -S`. -/
theorem eventually_forall_loopChart_atBot [FiniteDimensional ℂ F] {ρ : ℝ} {ψ : ℝ → F →L[ℝ] E}
    {κ : ℝ × F → M}
    {a : ℝ} {v : ℝ × ℝ → F}
    (h : IsLoopChartAtBot ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val
      (x.cylinderMap i) ρ ψ κ a v) {S ρ' : ℝ} {G : ℝ × F → F →L[ℝ] E}
    (hΦ : ∀ s ≤ -S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ (s, t) = G (t, v (s, t))) :
    ∀ᶠ s in atBot, ∀ t, σ.J ((x.flowLine i).curve s) = σ.vertexJ (x.orbit i.castSucc).1 ∧
      σ.flowLineHamiltonian (x.flowLine i) (s, t) = -σ.vertexH (x.orbit i.castSucc).1 t ∧
      x.cylinderFrozenDeriv i (s, t) cov = 0 ∧ DifferentiableAt ℝ v (s, t) ∧ ‖v (s, t)‖ < ρ' ∧
      ∀ᶠ z in 𝓝 (s, t), x.cylinderMap i z = κ (z.2, v z) ∧ Φ z = G (z.2, v z) := by
  have hv : DifferentiableOn ℝ v (Iio a ×ˢ univ) := h.contDiffOn.differentiableOn (by simp)
  filter_upwards [x.eventually_J_curve_eq_atBot i, x.eventually_flowLineHamiltonian_eq_atBot i,
    x.eventually_cylinderFrozenDeriv_eq_zero_atBot i cov, eventually_lt_atBot (min a (-S))]
    with s hJ hH hZ hs t
  have has : s < a ∧ s < -S := lt_min_iff.1 hs
  refine ⟨hJ, hH t, hZ t, hv.differentiableAt (prod_mem_nhds (Iio_mem_nhds has.1) univ_mem),
    (hΦ s has.2.le t).1, ?_⟩
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
    (show ((s, t) : ℝ × ℝ).1 < min a (-S) from hs)] with ⟨s', t'⟩ hs'
  have has' : s' < a ∧ s' < -S := lt_min_iff.1 hs'
  exact ⟨h.apply_eq s' has'.1 t', (hΦ s' has'.2.le t').2⟩

/-- **Near `+∞`, the coefficient field of a frame is a smooth function of the chart reading and
its derivative.** Let `ρ`, `ψ`, `κ`, `a`, `v` be chart data at the positive end of the cylinder
(`IsLoopChartAtTop`), and `G : ℝ × F → (F →L[ℝ] E)` invertible and smooth into the tangent bundle
over `κ` on each vector on `univ ×ˢ ball 0 ρ'`, of period one in `t`, with
`‖v (s, t)‖ < ρ'` and `Φ (s, t) = G (t, v (s, t))` for `s ≥ S`. Then there are `S'` and `Θ`,
smooth on `(univ ×ˢ ball 0 ρ') ×ˢ univ` and of period one in `t`, with `‖v (s, t)‖ < ρ'` and
`Φ.frameCoeff (s, t) = Θ ((t, v (s, t)), Dv (s, t))` for `s ≥ S'`. -/
theorem exists_frameCoeff_eq_atTop [FiniteDimensional ℂ F] {ρ : ℝ} {ψ : ℝ → F →L[ℝ] E}
    {κ : ℝ × F → M} {a : ℝ} {v : ℝ × ℝ → F}
    (h : IsLoopChartAtTop ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val
      (x.cylinderMap i) ρ ψ κ a v) {S ρ' : ℝ} {G : ℝ × F → F →L[ℝ] E}
    (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ'))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hΦ : ∀ s ≥ S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ (s, t) = G (t, v (s, t))) :
    ∃ S', ∃ Θ : (ℝ × F) × (ℝ × ℝ →L[ℝ] F) → F × F × F →L[ℝ] F,
      ContDiffOn ℝ (⊤ : ℕ∞) Θ ((univ ×ˢ Metric.ball (0 : F) ρ') ×ˢ univ) ∧
      (∀ t y L, Θ ((t + 1, y), L) = Θ ((t, y), L)) ∧
      ∀ s ≥ S', ∀ t, ‖v (s, t)‖ < ρ' ∧
        Φ.frameCoeff (s, t) = Θ ((t, v (s, t)), fderiv ℝ v (s, t)) := by
  have := contMDiffCovariantDerivative_torsionFreeConnection (I := I) (M := M)
  obtain ⟨Θ, hΘ, hΘper, hev⟩ := Φ.exists_frameCoeffOf_eq_of_eventually (torsionFreeConnection I M)
    h.periodic hGinv hGsm
    hGper (Φ.eventually_forall_loopChart_atTop _ h hΦ)
  obtain ⟨S', hS'⟩ := eventually_atTop.1 hev
  exact ⟨S', Θ, hΘ, hΘper, fun s hs t ↦ by rw [frameCoeff_def]; exact hS' s hs t⟩

/-- **Near `-∞`, the coefficient field of a frame is a smooth function of the chart reading and
its derivative.** The statement of `exists_frameCoeff_eq_atTop` at the negative end, for chart
data in the sense of `IsLoopChartAtBot` and `Φ (s, t) = G (t, v (s, t))` for `s ≤ -S`; the
conclusion holds for `s ≤ -S'`. -/
theorem exists_frameCoeff_eq_atBot [FiniteDimensional ℂ F] {ρ : ℝ} {ψ : ℝ → F →L[ℝ] E}
    {κ : ℝ × F → M} {a : ℝ} {v : ℝ × ℝ → F}
    (h : IsLoopChartAtBot ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val
      (x.cylinderMap i) ρ ψ κ a v) {S ρ' : ℝ} {G : ℝ × F → F →L[ℝ] E}
    (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ'))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hΦ : ∀ s ≤ -S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ (s, t) = G (t, v (s, t))) :
    ∃ S', ∃ Θ : (ℝ × F) × (ℝ × ℝ →L[ℝ] F) → F × F × F →L[ℝ] F,
      ContDiffOn ℝ (⊤ : ℕ∞) Θ ((univ ×ˢ Metric.ball (0 : F) ρ') ×ˢ univ) ∧
      (∀ t y L, Θ ((t + 1, y), L) = Θ ((t, y), L)) ∧
      ∀ s ≤ -S', ∀ t, ‖v (s, t)‖ < ρ' ∧
        Φ.frameCoeff (s, t) = Θ ((t, v (s, t)), fderiv ℝ v (s, t)) := by
  have := contMDiffCovariantDerivative_torsionFreeConnection (I := I) (M := M)
  obtain ⟨Θ, hΘ, hΘper, hev⟩ := Φ.exists_frameCoeffOf_eq_of_eventually (torsionFreeConnection I M)
    h.periodic hGinv hGsm
    hGper (Φ.eventually_forall_loopChart_atBot _ h hΦ)
  obtain ⟨S', hS'⟩ := eventually_atBot.1 hev
  exact ⟨-S', Θ, hΘ, hΘper, fun s hs t ↦ by
    rw [frameCoeff_def]; exact hS' s (by simpa using hs) t⟩

section UnitaryNormalization

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  (e : OrthonormalBasis ι ℂ F)

/-- **Near `+∞`, the coefficient field of a unitary normalized frame is a smooth function of the
chart reading and its derivative.** Let `Φ` be the unitary normalization
`x.cylinderUnitaryNormalization i e Φ₀` of a frame `Φ₀` of the form `Φ₀ (s, t) = G (t, v (s, t))`
for `s ≥ S`, with chart data at the positive end and `G` as in
`exists_complexFrame_eventually_eq_apply_loopChart` (`Sobolev/Frame/End/Basic.lean`); this is the
frame of `nonempty_cylinderFrame`. Then there are `S'` and `Θ`, smooth on
`(univ ×ˢ ball 0 ρ') ×ˢ univ` and of period one in `t`, with `‖v (s, t)‖ < ρ'` and
`Φ.frameCoeff (s, t) = Θ ((t, v (s, t)), Dv (s, t))` for `s ≥ S'`. -/
theorem exists_frameCoeff_eq_atTop_of_eq_cylinderUnitaryNormalization [FiniteDimensional ℂ F]
    {Φ₀ : ℝ × ℝ → F →L[ℝ] E} (hΦ : ∀ z, Φ z = x.cylinderUnitaryNormalization i e Φ₀ z)
    {ρ : ℝ} {ψ : ℝ → F →L[ℝ] E} {κ : ℝ × F → M} {a : ℝ} {v : ℝ × ℝ → F}
    (h : IsLoopChartAtTop ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val
      (x.cylinderMap i) ρ ψ κ a v) {S ρ' : ℝ} {G : ℝ × F → F →L[ℝ] E}
    (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ'))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hGJ : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
      G p (Complex.I • w) = σ.vertexJ (x.orbit i.succ).1 (κ p) (G p w))
    (hΦ₀ : ∀ s ≥ S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ₀ (s, t) = G (t, v (s, t))) :
    ∃ S', ∃ Θ : (ℝ × F) × (ℝ × ℝ →L[ℝ] F) → F × F × F →L[ℝ] F,
      ContDiffOn ℝ (⊤ : ℕ∞) Θ ((univ ×ˢ Metric.ball (0 : F) ρ') ×ˢ univ) ∧
      (∀ t y L, Θ ((t + 1, y), L) = Θ ((t, y), L)) ∧
      ∀ s ≥ S', ∀ t, ‖v (s, t)‖ < ρ' ∧
        Φ.frameCoeff (s, t) = Θ ((t, v (s, t)), fderiv ℝ v (s, t)) := by
  have hc := σ.compatible_vertexJ (x.orbit i.succ).1
  have hκs : ContMDiffOn 𝓘(ℝ, ℝ × F) I (⊤ : ℕ∞) κ (univ ×ˢ Metric.ball 0 ρ') :=
    (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn (hGsm 0)
  -- `Ĝ`, the unitary normalization of `G`, is smooth into the tangent bundle on each vector
  have hĜsm := SmoothTwoForm.contMDiffOn_unitaryNormalizationAt
    (J := fun _ : Unit ↦ σ.vertexJ (x.orbit i.succ).1) (q := fun _ ↦ ()) (fun _ ↦ hc.tames) e
    ((σ.vertexJ _).toEndomorphism.contMDiff.comp_contMDiffOn hκs) hGsm
    (fun p hp ↦ (hGinv p hp).bijective.1) hGJ
  obtain ⟨b, hb⟩ := eventually_atTop.1 (x.eventually_J_curve_eq_atTop i)
  refine Φ.exists_frameCoeff_eq_atTop h (G := fun p ↦ hc.tames.unitaryNormalizationAt e (κ p) (G p))
    (S := max (max S b) (a + 1))
    (fun p hp ↦ hc.tames.isInvertible_unitaryNormalizationAt e (hGinv p hp)
      (hGJ p hp)) hĜsm (fun t y ↦ SmoothTwoForm.Tames.unitaryNormalizationAt_congr rfl rfl _ _ e
      (h.periodic t y) (hGper t y)) fun s hs t ↦ ?_
  simp only [ge_iff_le, max_le_iff] at hs
  refine ⟨(hΦ₀ s hs.1.1 t).1, (hΦ _).trans ?_⟩
  rw [cylinderUnitaryNormalization_def]
  exact SmoothTwoForm.Tames.unitaryNormalizationAt_congr rfl (hb s hs.1.2) _ _ e
    (h.apply_eq s (by linarith) t) (hΦ₀ s hs.1.1 t).2

/-- **Near `-∞`, the coefficient field of a unitary normalized frame is a smooth function of the
chart reading and its derivative.** The statement of
`exists_frameCoeff_eq_atTop_of_eq_cylinderUnitaryNormalization` at the negative end, for chart
data in the sense of `IsLoopChartAtBot` and `Φ₀ (s, t) = G (t, v (s, t))` for `s ≤ -S`; the
conclusion holds for `s ≤ -S'`. -/
theorem exists_frameCoeff_eq_atBot_of_eq_cylinderUnitaryNormalization [FiniteDimensional ℂ F]
    {Φ₀ : ℝ × ℝ → F →L[ℝ] E} (hΦ : ∀ z, Φ z = x.cylinderUnitaryNormalization i e Φ₀ z)
    {ρ : ℝ} {ψ : ℝ → F →L[ℝ] E} {κ : ℝ × F → M} {a : ℝ} {v : ℝ × ℝ → F}
    (h : IsLoopChartAtBot ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val
      (x.cylinderMap i) ρ ψ κ a v) {S ρ' : ℝ} {G : ℝ × F → F →L[ℝ] E}
    (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ'))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hGJ : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
      G p (Complex.I • w) = σ.vertexJ (x.orbit i.castSucc).1 (κ p) (G p w))
    (hΦ₀ : ∀ s ≤ -S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ₀ (s, t) = G (t, v (s, t))) :
    ∃ S', ∃ Θ : (ℝ × F) × (ℝ × ℝ →L[ℝ] F) → F × F × F →L[ℝ] F,
      ContDiffOn ℝ (⊤ : ℕ∞) Θ ((univ ×ˢ Metric.ball (0 : F) ρ') ×ˢ univ) ∧
      (∀ t y L, Θ ((t + 1, y), L) = Θ ((t, y), L)) ∧
      ∀ s ≤ -S', ∀ t, ‖v (s, t)‖ < ρ' ∧
        Φ.frameCoeff (s, t) = Θ ((t, v (s, t)), fderiv ℝ v (s, t)) := by
  have hc := σ.compatible_vertexJ (x.orbit i.castSucc).1
  have hκs : ContMDiffOn 𝓘(ℝ, ℝ × F) I (⊤ : ℕ∞) κ (univ ×ˢ Metric.ball 0 ρ') :=
    (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn (hGsm 0)
  -- `Ĝ`, the unitary normalization of `G`, is smooth into the tangent bundle on each vector
  have hĜsm := SmoothTwoForm.contMDiffOn_unitaryNormalizationAt
    (J := fun _ : Unit ↦ σ.vertexJ (x.orbit i.castSucc).1) (q := fun _ ↦ ()) (fun _ ↦ hc.tames) e
    ((σ.vertexJ _).toEndomorphism.contMDiff.comp_contMDiffOn hκs) hGsm
    (fun p hp ↦ (hGinv p hp).bijective.1) hGJ
  obtain ⟨b, hb⟩ := eventually_atBot.1 (x.eventually_J_curve_eq_atBot i)
  refine Φ.exists_frameCoeff_eq_atBot h (G := fun p ↦ hc.tames.unitaryNormalizationAt e (κ p) (G p))
    (S := max (max S (-b)) (1 - a))
    (fun p hp ↦ hc.tames.isInvertible_unitaryNormalizationAt e (hGinv p hp)
      (hGJ p hp)) hĜsm (fun t y ↦ SmoothTwoForm.Tames.unitaryNormalizationAt_congr rfl rfl _ _ e
      (h.periodic t y) (hGper t y)) fun s hs t ↦ ?_
  have hs' : s ≤ -S ∧ s ≤ b ∧ s < a := by
    have h1 := le_max_left (max S (-b)) (1 - a)
    have h2 := le_max_right (max S (-b)) (1 - a)
    have h3 := le_max_left S (-b)
    have h4 := le_max_right S (-b)
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨(hΦ₀ s hs'.1 t).1, (hΦ _).trans ?_⟩
  rw [cylinderUnitaryNormalization_def]
  exact SmoothTwoForm.Tames.unitaryNormalizationAt_congr rfl (hb s hs'.2.1) _ _ e
    (h.apply_eq s hs'.2.2 t) (hΦ₀ s hs'.1 t).2

end UnitaryNormalization

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
