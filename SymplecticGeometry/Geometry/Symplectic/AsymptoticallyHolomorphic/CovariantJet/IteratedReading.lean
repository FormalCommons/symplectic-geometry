/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.Connection
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedChart
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.Christoffel
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FrameChange
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Iterated covariant derivatives of sections of `L^k` read in the rescaled charts

Let `D` be rescaled unitary charts. For a section `s` of `PowerBundle P k`, this file reads the
iterated covariant derivative `∇ʲ s`, taken with `powerConnection α k` and with the Levi-Civita
connection of the metric `σ(·, J ·)` on `TM`, in the chart `ψ = D.chart k x` and the frame
`D.frame k x`:

* `RescaledUnitaryCharts.fibreEquiv_iteratedCovariantDerivative_chart_symm_apply`:
  at a point `z` of the ball of radius `ρ₀ * √k` where the reading `f = D.reading k x s` is `Cʲ`,
  the coordinate in the frame of `∇ʲ s (dψ⁻¹_z u₁, …, dψ⁻¹_z u_j)` is
  `SymplecticGeometry.iteratedConnectionFDeriv Γ A₀ j f z u`, where `Γ` is the Christoffel field
  of `D.associatedBilinFormInChart k x` and `A₀ = SymplecticGeometry.modelConnectionField` is the
  model connection field, `A₀(z)(v)(w) = -(ω₀(z, v) / 2) i w`.

The frame `D.frame k x` gives no trivialization of the bundle's atlas, but its coordinates,
followed by the inverse of the real-linear identification `T : 𝕃 k ≃ ℂ` of the model fibre with
`ℂ`, form a family of fibre equivalences. So the proof applies
`CovariantDerivative.continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply` to that
family:

* the connection reads in it as `d + T⁻¹ A₀ T`, by
  `RescaledUnitaryCharts.powerConnection_chart_symm_apply`;
* against the preferred trivialization `Φ` of `PowerBundle P k` at `ψ⁻¹ z`, its gauge is
  `y ↦ T⁻¹ ∘ c(y) T`, for the change of frame `c = RescaledUnitaryCharts.trivializationFrameChange`
  of `FrameChange.lean` (`RescaledUnitaryCharts.fibreEquiv_trivializationAt_symm`), which is
  smooth (`RescaledUnitaryCharts.contDiffOn_trivializationFrameChange`).

The constant gauge `T` then carries the iterated derivatives for `T⁻¹ A₀ T` to those for `A₀`
(`SymplecticGeometry.iteratedConnectionFDeriv_clm_apply`).

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002]
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018): total
  covariant derivatives (Chapter 4).
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.Manifold TauCeti.PrincipalBundle Bundle Metric CovariantDerivative
open ContinuousLinearMap

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

attribute [local instance] finrank_real_complex_fact'

/-- **Iterated covariant derivatives of sections of `L^k` in the rescaled charts.** Let `M` carry
the smooth Riemannian metric `σ(·, J ·)`, `α` a connection form, `k₀ ≤ k` with `k ≠ 0`, and `z`
a point of the ball of radius `ρ₀ * √k` where the reading `f` of a section `s` of
`PowerBundle P k` in the chart `ψ = D.chart k x` and the frame `D.frame k x` is `Cʲ`. Then the
coordinate in the frame of `∇ʲ s` at `ψ⁻¹ z`, on the images of `u₁, …, u_j` under `dψ⁻¹_z`, is
`∇̂ʲ f (z)(u₁, …, u_j)`, for the iterated derivatives
`SymplecticGeometry.iteratedConnectionFDeriv` of the Christoffel field of
`D.associatedBilinFormInChart k x` and of the model connection field
`SymplecticGeometry.modelConnectionField`. Here `∇ʲ` is Tau Ceti's iterated covariant derivative
for the Levi-Civita connection and `powerConnection α k`, `M` is Hausdorff and `E` is
finite-dimensional. -/
theorem fibreEquiv_iteratedCovariantDerivative_chart_symm_apply [T2Space M]
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (x : M)
    {s : Π y, PowerBundle P k y} {j : ℕ} {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    (hs : ContDiffAt ℝ j (D.reading k x s) z) (u : Fin j → StdSpace ι) :
    D.fibreEquiv k x z
        (iteratedCovariantDerivative (leviCivitaConnection I M) (powerConnection α k) j s
          ((D.chart k x).symm z) fun i ↦ mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z (u i)) =
      iteratedConnectionFDeriv (christoffelSecondKind (D.associatedBilinFormInChart k x))
        modelConnectionField j (D.reading k x s) z u := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : ContMDiffCovariantDerivative (powerConnection α k) ∞ :=
    contMDiffCovariantDerivative_powerConnection α k hα
  set ψ := D.chart k x
  set U := ball (0 : StdSpace ι) (ρ₀ * √k)
  set p₀ := ψ.symm z
  set Φ := trivializationAt (𝕃 k) (PowerBundle P k) p₀
  set T := CharacterLine.toComplexReal (ContinuousMonoidHom.id Circle ^ (k : ℤ)) with hT
  -- The coordinates in the frame, as real-linear equivalences onto the model fibre `𝕃 k`.
  set e : ∀ y, PowerBundle P k (ψ.symm y) ≃L[ℝ] 𝕃 k := fun y ↦
    ((D.fibreEquiv k x y).restrictScalars ℝ).toContinuousLinearEquiv.trans T.symm
  have he : ∀ y w, e y w = T.symm (D.fibreEquiv k x y w) := fun _ _ ↦ by
    simp only [ContinuousLinearEquiv.trans_apply, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.restrictScalars_apply, LinearIsometryEquiv.coe_toLinearEquiv, e]
  -- The model connection field, carried to `𝕃 k`.
  set A : StdSpace ι → StdSpace ι →L[ℝ] 𝕃 k →L[ℝ] 𝕃 k := fun y ↦
    ((compL ℝ (𝕃 k) ℂ (𝕃 k) (T.symm : ℂ →L[ℝ] 𝕃 k)).comp
      ((compL ℝ (𝕃 k) ℂ ℂ).flip (T : 𝕃 k →L[ℝ] ℂ))).comp (modelConnectionField y)
  have hA : ∀ y v w, A y v w = T.symm (modelConnectionField y v (T w)) := fun y v w ↦ by
    simp only [A, comp_apply, compL_apply, flip_apply, ContinuousLinearEquiv.coe_coe]
  have hUt : U ⊆ ψ.target := D.ball_subset_target hk x
  have hcovT : ∀ y ∈ U, ∀ {W : Π x : M, TangentSpace I x} {w : StdSpace ι → StdSpace ι},
      (∀ y' ∈ U, w y' = mfderiv I 𝓘(ℝ, StdSpace ι) ψ (ψ.symm y') (W (ψ.symm y'))) →
      DifferentiableAt ℝ w y → ∀ v : StdSpace ι,
      leviCivitaConnection I M W (ψ.symm y) (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y v) =
        mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y
          (fderiv ℝ w y v + christoffelSecondKind (D.associatedBilinFormInChart k x) y v (w y)) :=
    fun y hy _ _ hw hwy v ↦
      D.leviCivitaConnection_chart_symm_apply hg hk hk0 x isOpen_ball hUt hw hy hwy v
  -- The connection reads as `d + A` in the frame.
  have hcov : ∀ y ∈ U, ∀ {τ : Π x : M, PowerBundle P k x} {g : StdSpace ι → 𝕃 k},
      (∀ y' ∈ U, g y' = e y' (τ (ψ.symm y'))) → DifferentiableAt ℝ g y → ∀ v : StdSpace ι,
      e y (powerConnection α k τ (ψ.symm y) (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y v)) =
        fderiv ℝ g y v + A y v (g y) := by
    intro y hy τ g hg hgy v
    have hr : D.reading k x τ =ᶠ[𝓝 y] fun y' ↦ T (g y') :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun y' hy' ↦ by
        simp only [hg y' hy', he, ContinuousLinearEquiv.apply_symm_apply, ψ, reading_def]
    have hTg : HasFDerivAt (fun y' ↦ T (g y')) ((T : 𝕃 k →L[ℝ] ℂ).comp (fderiv ℝ g y)) y :=
      T.hasFDerivAt.comp y hgy.hasFDerivAt
    rw [he, D.powerConnection_chart_symm_apply hα hk hy
        (hTg.differentiableAt.congr_of_eventuallyEq hr) v,
      fibreEquiv_mk, (CharacterLine.toComplex _).apply_symm_apply, connectionReading_def,
      modelConnection_apply_eq_fderiv_add, hr.fderiv_eq, hr.eq_of_nhds, hTg.fderiv, hA,
      comp_apply, ContinuousLinearEquiv.coe_coe, map_add, ContinuousLinearEquiv.symm_apply_apply]
  -- Over the base set of `Φ`, the gauge from `Φ` to the frame is a smooth change of frame.
  have hG : ContDiffOn ℝ (max j 1 : ℕ)
      (fun y ↦ (e y : PowerBundle P k (ψ.symm y) →L[ℝ] 𝕃 k) ∘L Φ.symmL ℝ (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' Φ.baseSet) := by
    rw [AssociatedBundle.baseSet_trivializationAt]
    refine ((contDiffOn_const (c := (T.symm : ℂ →L[ℝ] 𝕃 k)).clm_comp
      ((D.contDiffOn_trivializationFrameChange hk x p₀).smul
        (contDiffOn_const (c := (T : 𝕃 k →L[ℝ] ℂ))))).of_le (by exact_mod_cast le_top)).congr
      fun y hy ↦ ?_
    ext w
    have hyΦ : ψ.symm y ∈ Φ.baseSet := by
      rw [AssociatedBundle.baseSet_trivializationAt]; exact hy.2
    rw [comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe, he, Φ.symmL_apply hyΦ,
      D.fibreEquiv_trivializationAt_symm hy.2, Pi.smul_apply', smul_apply, smul_eq_mul,
      ← hT]
    simp only [ContinuousLinearEquiv.coe_coe]
  have hzΦ : ψ.symm z ∈ Φ.baseSet := by
    rw [AssociatedBundle.baseSet_trivializationAt]
    exact mem_baseSet_trivializationAt Circle P p₀
  have hjk : ((j - 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hn : (∞ : ℕ∞ω) + 2 ≤ ∞ := le_of_eq (by norm_cast)
  -- Read `∇ʲ s` in the frame, with values in `𝕃 k`, and identify `𝕃 k` with `ℂ` by `T`.
  have hread := continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply ψ hn
    isOpen_ball hUt e hcovT hcov (σ := s) (f := fun y ↦ T.symm (D.reading k x s y))
    (fun y _ ↦ by rw [he, fibreEquiv_apply]) Φ hG hjk hz hzΦ
    (T.symm.contDiff.contDiffAt.comp z hs) u
  have hΓ := ((contDiffOn_of_mfderiv_symm_apply_eq ψ hn hUt hcovT).contDiffAt
    (isOpen_ball.mem_nhds hz)).of_le hjk
  have hAs : ContDiff ℝ (j - 1 : ℕ) A :=
    contDiff_const.clm_comp (contDiff_modelConnectionField (ι := ι))
  have hr : D.reading k x s = fun y ↦ (fun _ ↦ (T : 𝕃 k →L[ℝ] ℂ)) y (T.symm (D.reading k x s y)) :=
    funext fun y ↦ (T.apply_symm_apply _).symm
  rw [hr, iteratedConnectionFDeriv_clm_apply (A := A) (f := fun y ↦ T.symm (D.reading k x s y))
      (.of_forall fun y v w ↦ by simp only [fderiv_const_apply, zero_apply, add_zero, hA,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply])
      (T.symm.contDiff.contDiffAt.comp z hs) (.of_forall fun _ ↦ differentiableAt_const _) hΓ
      hAs.contDiffAt,
    compContinuousMultilinearMap_coe, Function.comp_apply, ← hread, he,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

end RescaledUnitaryCharts

end SymplecticGeometry

end
