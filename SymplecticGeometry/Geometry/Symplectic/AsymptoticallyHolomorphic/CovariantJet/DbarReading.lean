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
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.HomChart
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.Christoffel
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FrameChange
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Iterated covariant derivatives of `∂̄ s` read in the rescaled charts

Let `D` be rescaled unitary charts and `s` a section of `PowerBundle P k`. Its `(0,1)`-part
`∂̄ s = J.zeroOnePart (D_k s)` is a section of `y ↦ T_yM →L[ℝ] L^k_y`, and this file reads its
iterated covariant derivatives `∇̄ʲ (∂̄ s)`, taken with the Levi-Civita connection of `σ(·, J ·)`
on `TM` and the hom connection it forms with `powerConnection α k`, in the chart
`ψ = D.chart k x` and the frame `D.frame k x`. A one-form `B` at `ψ⁻¹ y` is read as
`D.fibreEquiv k x y ∘ B ∘ dψ⁻¹_y : StdSpace ι →L[ℝ] ℂ`, and the reading of `∂̄ s` is the `∂̄`
reading `D.dbarReading k x s`.

## Main results

* `fibreEquiv_iteratedCovariantDerivative_zeroOnePart_chart_symm_apply`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`:
  at a point `z` of the ball of radius `ρ₀ * √k` where the reading of `s` is `C^(j+1)`, the reading
  of `∇̄ʲ (∂̄ s) (dψ⁻¹_z u₁, …, dψ⁻¹_z u_j) (dψ⁻¹_z v)` is
  `SymplecticGeometry.iteratedConnectionFDeriv Γ Ā j (D.dbarReading k x s) z u v`, for `Γ` the
  Christoffel field of `D.associatedBilinFormInChart k x` and
  `Ā = SymplecticGeometry.homConnectionField Γ SymplecticGeometry.modelConnectionField` the field
  of the hom connection it forms with the model connection on `ℂ`.

The proof applies the reading of iterated covariant derivatives of a hom connection through a
family of fibre equivalences,
`CovariantDerivative.iteratedCovariantDerivative_hom_chart_symm_apply`, to the coordinates in the
frame, with the readings of the two connections that `IteratedReading.lean` uses. It works on an
open neighbourhood of `z` where the reading of `s` is differentiable, on which
`SymplecticGeometry.RescaledUnitaryCharts.zeroOnePart_powerConnection_chart_symm_apply` identifies
the reading of `∂̄ s` with the `∂̄` reading.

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

/-! ### The reading of `∇̄ʲ (∂̄ s)` -/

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

/-- **Iterated covariant derivatives of `∂̄ s` in the rescaled charts.** Let `M` be Hausdorff and
boundaryless, modelled on a finite-dimensional space, with the smooth Riemannian metric
`σ(·, J ·)`, let `α` be a connection form, `k₀ ≤ k` with `k ≠ 0`, and let `z` be a point of the
ball of radius `ρ₀ * √k` where the reading of a section `s` of `PowerBundle P k` in the chart
`ψ = D.chart k x` and the frame `D.frame k x` is `C^(j+1)`. Then the coordinate in the frame of
`∇̄ʲ (∂̄ s)` at `ψ⁻¹ z`, on the images of `u₁, …, u_j` and `v` under `dψ⁻¹_z`, is
`∇̂ʲ (D.dbarReading k x s) (z)(u₁, …, u_j)(v)`, for the iterated derivatives
`SymplecticGeometry.iteratedConnectionFDeriv` of the Christoffel field `Γ` of
`D.associatedBilinFormInChart k x` and of the hom connection field
`SymplecticGeometry.homConnectionField Γ SymplecticGeometry.modelConnectionField`. Here `∂̄ s` is
the `(0,1)`-part `J.zeroOnePart` of `D_k s`, and `∇̄ʲ` is Tau Ceti's iterated covariant derivative
for the Levi-Civita connection and its hom connection with `powerConnection α k`. -/
theorem fibreEquiv_iteratedCovariantDerivative_zeroOnePart_chart_symm_apply [T2Space M]
    [I.Boundaryless] [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (x : M)
    {s : Π y, PowerBundle P k y} {j : ℕ} {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    (hs : ContDiffAt ℝ (j + 1) (D.reading k x s) z) (u : Fin j → StdSpace ι) (v : StdSpace ι) :
    D.fibreEquiv k x z
        (iteratedCovariantDerivative (leviCivitaConnection I M)
          ((leviCivitaConnection I M).hom (powerConnection α k)) j
          (fun y ↦ J.zeroOnePart (powerConnection α k s y)) ((D.chart k x).symm z)
          (fun i ↦ mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z (u i))
          (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v)) =
      iteratedConnectionFDeriv (christoffelSecondKind (D.associatedBilinFormInChart k x))
        (homConnectionField (christoffelSecondKind (D.associatedBilinFormInChart k x))
          modelConnectionField) j
        (D.dbarReading k x s) z u v := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : ContMDiffCovariantDerivative (powerConnection α k) ∞ :=
    contMDiffCovariantDerivative_powerConnection α k hα
  set ψ := D.chart k x
  set p₀ := ψ.symm z
  set Φ := trivializationAt (𝕃 k) (PowerBundle P k) p₀
  -- An open neighbourhood of `z` in the ball on which the reading of `s` is `C^(j+1)`.
  obtain ⟨V, hV, hsV⟩ := hs.contDiffOn (m := j + 1) le_rfl (by simp)
  set U := interior V ∩ ball (0 : StdSpace ι) (ρ₀ * √k)
  have hU : IsOpen U := isOpen_interior.inter isOpen_ball
  have hzU : z ∈ U := ⟨mem_interior_iff_mem_nhds.2 hV, hz⟩
  have hUb : U ⊆ ball 0 (ρ₀ * √k) := Set.inter_subset_right
  have hUt : U ⊆ ψ.target := hUb.trans (D.ball_subset_target hk x)
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ (D.reading k x s) y := fun y hy ↦
    ((hsV.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hy.1)).differentiableAt
      (by simp)
  set Γ := christoffelSecondKind (D.associatedBilinFormInChart k x)
  -- The coordinates in the frame, as real-linear equivalences onto the model fibre `𝕃 k`, and
  -- the identification `T` of `𝕃 k` with `ℂ`.
  set T : 𝕃 k ≃L[ℝ] ℂ := CharacterLine.toComplexReal _
  set e : ∀ y, PowerBundle P k (ψ.symm y) ≃L[ℝ] 𝕃 k := fun y ↦
    (((D.fibreEquiv k x y).restrictScalars ℝ).toContinuousLinearEquiv).trans T.symm
  have he : ∀ y w, T (e y w) = D.fibreEquiv k x y w := fun _ _ ↦ by
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
      LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.restrictScalars_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, e]
  have hcovT : ∀ y ∈ U, IsConnectionFieldAt (leviCivitaConnection I M) ψ U
      (fun y ↦ mfderiv I 𝓘(ℝ, StdSpace ι) ψ (ψ.symm y)) Γ y :=
    fun _ hy ↦ D.isConnectionFieldAt_leviCivitaConnection_chart hg hk hk0 x hU hUt hy
  -- The connection on `L^k` reads as `d + T⁻¹ A₀ T` in the frame.
  set A : StdSpace ι → StdSpace ι →L[ℝ] 𝕃 k →L[ℝ] 𝕃 k := fun y ↦
    (T.symm.conjContinuousAlgEquiv : (ℂ →L[ℝ] ℂ) →L[ℝ] 𝕃 k →L[ℝ] 𝕃 k) ∘L modelConnectionField y
  have hcov : ∀ y ∈ U, IsConnectionFieldAt (powerConnection α k) ψ U
      (fun y ↦ (e y : PowerBundle P k (ψ.symm y) →L[ℝ] 𝕃 k)) A y := by
    refine fun y hy ↦ isConnectionFieldAt_iff.2 fun τ g hg hgy w ↦ T.injective ?_
    have hr : D.reading k x τ =ᶠ[𝓝 y] T ∘ g :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun y' hy' ↦ by
        simp only [Function.comp_apply, hg y' hy', ContinuousLinearEquiv.coe_coe, he, ψ,
          reading_def]
    have hd : DifferentiableAt ℝ (D.reading k x τ) y :=
      (T.differentiableAt.comp y hgy).congr_of_eventuallyEq hr
    rw [ContinuousLinearEquiv.coe_coe, he, D.fibreEquiv_powerConnection_chart_symm_apply hα hk
        (hUb hy) hd w, hr.fderiv_eq, hr.eq_of_nhds, T.comp_fderiv]
    simp [A]
  -- On `U`, the reading of `∂̄ s` is `T⁻¹` composed with the `∂̄` reading.
  set g : StdSpace ι → StdSpace ι →L[ℝ] 𝕃 k := fun y ↦
    (T.symm : ℂ →L[ℝ] 𝕃 k) ∘L D.dbarReading k x s y
  have hdbar : ∀ y ∈ U, g y =
      (e y : PowerBundle P k (ψ.symm y) →L[ℝ] 𝕃 k) ∘L
        J.zeroOnePart (powerConnection α k s (ψ.symm y)) ∘L
          mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y := fun y hy ↦ by
    refine ContinuousLinearMap.ext fun w ↦ T.injective ?_
    calc T (g y w) = D.dbarReading k x s y w := by simp [g]
      _ = D.fibreEquiv k x y (J.zeroOnePart (powerConnection α k s (ψ.symm y))
          (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y w)) := by
        rw [D.zeroOnePart_powerConnection_chart_symm_apply hα hk (hUb hy) (hdiff y hy),
          fibreEquiv_mk, (CharacterLine.toComplex _).apply_symm_apply]
      -- `comp_apply` holds by definition here, but `rw` and `simp` cannot use it, since
      -- `dψ⁻¹_y` acts on the tangent space of `StdSpace ι` at `y`.
      _ = _ := (he y _).symm
  -- Over the base set of `Φ`, the gauge from `Φ` to the frame is smooth.
  have hG : ContDiffOn ℝ (max j 1 : ℕ)
      (fun y ↦ (e y : PowerBundle P k (ψ.symm y) →L[ℝ] 𝕃 k) ∘L Φ.symmL ℝ (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' Φ.baseSet) := by
    rw [AssociatedBundle.baseSet_trivializationAt]
    have h := ((D.contDiffOn_fibreEquiv_comp_trivializationAt_symmL (n := ⊤) hk x p₀).of_le
      (m := (max j 1 : ℕ)) (by exact_mod_cast le_top)).mono
        (Set.inter_subset_inter_left _ hUb)
    refine (contDiffOn_const (c := (T.symm : ℂ →L[ℝ] 𝕃 k)).clm_comp h).congr fun y _ ↦ ?_
    ext w
    simp [e, Φ, ψ]
  have hzΦ : ψ.symm z ∈ Φ.baseSet := by
    rw [AssociatedBundle.baseSet_trivializationAt]
    exact mem_baseSet_trivializationAt Circle P p₀
  have hdz : ContDiffAt ℝ j (D.dbarReading k x s) z :=
    D.contDiffAt_dbarReading (n := j) (hUt hzU) (by exact_mod_cast hs)
  have hgz : ContDiffAt ℝ j g z := contDiffAt_const.clm_comp hdz
  have h := iteratedCovariantDerivative_hom_chart_symm_apply ψ le_rfl hU hUt e hcovT hcov
    (B := fun y ↦ J.zeroOnePart (powerConnection α k s y)) hdbar Φ hG hzU hzΦ hgz u v
  -- Back from `𝕃 k` to `ℂ`, by the constant change of fibre `C ↦ T⁻¹ ∘ C`.
  have hΓ : ContDiffAt ℝ (j - 1 : ℕ) Γ z :=
    ((D.contDiffOn_christoffelSecondKind_associatedBilinFormInChart k x).contDiffAt
      (ψ.open_target.mem_nhds (hUt hzU))).of_le (WithTop.coe_le_coe.2 le_top)
  have hT := iteratedConnectionFDeriv_clm_apply
    (g := fun _ ↦ (compL ℝ (StdSpace ι) ℂ (𝕃 k)) (T.symm : ℂ →L[ℝ] 𝕃 k))
    (A' := homConnectionField Γ A) (.of_forall fun y w C ↦ by ext; simp [A]) hdz
    (.of_forall fun _ ↦ differentiableAt_const _) hΓ
    (contDiffAt_homConnectionField hΓ (contDiff_modelConnectionField (ι := ι)).contDiffAt)
  have hg' : g = fun y ↦ (compL ℝ (StdSpace ι) ℂ (𝕃 k)) (T.symm : ℂ →L[ℝ] 𝕃 k)
      (D.dbarReading k x s y) := by
    ext1 y
    rw [compL_apply]
  rw [← funext (homConnectionField_def Γ A)] at h
  rw [← he, h, hg', hT]
  simp

end RescaledUnitaryCharts

end SymplecticGeometry

end
