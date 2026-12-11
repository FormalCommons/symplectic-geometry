/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.Connection
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionField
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

The frame `D.frame k x` gives no trivialization of the bundle's atlas, but its coordinates
`D.fibreEquiv k x y`, taken as real-linear equivalences onto `ℂ`, form a family of fibre
equivalences. So the proof applies
`CovariantDerivative.continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply` to that
family, with values in `ℂ`:

* the connection reads in it as `d + A₀`
  (`RescaledUnitaryCharts.isConnectionFieldAt_powerConnection_chart`, from
  `RescaledUnitaryCharts.fibreEquiv_powerConnection_chart_symm_apply`);
* against the preferred trivialization `Φ` of `PowerBundle P k` at `ψ⁻¹ z`, its gauge is smooth
  (`RescaledUnitaryCharts.contDiffOn_fibreEquiv_comp_trivializationAt_symmL` in
  `FrameChange.lean`).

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

/-- **The connection on `L^k` in the frame, as a connection field.** For `k₀ ≤ k` and a point
`y` of the ball of radius `ρ₀ * √k`, `powerConnection α k` reads at `y` as `d + A₀`, for the
model connection field `A₀ = SymplecticGeometry.modelConnectionField`, in the chart
`D.chart k x` and the coordinates `D.fibreEquiv k x` taken as real-linear maps to `ℂ`, for
readings on any neighbourhood `U` of `y` (`CovariantDerivative.IsConnectionFieldAt`). -/
theorem isConnectionFieldAt_powerConnection_chart (hα : IsCircleConnectionForm α) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {U : Set (StdSpace ι)} {y : StdSpace ι} (hy : y ∈ ball 0 (ρ₀ * √k))
    (hU : U ∈ 𝓝 y) :
    IsConnectionFieldAt (powerConnection α k) (D.chart k x) U
      (fun y ↦ (((D.fibreEquiv k x y).restrictScalars ℝ).toContinuousLinearEquiv :
        PowerBundle P k ((D.chart k x).symm y) →L[ℝ] ℂ)) modelConnectionField y := by
  refine isConnectionFieldAt_iff.2 fun τ g hg hgy v ↦ ?_
  simp only [ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.restrictScalars_apply, LinearIsometryEquiv.coe_toLinearEquiv] at hg ⊢
  have hr : D.reading k x τ =ᶠ[𝓝 y] g :=
    Filter.eventually_of_mem hU fun y' hy' ↦ by rw [hg y' hy', reading_def]
  rw [D.fibreEquiv_powerConnection_chart_symm_apply hα hk hy (hgy.congr_of_eventuallyEq hr) v,
    hr.fderiv_eq, hr.eq_of_nhds]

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
  -- The coordinates in the frame, as real-linear equivalences onto `ℂ`.
  set e : ∀ y, PowerBundle P k (ψ.symm y) ≃L[ℝ] ℂ := fun y ↦
    ((D.fibreEquiv k x y).restrictScalars ℝ).toContinuousLinearEquiv
  have he : ∀ y w, e y w = D.fibreEquiv k x y w := fun _ _ ↦ by
    simp only [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.restrictScalars_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, e]
  have hUt : U ⊆ ψ.target := D.ball_subset_target hk x
  have hcovT : ∀ y ∈ U, IsConnectionFieldAt (leviCivitaConnection I M) ψ U
      (fun y ↦ mfderiv I 𝓘(ℝ, StdSpace ι) ψ (ψ.symm y))
      (christoffelSecondKind (D.associatedBilinFormInChart k x)) y :=
    fun _ hy ↦ D.isConnectionFieldAt_leviCivitaConnection_chart hg hk hk0 x isOpen_ball hUt hy
  have hcov : ∀ y ∈ U, IsConnectionFieldAt (powerConnection α k) ψ U
      (fun y ↦ (e y : PowerBundle P k (ψ.symm y) →L[ℝ] ℂ)) modelConnectionField y :=
    fun _ hy ↦ D.isConnectionFieldAt_powerConnection_chart hα hk x hy (isOpen_ball.mem_nhds hy)
  have hG : ContDiffOn ℝ (max j 1 : ℕ)
      (fun y ↦ (e y : PowerBundle P k (ψ.symm y) →L[ℝ] ℂ) ∘L Φ.symmL ℝ (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' Φ.baseSet) :=
    (D.contDiffOn_fibreEquiv_comp_trivializationAt_symmL (n := ⊤) hk x p₀).of_le
      (by exact_mod_cast le_top)
  have hzΦ : ψ.symm z ∈ Φ.baseSet := by
    rw [AssociatedBundle.baseSet_trivializationAt]
    exact mem_baseSet_trivializationAt Circle P p₀
  have hn : (∞ : ℕ∞ω) + 2 ≤ ∞ := le_of_eq (by norm_cast)
  simpa only [he] using continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply ψ hn
    isOpen_ball hUt e hcovT hcov (σ := s) (f := D.reading k x s)
    (fun y _ ↦ by rw [he, fibreEquiv_apply]) Φ hG (WithTop.coe_le_coe.2 le_top) hz hzΦ hs u

end RescaledUnitaryCharts

end SymplecticGeometry

end
