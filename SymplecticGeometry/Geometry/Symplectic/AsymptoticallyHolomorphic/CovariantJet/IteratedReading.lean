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

The general reading `CovariantDerivative.iteratedCovariantDerivative_chart_symm_apply` needs a
trivialization of the bundle's atlas, and the frame `D.frame k x` does not give one. So the proof
reads `∇ʲ s` in the preferred trivialization `Φ` of `PowerBundle P k` at `ψ⁻¹ z`, whose frame is
the preferred local section of `P`. On the ball, the coordinate in `D.frame k x` of a vector with
coordinate `e` in `Φ` is `G(y) e = c(y) e`, for the change of frame
`c = RescaledUnitaryCharts.trivializationFrameChange` of `FrameChange.lean`
(`RescaledUnitaryCharts.fibreEquiv_eq_trivializationFrameChange_mul`). The connection reads in `Φ`
as `d + A`, for `A = RescaledUnitaryCharts.trivializationConnectionField`
(`RescaledUnitaryCharts.trivializationAt_powerConnection_chart_symm_apply`), and `G` carries
`d + A` to `d + A₀`
(`RescaledUnitaryCharts.trivializationFrameChange_mul_trivializationConnectionField_apply`), so
`SymplecticGeometry.iteratedConnectionFDeriv_clm_apply` moves the iterated derivatives from `Φ` to
the frame.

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
  set p₀ := ψ.symm z
  set Φ := trivializationAt (𝕃 k) (PowerBundle P k) p₀
  set U := ball (0 : StdSpace ι) (ρ₀ * √k) ∩ ψ.symm ⁻¹' (trivializationAt Circle P p₀).baseSet
  set c := D.trivializationFrameChange k x p₀
  set T := CharacterLine.toComplexReal (ContinuousMonoidHom.id Circle ^ (k : ℤ))
  have hUo : IsOpen U := D.isOpen_ball_inter_chart_symm_preimage_baseSet hk x p₀
  have hUt : U ⊆ ψ.target := fun y hy ↦ D.ball_subset_target hk x hy.1
  have hUΦ : ∀ y ∈ U, ψ.symm y ∈ Φ.baseSet := fun y hy ↦ by
    rw [AssociatedBundle.baseSet_trivializationAt]; exact hy.2
  have hzU : z ∈ U := ⟨hz, mem_baseSet_trivializationAt Circle P p₀⟩
  have hc : ContDiffOn ℝ ∞ c U := D.contDiffOn_trivializationFrameChange hk x p₀
  -- The gauge `G`, from the coordinate in `Φ` to the coordinate in the frame.
  set G : StdSpace ι → 𝕃 k →L[ℝ] ℂ := fun y ↦ c y • (T : 𝕃 k →L[ℝ] ℂ)
  have hgd : ∀ y ∈ U, DifferentiableAt ℝ G y := fun y hy ↦
    ((hc.smul contDiffOn_const).contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)
  -- The reading of `∇ʲ s` in `Φ`, and the regularity of the Christoffel and connection fields.
  set fΦ : StdSpace ι → 𝕃 k := fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y) (s (ψ.symm y))
  have hread : D.reading k x s =ᶠ[𝓝 z] fun y ↦ G y (fΦ y) :=
    Filter.eventually_of_mem (hUo.mem_nhds hzU) fun y hy ↦ by
      rw [D.reading_eq_trivializationFrameChange_mul hy.2]
      simp only [G, fΦ, c, T, Φ, ψ, p₀, smul_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  have hjk : ((j - 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hn : (∞ : ℕ∞ω) + 2 ≤ ∞ := le_of_eq (by norm_cast)
  have hΓ := ((contDiffOn_of_mfderiv_symm_apply_eq ψ hn hUt fun y hy _ _ hw hwy v ↦
    D.leviCivitaConnection_chart_symm_apply hg hk hk0 x hUo hUt hw hy hwy v).contDiffAt
    (hUo.mem_nhds hzU)).of_le hjk
  have hA := ((contDiffOn_of_continuousLinearMapAt_symm_apply_eq ψ (le_of_eq (by norm_cast)) hUo
    hUt Φ fun y hy _ _ _ hτ ↦ D.trivializationAt_powerConnection_chart_symm_apply hα hk hy
      (Filter.eventually_of_mem (hUo.mem_nhds hy) hτ)).contDiffAt
      (Filter.mem_of_superset (hUo.mem_nhds hzU) fun y hy ↦ ⟨hy, hUΦ y hy⟩)).of_le hjk
  have hfΦz : ContDiffAt ℝ j fΦ z := by
    have hci : ContDiffAt ℝ j (fun y ↦ (c y)⁻¹) z :=
      (((hc.inv fun y _ ↦ D.trivializationFrameChange_ne_zero k x p₀ y).contDiffAt
        (hUo.mem_nhds hzU)).of_le (by exact_mod_cast le_top))
    refine (T.symm.contDiff.contDiffAt.comp z (hci.mul hs)).congr_of_eventuallyEq ?_
    filter_upwards [hread] with y hy
    simp only [Function.comp_apply, hy, G, smul_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
    rw [inv_mul_cancel_left₀ (D.trivializationFrameChange_ne_zero k x p₀ y),
      ContinuousLinearEquiv.symm_apply_apply]
  have hchart := iteratedCovariantDerivative_chart_symm_apply ψ hn hUo hUt Φ
    (fun y hy _ _ hw hwy v ↦
      D.leviCivitaConnection_chart_symm_apply hg hk hk0 x hUo hUt hw hy hwy v)
    (fun y hy _ _ _ hτ ↦ D.trivializationAt_powerConnection_chart_symm_apply hα hk hy
      (Filter.eventually_of_mem (hUo.mem_nhds hy) hτ))
    (σ := s) (f := fΦ) (fun _ _ ↦ rfl) hjk hzU (hUΦ z hzU) hfΦz u
  -- Move from `Φ` to the frame with the gauge `G`.
  rw [(hread.iteratedConnectionFDeriv j).eq_of_nhds,
    iteratedConnectionFDeriv_clm_apply (Filter.eventually_of_mem (hUo.mem_nhds hzU) fun y hy v w ↦
      (D.trivializationFrameChange_mul_trivializationConnectionField_apply hk hy v w).symm)
      hfΦz (Filter.eventually_of_mem (hUo.mem_nhds hzU) hgd) hΓ hA,
    compContinuousMultilinearMap_coe, Function.comp_apply, ← hchart,
    D.fibreEquiv_eq_trivializationFrameChange_mul hzU.2]
  simp only [G, c, T, Φ, ψ, p₀, smul_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]

end RescaledUnitaryCharts

end SymplecticGeometry

end
