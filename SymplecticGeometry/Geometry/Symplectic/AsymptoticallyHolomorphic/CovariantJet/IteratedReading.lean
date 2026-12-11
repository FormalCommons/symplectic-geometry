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
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedChart
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.Christoffel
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
coordinate `e` in `Φ` is `G(y) e = c(y) e`, for the smooth circle-valued function `c`, the `k`-th
power of the division of the two local sections of `P`. The connection reads in `Φ` as `d + A`,
with `A(y)(v) = G(y)⁻¹ ∘ (A₀(y)(v) ∘ G(y) + DG(y)(v))`, so that `G` carries `d + A` to `d + A₀`,
and `SymplecticGeometry.iteratedConnectionFDeriv_clm_apply` moves the iterated derivatives from
`Φ` to the frame.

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
  set Γ := christoffelSecondKind (D.associatedBilinFormInChart k x)
  set B := ball (0 : StdSpace ι) (ρ₀ * √k)
  set U := B ∩ (ψ.target ∩ ψ.symm ⁻¹' (trivializationAt Circle P p₀).baseSet)
  have hBt : B ⊆ ψ.target := D.ball_subset_target hk x
  have hUo : IsOpen U :=
    isOpen_ball.inter (ψ.isOpen_inter_preimage_symm (trivializationAt Circle P p₀).open_baseSet)
  have hUt : U ⊆ ψ.target := fun y hy ↦ hy.2.1
  have hUΦ : ∀ y ∈ U, ψ.symm y ∈ Φ.baseSet := fun y hy ↦ by
    rw [AssociatedBundle.baseSet_trivializationAt]; exact hy.2.2
  have hzU : z ∈ U := ⟨hz, hBt hz, mem_baseSet_trivializationAt Circle P p₀⟩
  -- The change of frame `c`, from the preferred local section to `D.frame k x`.
  set c : StdSpace ι → ℂ := fun y ↦
    ((division Circle (D.frame k x (ψ.symm y)) (localSection Circle P p₀ (ψ.symm y)) ^ k :
      Circle) : ℂ)
  have hc0 : ∀ y, c y ≠ 0 := fun y ↦ Circle.coe_ne_zero _
  have hc : ContDiffOn ℝ ∞ c U := by
    have hsymm : ContMDiffOn 𝓘(ℝ, StdSpace ι) I ∞ ψ.symm U :=
      ψ.symm.contMDiffOn.mono hUt
    have h1 : ContMDiffOn 𝓘(ℝ, StdSpace ι) (I.prod (𝓡 1)) ∞ (fun y ↦
        ManifoldTotalSpace.homeomorph Circle P ⟨ψ.symm y, D.frame k x (ψ.symm y)⟩) U :=
      (D.contMDiffOn_frame hk x).comp hsymm fun y hy ↦ Set.mem_image_of_mem _ hy.1
    have h2 : ContMDiffOn 𝓘(ℝ, StdSpace ι) (I.prod (𝓡 1)) ∞ (fun y ↦
        ManifoldTotalSpace.homeomorph Circle P
          ⟨ψ.symm y, localSection Circle P p₀ (ψ.symm y)⟩) U :=
      ((contMDiffOn_preferredSection (n := ∞) p₀).comp hsymm fun y hy ↦ hy.2.2).congr
        fun y _ ↦ by simp only [Function.comp_apply, preferredSection_def, localSection_def]
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiff_coe_sphere.comp_contMDiffOn ((h1.division h2).pow k)).congr fun y _ ↦ rfl
  -- The gauge `G` and its inverse `G'`.
  set T : 𝕃 k →L[ℝ] ℂ := (CharacterLine.toComplexReal _).toContinuousLinearMap
  set T' : ℂ →L[ℝ] 𝕃 k := (CharacterLine.toComplexReal _).symm.toContinuousLinearMap
  set G : StdSpace ι → 𝕃 k →L[ℝ] ℂ := fun y ↦ c y • T
  set G' : StdSpace ι → ℂ →L[ℝ] 𝕃 k := fun y ↦ T'.comp ((c y)⁻¹ • ContinuousLinearMap.id ℝ ℂ)
  have hG : ContDiffOn ℝ ∞ G U := hc.smul contDiffOn_const
  have hG' : ContDiffOn ℝ ∞ G' U :=
    contDiffOn_const.clm_comp ((hc.inv fun y _ ↦ hc0 y).smul contDiffOn_const)
  have hGG' : ∀ y w, G y (G' y w) = w := fun y w ↦ by
    simp [G, G', T, T', CharacterLine.toComplexReal_apply, CharacterLine.toComplexReal_symm_apply,
      ← mul_assoc, mul_inv_cancel₀ (hc0 y)]
  have hG'G : ∀ y e, G' y (G y e) = e := fun y e ↦ by
    apply (CharacterLine.toComplexReal (ContinuousMonoidHom.id Circle ^ (k : ℤ))).injective
    simp [G, G', T, T', CharacterLine.toComplexReal_apply, CharacterLine.toComplexReal_symm_apply,
      ← mul_assoc, inv_mul_cancel₀ (hc0 y)]
  -- The coordinate in the frame of a vector of coordinate `e` in `Φ` is `G y e`.
  have hfΦ : ∀ y ∈ U, ∀ e, D.fibreEquiv k x y (Φ.symm (ψ.symm y) e) = G y e := by
    intro y hy e
    rw [AssociatedBundle.trivializationAt_symm_eq_mk hy.2.2, fibreEquiv_def,
      PowerBundle.frameEquiv_apply_mk]
    simp only [G, T, c, smul_apply, ContinuousLinearEquiv.coe_coe,
      CharacterLine.toComplexReal_apply, Circle.coe_pow, zpow_natCast, smul_eq_mul]
    rfl
  have hreadΦ : ∀ {τ : Π y, PowerBundle P k y}, ∀ y ∈ U,
      D.reading k x τ y = G y (Φ.continuousLinearMapAt ℝ (ψ.symm y) (τ (ψ.symm y))) := by
    intro τ y hy
    rw [← hfΦ y hy, Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) (hUΦ y hy),
      Φ.symm_apply_apply_mk (hUΦ y hy), reading_def]
  -- The connection field in `Φ`.
  set A : StdSpace ι → StdSpace ι →L[ℝ] 𝕃 k →L[ℝ] 𝕃 k := fun y ↦
    (compL ℝ (𝕃 k) ℂ (𝕃 k) (G' y)).comp
      (((compL ℝ (𝕃 k) ℂ ℂ).flip (G y)).comp (modelConnectionField y) + fderiv ℝ G y)
  have hA : ∀ y v e, A y v e = G' y (modelConnectionField y v (G y e) + fderiv ℝ G y v e) :=
    fun y v e ↦ by simp [A]
  have hgauge : ∀ y v w,
      modelConnectionField y v (G y w) + fderiv ℝ G y v w = G y (A y v w) := fun y v w ↦ by
    rw [hA, hGG']
  -- The connection on `TM` in the chart.
  have hcovT : ∀ y ∈ U, ∀ {W : Π x : M, TangentSpace I x} {w : StdSpace ι → StdSpace ι},
      (∀ y' ∈ U, w y' = mfderiv I 𝓘(ℝ, StdSpace ι) ψ (ψ.symm y') (W (ψ.symm y'))) →
      DifferentiableAt ℝ w y → ∀ v : StdSpace ι,
      leviCivitaConnection I M W (ψ.symm y) (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y v) =
        mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y (fderiv ℝ w y v + Γ y v (w y)) :=
    fun y hy W w hw hwy v ↦
      D.leviCivitaConnection_chart_symm_apply hg hk hk0 x hUo hUt hw hy hwy v
  -- The connection on `L^k` in `Φ`.
  have hcov : ∀ y ∈ U, ψ.symm y ∈ Φ.baseSet → ∀ {τ : Π x : M, PowerBundle P k x}
      {h : StdSpace ι → 𝕃 k},
      (∀ y' ∈ U, h y' = Φ.continuousLinearMapAt ℝ (ψ.symm y') (τ (ψ.symm y'))) →
      DifferentiableAt ℝ h y → ∀ v : StdSpace ι,
      Φ.continuousLinearMapAt ℝ (ψ.symm y)
          (powerConnection α k τ (ψ.symm y) (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y v)) =
        fderiv ℝ h y v + A y v (h y) := by
    intro y hy hyΦ τ h hτ hh v
    have hGd : DifferentiableAt ℝ G y :=
      (hG.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)
    have hrd : D.reading k x τ =ᶠ[𝓝 y] fun y' ↦ G y' (h y') :=
      Filter.eventually_of_mem (hUo.mem_nhds hy) fun y' hy' ↦ by rw [hreadΦ y' hy', ← hτ y' hy']
    have hdiff : DifferentiableAt ℝ (D.reading k x τ) y :=
      (hGd.clm_apply hh).congr_of_eventuallyEq hrd
    have h1 := D.powerConnection_chart_symm_apply hα hk hy.1 hdiff v
    have h2 : D.fibreEquiv k x y
        (powerConnection α k τ (ψ.symm y) (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm y v)) =
          D.connectionReading k x τ y v := by
      rw [h1, fibreEquiv_mk]
      exact (CharacterLine.toComplex _).apply_symm_apply _
    rw [← hG'G y (Φ.continuousLinearMapAt ℝ _ _), ← hfΦ y hy,
      Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) hyΦ, Φ.symm_apply_apply_mk hyΦ, h2,
      connectionReading_def, modelConnection_apply_eq_fderiv_add, hrd.fderiv_eq,
      hrd.eq_of_nhds, fderiv_clm_apply hGd hh, hA]
    simp only [add_apply, ContinuousLinearMap.comp_apply, flip_apply, map_add, hG'G]
    abel
  -- The regularity of `Γ` and `A`, and the reading of `∇ʲ s` in `Φ`.
  set fΦ : StdSpace ι → 𝕃 k := fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y) (s (ψ.symm y))
  have hjk : ((j - 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hn : (∞ : ℕ∞ω) + 2 ≤ ∞ := le_of_eq (by norm_cast)
  have hΓ : ContDiffAt ℝ (j - 1 : ℕ) Γ z :=
    (((contDiffOn_of_mfderiv_symm_apply_eq ψ hn hUt hcovT).contDiffAt
      (hUo.mem_nhds hzU)).of_le hjk)
  have hAz : ContDiffAt ℝ (j - 1 : ℕ) A z := by
    have hW : U ∩ ψ.symm ⁻¹' Φ.baseSet ∈ 𝓝 z :=
      Filter.mem_of_superset (hUo.mem_nhds hzU) fun y hy ↦ ⟨hy, hUΦ y hy⟩
    exact ((contDiffOn_of_continuousLinearMapAt_symm_apply_eq ψ (le_of_eq (by norm_cast)) hUo
      hUt Φ hcov).contDiffAt hW).of_le hjk
  have hfΦz : ContDiffAt ℝ j fΦ z := by
    refine (((hG'.contDiffAt (hUo.mem_nhds hzU)).of_le (by exact_mod_cast le_top)).clm_apply
      hs).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hUo.mem_nhds hzU) fun y hy ↦ by
      simp only [fΦ]; rw [hreadΦ y hy, hG'G]
  have hchart := iteratedCovariantDerivative_chart_symm_apply ψ hn hUo hUt Φ hcovT hcov
    (σ := s) (f := fΦ) (fun _ _ ↦ rfl) hjk hzU (hUΦ z hzU) hfΦz u
  -- Move from `Φ` to the frame with the gauge `G`.
  have hread : D.reading k x s =ᶠ[𝓝 z] fun y ↦ G y (fΦ y) :=
    Filter.eventually_of_mem (hUo.mem_nhds hzU) fun y hy ↦ hreadΦ y hy
  have hgd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ G y :=
    Filter.eventually_of_mem (hUo.mem_nhds hzU) fun y hy ↦
      (hG.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)
  rw [(hread.iteratedConnectionFDeriv j).eq_of_nhds,
    iteratedConnectionFDeriv_clm_apply (.of_forall fun y ↦ hgauge y) hfΦz hgd hΓ hAz,
    compContinuousMultilinearMap_coe, Function.comp_apply, ← hchart, ← hfΦ z hzU,
    Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) (hUΦ z hzU),
    Φ.symm_apply_apply_mk (hUΦ z hzU)]

end RescaledUnitaryCharts

end SymplecticGeometry

end
