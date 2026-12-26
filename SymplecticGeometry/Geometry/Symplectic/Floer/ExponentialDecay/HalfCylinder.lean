/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChart
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndEnergy
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.PeriodicFamily
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Topology.Homotopy.CylinderLoopHomotopy
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# A Floer half-cylinder read in a periodic family of Darboux charts

Let `u` be a smooth Floer half-cylinder in a closed symplectic manifold `(M, ω)`, for a smooth
Hamiltonian `H` of period one and a fixed smooth almost complex structure `J₀` tamed by `ω`,
whose loops converge at `+∞` to a periodic orbit `γ`. Let `ψ` be a loop of unitary frames along
`γ` (`SymplecticGeometry.IsUnitaryLoopFrame`), and `κ` a periodic family of Darboux charts along
`γ` on a ball of radius `ρ` in `F`, with `d κ_t (0) = ψ t`, as
`TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq` (`Darboux/Loop.lean`)
gives it for `ψ`. This file reads the end of `u` in these charts: for every `r ∈ (0, ρ]` and
`s` large, `u (s, t) = κ (t, v (s, t))` with `v` smooth, of period one in `t`, of norm less than
`r`, tending to `0` uniformly in `t`, solving Floer's equation in `F` for the structure `J₀`
pulled back along `κ t` and the Hamiltonian `H_t ∘ κ t - K_t`, and of finite Floer energy; and
the pulled-back structure is multiplication by `Complex.I` at `0`. This is the first step of the
exponential decay of `u` towards `γ` (see [Salamon1999], Lecture 2).

## Main results

* `SymplecticGeometry.Floer.exists_loopChart_floer_of_tendsto_orbit_atTop`: the statement above.

The proof assembles results of the library: the inversion of the chart family along the end,
`SymplecticGeometry.exists_contDiffOn_eq_apply_of_tendsto_atTop`; Floer's equation and the energy
density in the charts, `SymplecticGeometry.Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff`
and `SymplecticGeometry.Floer.floerEnergyDensity_loopChart`; the finite energy of the end,
`SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc`, applied as in the proof
of `SymplecticGeometry.Floer.tendstoLoopC1_of_floer_of_tendsto_orbit_atTop`; and the structure at
`0`, `SymplecticGeometry.IsUnitaryLoopFrame.transport_symm_apply_eq_I_smul`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2.
-/

public section

open Set Function Filter Topology Metric MeasureTheory TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- **A Floer half-cylinder read in a periodic family of Darboux charts.** Let `ω` be a
symplectic form on a closed manifold `M`, `H` a smooth Hamiltonian of period one, `J₀` a smooth
almost complex structure tamed by `ω`, and `u` a smooth map of period one in `t`, solving Floer's
equation `∂ₛu + J₀ (∂ₜu - X_{H_t}(u)) = 0` for `s` large, with `u (s, t') → γ t` as `s → ∞` and
`t' → t`, for a periodic orbit `γ` of `X_H`. Let `ψ` be a loop of unitary frames along `γ` for
`ω` and `J₀`, and `κ` a family smooth on `univ ×ˢ ball 0 ρ`, of period one in `t`, with
`κ (t, 0) = γ t` and `d κ_t (0) = ψ t`, each `κ t` injective on the ball and symplectic there from
`Im ⟪·, ·⟫` to `ω`. Let `σ` be `Im ⟪·, ·⟫` as an alternating map, `K_t` the correcting Hamiltonian
`loopChartHamiltonian I σ κ t` and `H'_t = H_t ∘ κ t - K_t`. Then for every `r ∈ (0, ρ]` there
are `a` and `v`, smooth on `Ioi a ×ˢ univ` and of period one in `t`, such that for `s > a`:
`‖v (s, t)‖ < r` and `u (s, t) = κ (t, v (s, t))`; `v` solves Floer's equation in `F` for `H'`
and the structure `J₀` pulled back along `κ t`; the Floer energy density of `v` is integrable on
`Ioi a ×ˢ Icc 0 1`; `v (s, t) → 0` uniformly in `t` as `s → ∞`; and the structure `J₀` pulled back
along `κ t` at `0` is multiplication by `Complex.I`. -/
theorem exists_loopChart_floer_of_tendsto_orbit_atTop
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    {ψ : ℝ → F →L[ℝ] E} (hψ : IsUnitaryLoopFrame ω J₀ γ.val ψ) {ρ : ℝ} {κ : ℝ × F → M}
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ ball 0 ρ))
    (hκper : ∀ t y, κ (t + 1, y) = κ (t, y)) (hκγ : ∀ t, κ (t, 0) = γ.val t)
    (hκψ : ∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = ψ t)
    (hκinj : ∀ t, InjOn (fun y ↦ κ (t, y)) (ball 0 ρ))
    (hκω : ∀ t, (imInnerSymplecticForm F).constSmooth.IsSymplecticMapOn ω
      (fun y ↦ κ (t, y)) (ball 0 ρ))
    {σ : F [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ∀ a b, σ ![a, b] = imInnerSymplecticForm F a b)
    {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi a ×ˢ univ) ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ s > a, ∀ t, ‖v (s, t)‖ < r ∧ u (s, t) = κ (t, v (s, t))) ∧
      (∀ s > a, ∀ t, ∃ hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) (v (s, t))).IsInvertible,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((J₀.almostComplexStructureAt (κ (t, v (s, t)))).transport
            hinv.toContinuousLinearEquiv.toLinearEquiv.symm)
          ((imInnerSymplecticForm F).perturbedFDeriv (fun _ _ ↦ 0)
            (fun w x ↦ H w.2 (κ (w.2, x)) - loopChartHamiltonian I σ κ w.2 x) v (s, t) :
            ℝ × ℝ →ₗ[ℝ] F)) ∧
      IntegrableOn ((imInnerSymplecticForm F).floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ H w.2 (κ (w.2, x)) - loopChartHamiltonian I σ κ w.2 x) v)
        (Ioi a ×ˢ Icc 0 1) ∧
      (∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖v (s, t)‖ < ε) ∧
      ∀ t, ∀ hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0).IsInvertible, ∀ w : F,
        (J₀.almostComplexStructureAt (κ (t, 0))).transport
          hinv.toContinuousLinearEquiv.toLinearEquiv.symm w = Complex.I • w := by
  have hn := hω.isNondegenerate
  have hρ : 0 < ρ := hr.trans_le hrρ
  -- each `κ t` has invertible differential on the ball, being symplectic between spaces of the
  -- same dimension
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E :=
    (hψ.isInvertible 0).toContinuousLinearEquiv.toLinearEquiv.finrank_eq
  have hinv : ∀ t, ∀ y ∈ ball (0 : F) ρ,
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible := fun t _ hy ↦
    (hκω t).isInvertible_mfderiv (imInnerSymplecticForm F).isNondegenerate_constSmooth hdim hy
  have hU₀ : StarConvex ℝ 0 (ball (0 : F) ρ) := (convex_ball 0 ρ).starConvex (mem_ball_self hρ)
  have hHd (t : ℝ) (x : M) : MDifferentiableAt I 𝓘(ℝ) (H t) x :=
    hH.curry_right.mdifferentiable (by simp) x
  -- the inversion of `κ` along the end, and the start of Floer's equation
  obtain ⟨a₀, v, hvs, hvp, hvκ, hv0⟩ := exists_contDiffOn_eq_apply_of_tendsto_atTop hκ hκper hκγ
    hκinj hinv hu (fun s t ↦ hu1 (s, t)) hlim hr hrρ
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.1 hfl
  -- beyond `a₀`, `u` is `κ (t, v)` near each point, and `v` is differentiable with values in the
  -- ball
  have hloc (z : ℝ × ℝ) (hz : a₀ < z.1) : (fun w ↦ κ (w.2, v w)) =ᶠ[𝓝 z] u := by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hz] with w hw
    exact (hvκ w.1 hw w.2).2.symm
  have hvd (z : ℝ × ℝ) (hz : a₀ < z.1) : DifferentiableAt ℝ v z :=
    (hvs.differentiableOn (by simp)).differentiableAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
  have hvU (z : ℝ × ℝ) (hz : a₀ < z.1) : v z ∈ ball (0 : F) ρ :=
    mem_ball_zero_iff.2 ((hvκ z.1 hz z.2).1.trans_le hrρ)
  have ha (s : ℝ) (hs : max a₀ a₁ < s) : a₀ < s := (le_max_left _ _).trans_lt hs
  refine ⟨max a₀ a₁, v, hvs.mono (prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl), hvp,
    fun s hs t ↦ hvκ s (ha s hs) t, fun s hs t ↦ ⟨hinv t _ (hvU (s, t) (ha s hs)), ?_⟩, ?_, hv0,
    fun t hinv' w ↦ hψ.transport_symm_apply_eq_I_smul (hκγ t).symm _
      (fun y ↦ (hinv'.toContinuousLinearEquiv_apply y).trans (congrArg (· y) (hκψ t))) w⟩
  · -- Floer's equation for `v`, read off that for `u`
    have hJ := ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq (fun _ _ ↦ 0)
      (fun w ↦ H w.2) (J := J₀.almostComplexStructureAt) (hloc (s, t) (ha s hs))
      (ha₁ s ((le_max_right _ _).trans hs.le) t)
    exact (isComplexLinearMap_perturbedFDeriv_loopChart_iff hω.isClosed isOpen_ball hU₀ hκ hinv
      hκω hσ (hvU (s, t) (ha s hs)) (hvd (s, t) (ha s hs)) (hHd _ _)
      (H' := fun t x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x) EventuallyEq.rfl _).1 hJ
  · -- the energy of `v` is that of `u`, finite by the convergence to the orbit
    have hXt : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun r : ℝ × M ↦
        (⟨r.2, ω.hamiltonianVectorField (H r.1) r.2⟩ : TangentBundle I M)) :=
      hn.contMDiff_hamiltonianVectorField_uncurry (by simp) (hH.of_le (by simp))
    have hE := integrableOn_floerEnergyDensity_Ici_prod_Icc hω hHper
      (fun _ ↦ hH.curry_right.of_le (by simp))
      (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hXt.of_le one_le_two))
      hXt (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const J₀ α
        (n := 0)).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun _ _ y ↦ hn.tames_iff.1 hJ₀ y) (hu.of_le (by simp)) hu1 (s₀ := a₁)
      (fun s hs t _ ↦ ha₁ s hs t) γ
      (tendsto_cylinderLoops_of_forall_tendsto hu.continuous fun t ↦ by simpa using hlim t)
    refine (hE.mono_set (prod_mono (Ioi_subset_Ici (le_max_right _ _)) subset_rfl)).congr_fun
      ?_ (measurableSet_Ioi.prod measurableSet_Icc)
    rintro ⟨s, t⟩ ⟨hs, -⟩
    rw [← ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hloc (s, t) (ha s hs))]
    exact floerEnergyDensity_loopChart hω.isClosed isOpen_ball hU₀ hκ hinv hκω hσ
      (hvU (s, t) (ha s hs)) (hvd (s, t) (ha s hs)) (hHd _ _)
      (H' := fun t x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x) EventuallyEq.rfl

end SymplecticGeometry.Floer

end
