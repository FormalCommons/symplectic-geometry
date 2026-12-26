/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChart
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.PeriodicFamily
import SymplecticGeometry.Geometry.Symplectic.Darboux.Loop
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChartStructure
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.SecondOrder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndEnergy
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.StationaryCutoff
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Exists
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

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
* `exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`, in the namespace
  `SymplecticGeometry.Floer`:
  if moreover `γ 0` is a nondegenerate fixed point of the time-one map, then `v`, its first and
  its second derivatives are at most `C e^{-κ' s}` for `s` large, for some `κ' > 0`.
* `exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`,
  in the namespace `SymplecticGeometry.Floer`: for `J₀` compatible with `ω`, the same decay
  with `ψ` and `κ` constructed rather than given. The loop of unitary frames is
  `SymplecticGeometry.exists_isUnitaryLoopFrame`, and the Darboux family along it is
  `TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq`.

The proof assembles results of the library: the inversion of the chart family along the end,
`SymplecticGeometry.exists_contDiffOn_eq_apply_of_tendsto_atTop`; Floer's equation and the energy
density in the charts, `SymplecticGeometry.Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff`
and `SymplecticGeometry.Floer.floerEnergyDensity_loopChart`; the finite energy of the end,
`SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc_of_tames`; and the structure
at `0`, `SymplecticGeometry.IsUnitaryLoopFrame.transport_symm_apply_eq_I_smul`.

The decay follows from Tau Ceti's vector-space theorem
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`,
applied to `v` on a small closed ball `K` about `0` with the structure
`SymplecticGeometry.Floer.loopChartAlmostComplexStructure`, tamed on `K`; the second derivatives
then follow from `SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_le_exp_of_floer`. Tau Ceti's
theorem wants a Hamiltonian smooth on all of `ℝ × F`, so `H_t ∘ κ t - K_t` is first cut off by
`TauCeti.SymplecticForm.exists_contDiff_eqOn_ball_forall_periodic_eq_zero`, which also leaves `0`
as its only periodic orbit in `K`, isolated and nondegenerate. The nondegeneracy of `0` that this
asks for is that of `γ`, carried to the charts by
`SymplecticGeometry.Floer.isNondegenerateFixedPt_timeDependentFlowOf_iff_loopChart` for a first
cutoff of `H_t ∘ κ t - K_t`, smooth on all of `ℝ × F`, by Tau Ceti's
`ContDiffOn.exists_contDiff_eventually_eq_prod_univ`. The orbit that Tau Ceti's theorem gives is
`0`, since `v` tends to `0`.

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
    have hE := integrableOn_floerEnergyDensity_Ici_prod_Icc_of_tames hω hH hHper hJ₀ hu hu1
      (s₀ := a₁) ha₁ γ hlim
    refine (hE.mono_set (prod_mono (Ioi_subset_Ici (le_max_right _ _)) subset_rfl)).congr_fun
      ?_ (measurableSet_Ioi.prod measurableSet_Icc)
    rintro ⟨s, t⟩ ⟨hs, -⟩
    rw [← ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hloc (s, t) (ha s hs))]
    exact floerEnergyDensity_loopChart hω.isClosed isOpen_ball hU₀ hκ hinv hκω hσ
      (hvU (s, t) (ha s hs)) (hvd (s, t) (ha s hs)) (hHd _ _)
      (H' := fun t x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x) EventuallyEq.rfl

/-- **Exponential `C²` decay of a Floer half-cylinder read in a periodic family of Darboux
charts.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_loopChart_floer_of_tendsto_orbit_atTop`, let moreover `γ 0` be a
nondegenerate fixed point of the time-one map of `X_H`. Then for every `r ∈ (0, ρ]` there are `a`
and `v`, smooth on `Ioi a ×ˢ univ` and of period one in `t`, with `‖v (s, t)‖ < r` and
`u (s, t) = κ (t, v (s, t))` for `s > a`, and constants `κ' > 0` and `C` such that
`‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{-κ' s}` for all `s > a` and all `t`. -/
theorem exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0))
    {ψ : ℝ → F →L[ℝ] E} (hψ : IsUnitaryLoopFrame ω J₀ γ.val ψ) {ρ : ℝ} {κ : ℝ × F → M}
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ ball 0 ρ))
    (hκper : ∀ t y, κ (t + 1, y) = κ (t, y)) (hκγ : ∀ t, κ (t, 0) = γ.val t)
    (hκψ : ∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = ψ t)
    (hκinj : ∀ t, InjOn (fun y ↦ κ (t, y)) (ball 0 ρ))
    (hκω : ∀ t, (imInnerSymplecticForm F).constSmooth.IsSymplecticMapOn ω
      (fun y ↦ κ (t, y)) (ball 0 ρ))
    {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi a ×ˢ univ) ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ s > a, ∀ t, ‖v (s, t)‖ < r ∧ u (s, t) = κ (t, v (s, t))) ∧
      ∃ κ' > 0, ∃ C, ∀ s > a, ∀ t,
        ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
          C * Real.exp (-(κ' * s)) := by
  set ω₀ := imInnerSymplecticForm F
  set σ : F [⋀^Fin 2]→L[ℝ] ℝ := ω₀.constSmooth.val 0
  have hσ : ∀ a b, σ ![a, b] = ω₀ a b := fun a b ↦ ω₀.constSmooth_val_apply_pair 0 a b
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E :=
    (hψ.isInvertible 0).toContinuousLinearEquiv.toLinearEquiv.finrank_eq
  have hinv : ∀ t, ∀ y ∈ ball (0 : F) ρ,
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible := fun t _ hy ↦
    (hκω t).isInvertible_mfderiv ω₀.isNondegenerate_constSmooth hdim hy
  have hU₀ : StarConvex ℝ 0 (ball (0 : F) ρ) := (convex_ball 0 ρ).starConvex (mem_ball_self hρ)
  have hHd (t : ℝ) (x : M) : MDifferentiableAt I 𝓘(ℝ) (H t) x :=
    hH.curry_right.mdifferentiable (by simp) x
  -- the Hamiltonian `H'` read in the charts, smooth on the ball
  set H₁ : ℝ → F → ℝ := fun t x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x
  have hH₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry H₁) (univ ×ˢ ball 0 ρ) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × F ↦ H q.1 (κ q)) (univ ×ˢ ball 0 ρ) := by
      have := hH.comp_contMDiffOn (contMDiffOn_fst.prodMk hκ)
      exact (contMDiffOn_prod_modelWithCornersSelf_iff.1 this).contDiffOn
    exact h1.sub (contDiffOn_loopChartHamiltonian isOpen_ball (convex_ball 0 ρ)
      (mem_ball_self hρ) hκ hinv fun t _ hy ↦ ((hκω t).mpullback_apply hy).trans
        (SymplecticForm.constSmooth_val_eq hσ _))
  -- `0` is a stationary orbit of `H'`
  have hγd (t : ℝ) := (mem_periodicSolutions.1 γ.property).1 t
  have hX₁0 (t : ℝ) : ω₀.hamiltonianVectorField (H₁ t) 0 = 0 := by
    refine hamiltonianVectorField_eq_zero_of_hasMFDerivAt_loopChart hω.isClosed isOpen_ball hU₀
      hκ hinv hκω hσ (mem_ball_self hρ) ?_ (hHd _ _) EventuallyEq.rfl
    have h : (fun s ↦ κ (s, 0)) = γ.val := funext hκγ
    rw [h, hκγ]
    exact hγd t
  -- a first cutoff of `H'`, smooth everywhere, to read the nondegeneracy of `γ` in the charts
  have hH₁per (x : F) : Periodic (fun t ↦ H₁ t x) 1 := fun t ↦ by
    simp only [H₁, hHper t, hκper, periodic_loopChartHamiltonian σ hκper t]
  obtain ⟨g, hg, hgeq, hgper⟩ := ContDiffOn.exists_contDiff_eventually_eq_prod_univ
    (f := fun p : F × ℝ ↦ H₁ p.2 p.1) (G := ℝ)
    (hH₁.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun p (hp : p ∈ ball (0 : F) ρ ×ˢ univ) ↦ ⟨mem_univ _, hp.1⟩)
    (isCompact_closedBall 0 (ρ / 2)) isOpen_ball (closedBall_subset_ball (half_lt_self hρ))
  set Hχ : ℝ → F → ℝ := fun t x ↦ g (x, t)
  have hHχ : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hχ) := hg.comp (contDiff_snd.prodMk contDiff_fst)
  have hHχeq (t : ℝ) (x : F) (hx : x ∈ ball (0 : F) (ρ / 2)) : Hχ t =ᶠ[𝓝 x] H₁ t := by
    filter_upwards [hgeq x (ball_subset_closedBall hx)] with y hy using hy t
  have hXχ (t : ℝ) (x : F) (hx : x ∈ ball (0 : F) (ρ / 2)) :
      ω₀.hamiltonianVectorField (Hχ t) x = ω₀.hamiltonianVectorField (H₁ t) x :=
    ω₀.hamiltonianVectorField_congr_of_eventuallyEq (hHχeq t x hx)
  have hρ2 : (0 : F) ∈ ball (0 : F) (ρ / 2) := mem_ball_self (by positivity)
  have hhalf : ball (0 : F) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have hndχ : ∀ w : F, dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (Hχ t)) 0) 1 w = w → w = 0 := by
    refine (isNondegenerateFixedPt_timeDependentFlowOf_iff_loopChart hω.isClosed isOpen_ball
      ((convex_ball 0 (ρ / 2)).starConvex hρ2) (hκ.mono (prod_mono subset_rfl hhalf))
      (fun t y hy ↦ hinv t y (hhalf hy)) (fun t ↦ (hκω t).mono hhalf) hσ
      (fun z ↦ by simpa using hκper 0 z) ?_ ?_ hHd
      (fun t x hx ↦ hHχeq t x hx) hρ2 (γ := γ.val) hγd hκγ).1 hnd
    · exact hω.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
        (hH.of_le (by simp))
    · exact contMDiff_tangentBundle_mk_modelSpace contMDiff_snd
        (contMDiff_prod_modelWithCornersSelf_iff.2 (contMDiff_iff_contDiff.2
          (ω₀.contDiff_hamiltonianVectorField_uncurry (n := 1)
          (hHχ.of_le (by simp)))))
  -- the cut-off Hamiltonian `H''` of Tau Ceti's theorem, whose only orbit near `0` is `0`
  have hX0χ (t : ℝ) : ω₀.hamiltonianVectorField (Hχ t) 0 = 0 := (hXχ t 0 hρ2).trans (hX₁0 t)
  have hHχper : Periodic Hχ 1 := fun t ↦ funext fun x ↦ hgper 1 hH₁per x t
  obtain ⟨r₂, hr₂, hr₂ρ, H₂, hH₂, hH₂per, ⟨r', hr', hH₂eq⟩, hiso₂, hnd₂, -⟩ :=
    SymplecticForm.exists_contDiff_eqOn_ball_forall_periodic_eq_zero ω₀ (n := (⊤ : ℕ∞))
      (by simp) (half_pos hρ) hHχ.contDiffOn hHχper hX0χ hndχ
  -- near `closedBall 0 r₂`, the Hamiltonian fields of `H''` and `H'` agree
  have hX₂ (t : ℝ) (x : F) (hx : ‖x‖ < min r' (ρ / 2)) :
      ω₀.hamiltonianVectorField (H₂ t) x = ω₀.hamiltonianVectorField (H₁ t) x := by
    have hx' : x ∈ ball (0 : F) (min r' (ρ / 2)) := mem_ball_zero_iff.2 hx
    refine (ω₀.hamiltonianVectorField_congr_of_eventuallyEq ?_).trans
      (hXχ t x (ball_subset_ball (min_le_right _ _) hx'))
    filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    exact hH₂eq (x := (t, y)) ⟨mem_univ t, ball_subset_ball (min_le_left _ _) hy⟩
  -- the structure `J₀` pulled back along the charts, tamed near `0`
  have hJ'0 (t : ℝ) :
      loopChartAlmostComplexStructure I J₀ κ t 0 = AlmostComplexStructure.ofComplexModule F := by
    ext w
    refine (congrArg (fun J : AlmostComplexStructure F ↦ J w)
      (loopChartAlmostComplexStructure_of_isInvertible J₀ (hinv t 0 (mem_ball_self hρ)))).trans
      ((?_ : _ = Complex.I • w).trans (AlmostComplexStructure.ofComplexModule_apply w).symm)
    exact hψ.transport_symm_apply_eq_I_smul (hκγ t).symm _ (fun y ↦
      ((hinv t 0 (mem_ball_self hρ)).toContinuousLinearEquiv_apply y).trans
        (congrArg (· y) (hκψ t))) w
  obtain ⟨r₁, hr₁, hr₁ρ, hJ'tame⟩ :=
    exists_forall_imInnerSymplecticForm_tames_loopChartAlmostComplexStructure J₀ hρ one_ne_zero
      hκ hinv hκper hJ'0
  have hJ'c := contDiffOn_loopChartAlmostComplexStructure J₀ isOpen_ball hκ hinv
  -- read the end of `u` in the charts, on a ball small for all the above
  set ρ' := min r (min r₁ r₂)
  have hρ' : 0 < ρ' := lt_min hr (lt_min hr₁ hr₂)
  have hρ'r : ρ' ≤ r := min_le_left _ _
  have hρ'r₁ : ρ' ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'r₂ : ρ' ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall (x : F) (hx : ‖x‖ ≤ ρ') : ‖x‖ < min r' (ρ / 2) :=
    hx.trans_lt (lt_min (hρ'r₂.trans_lt hr') (hρ'r₂.trans_lt hr₂ρ))
  obtain ⟨a, v, hvs, hvp, hvκ, hvfl, hvE, hv0, -⟩ :=
    exists_loopChart_floer_of_tendsto_orbit_atTop hω hH hHper hJ₀ hu hu1 hfl γ hlim hψ hκ hκper
      hκγ hκψ hκinj hκω hσ hρ' (hρ'r.trans hrρ)
  have hPF (z : ℝ × ℝ) (hz : ‖v z‖ ≤ ρ') :
      ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H₂ w.2) v z =
        ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v z :=
    ContinuousLinearMap.ext fun b ↦ by
      simp only [SymplecticForm.perturbedFDeriv_apply, hX₂ z.2 _ (hsmall _ hz)]
  have hvle (z : ℝ × ℝ) (hz : a < z.1) : ‖v z‖ ≤ ρ' := (hvκ z.1 hz z.2).1.le
  have hfloer (z : ℝ × ℝ) (hz : a < z.1) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (loopChartAlmostComplexStructure I J₀ κ z.2 (v z))
        (ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H₂ w.2) v z : ℝ × ℝ →ₗ[ℝ] F) := by
    obtain ⟨hinv', h⟩ := hvfl z.1 hz z.2
    rw [loopChartAlmostComplexStructure_of_isInvertible J₀ hinv', hPF z (hvle z hz)]
    exact h
  -- Tau Ceti's theorem: exponential decay in `C¹` towards an orbit, which is `0`
  have hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₂ w.2) v z) ≠ ⊤ := by
    have hint : IntegrableOn (ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₂ w.2) v)
        (Ioi a ×ˢ Icc 0 1) := by
      refine hvE.congr_fun (fun z hz ↦ ?_) (measurableSet_Ioi.prod measurableSet_Icc)
      rw [SymplecticForm.floerEnergyDensity_def, SymplecticForm.floerEnergyDensity_def,
        hPF z (hvle z hz.1)]
    exact ne_top_of_le_ne_top hint.2.ne (lintegral_mono fun z ↦ Real.ofReal_le_eNorm _)
  let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  obtain ⟨x, hxper, hx, κ', hκ', C, hdec⟩ :=
    SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp
      (ω := ω₀) (H := H₂) (W := univ ×ˢ ball 0 ρ)
      (J := loopChartAlmostComplexStructure I J₀ κ) (K := closedBall 0 ρ') (u := v) (a := a)
      (hH₂.of_le (by simp)) hH₂per (isOpen_univ.prod isOpen_ball) (hJ'c.of_le (by simp))
      (periodic_loopChartAlmostComplexStructure J₀ hκper) (isCompact_closedBall 0 ρ')
      (prod_mono subset_rfl (closedBall_subset_ball (hρ'r₁.trans_lt hr₁ρ)))
      (fun t y hy ↦ hJ'tame t y (closedBall_subset_closedBall hρ'r₁ hy))
      (hvs.of_le (by simp)) (fun s _ t ↦ hvp s t)
      (fun s hs t ↦ mem_closedBall_zero_iff.2 (hvle (s, t) hs))
      (fun z hz ↦ hfloer z hz.1) hE
      (fun y hyper hy hyK ↦ hiso₂ y hyper hy fun t ↦ closedBall_subset_closedBall hρ'r₂ (hyK t))
      (fun y hyper hy hyK ↦ hnd₂ y hyper hy fun t ↦ closedBall_subset_closedBall hρ'r₂ (hyK t))
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ'
  obtain rfl : x = 0 := by
    funext t
    have h1 : Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) (hdec.mono fun s hs ↦
          (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t)) hexp)
    have h2 : Tendsto (fun s ↦ v (s, t)) atTop (𝓝 0) :=
      Metric.tendsto_nhds.2 fun ε hε ↦ (hv0 ε hε).mono fun s hs ↦ by
        simpa only [dist_zero_right] using hs t
    exact tendsto_nhds_unique h1 h2
  have hX₂0 (t : ℝ) : ω₀.hamiltonianVectorField (H₂ t) 0 = 0 :=
    (hX₂ t 0 (hsmall 0 (by simpa using hρ'.le))).trans (hX₁0 t)
  have hdec' : ∀ᶠ s in atTop, ∀ t,
      ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ' * s)) := by
    simpa only [Pi.zero_apply, sub_zero, hX₂0, ContinuousLinearMap.smulRight_zero] using hdec
  obtain ⟨a₂, ha₂⟩ := eventually_atTop.1 hdec'
  -- `SecondOrder.lean` bounds the second derivatives at the same rate
  set a' := max a a₂
  have ha' (s : ℝ) (hs : a' < s) : a < s := (le_max_left _ _).trans_lt hs
  obtain ⟨C', hC'⟩ := exists_norm_fderiv_fderiv_le_exp_of_floer
    (J' := loopChartAlmostComplexStructure I J₀ κ)
    (X' := fun p ↦ ω₀.hamiltonianVectorField (H₂ p.1) p.2) (v := v) (a := a') hρ' hκ'
    ((hJ'c.of_le (by simp)).mono
      (prod_mono subset_rfl (ball_subset_ball (hρ'r₁.trans hr₁ρ.le))))
    (ω₀.contDiff_hamiltonianVectorField_uncurry (n := 3) (hH₂.of_le (by simp))).contDiffOn
    (fun t _ ↦ by rw [periodic_loopChartAlmostComplexStructure J₀ hκper t])
    (fun t _ ↦ by simp only [hH₂per t]) (fun t w ↦ by
      rw [hJ'0 t]; exact AlmostComplexStructure.ofComplexModule_apply w)
    (hvs.mono (prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl)) hvp
    (fun s t hs ↦ by
      have h := (ω₀.isComplexLinearMap_perturbedFDeriv_iff _ _ _ v (s, t)).1
        (hfloer (s, t) (ha' s hs))
      simpa [stdComplexLineReal, stdComplexLineImag, SymplecticForm.hamiltonianVectorField_const]
        using h)
    (fun s t hs ↦ ha₂ s (le_max_right _ _ |>.trans hs.le) t)
  refine ⟨a' + 1, v, hvs.mono (prod_mono (Ioi_subset_Ioi (by linarith [le_max_left a a₂]))
    subset_rfl), hvp, fun s hs t ↦ ?_, κ', hκ', C + C', fun s hs t ↦ ?_⟩
  · have h := hvκ s (ha' s (by linarith)) t
    exact ⟨h.1.trans_le hρ'r, h.2⟩
  · rw [add_mul]
    exact add_le_add (ha₂ s ((le_max_right a a₂).trans (by linarith)) t) (hC' s t hs.le)

/-- **Exponential `C²` decay of a Floer half-cylinder in a periodic family of Darboux charts.**
Let `ω`, `H`, `u` and `γ` be as in the theorem above,
`exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`, with `γ 0` a
nondegenerate fixed point of the time-one map of `X_H`, but with `J₀` compatible with `ω`
rather than only tamed, and without `ψ`, `κ` and `r`. Let `F` be a finite-dimensional complex
inner product space of the real dimension of `M`. Then there are `ρ > 0`, a loop of unitary
frames `ψ` along `γ`, and `κ : ℝ × F → M`, smooth on `univ ×ˢ ball 0 ρ`, of period one in `t`,
with `κ (t, 0) = γ t` and `d κ_t (0) = ψ t`, each `κ t` injective on the ball with open image
there and symplectic there from `Im ⟪·, ·⟫` to `ω`; and there are `a` and `v`, smooth on
`Ioi a ×ˢ univ` and of period one in `t`, with `‖v (s, t)‖ < ρ` and `u (s, t) = κ (t, v (s, t))`
for `s > a`, and constants `κ' > 0` and `C` such that
`‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{-κ' s}` for all `s > a` and all `t`. -/
theorem exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0))
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ρ > 0, ∃ ψ : ℝ → F →L[ℝ] E, IsUnitaryLoopFrame ω J₀ γ.val ψ ∧ ∃ κ : ℝ × F → M,
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ ball 0 ρ) ∧
      (∀ t y, κ (t + 1, y) = κ (t, y)) ∧ (∀ t, κ (t, 0) = γ.val t) ∧
      (∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = ψ t) ∧
      (∀ t, InjOn (fun y ↦ κ (t, y)) (ball 0 ρ)) ∧
      (∀ t, IsOpen ((fun y ↦ κ (t, y)) '' ball 0 ρ)) ∧
      (∀ t, (imInnerSymplecticForm F).constSmooth.IsSymplecticMapOn ω
        (fun y ↦ κ (t, y)) (ball 0 ρ)) ∧
      ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi a ×ˢ univ) ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        (∀ s > a, ∀ t, ‖v (s, t)‖ < ρ ∧ u (s, t) = κ (t, v (s, t))) ∧
        ∃ κ' > 0, ∃ C, ∀ s > a, ∀ t,
          ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
            C * Real.exp (-(κ' * s)) := by
  obtain ⟨-, hγp⟩ := mem_periodicSolutions.1 γ.property
  -- a loop of unitary frames along `γ`
  obtain ⟨ψ, hψ⟩ := exists_isUnitaryLoopFrame hω.isClosed hJ₀
    (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (H t))
    (fun t ↦ (hH.curry_right).of_le (by simp)) (fun t ↦ by simp only [hHper t])
    (hω.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hH.of_le (by simp)))
    γ.property hF
  -- a periodic family of Darboux charts with derivative `ψ` along `γ`
  obtain ⟨ρ, hρ, κ, hκ, hκper, hκγ, hκψ, hκinj, hκopen, hκω⟩ :=
    hω.isClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq (imInnerSymplecticForm F)
      (γ := γ.val) (Φ := ψ) hγp hψ.periodic hψ.contMDiff
      (fun t ↦ by
        obtain ⟨e, he⟩ := hψ.isInvertible t
        rw [← he]
        exact e.bijective)
      (fun t v w ↦ by
        have h := hψ.isSymplecticFrame.apply_apply t v w
        -- `h` reads `ψ t` through `toContinuousLinearEquiv`, into the tangent space
        exact (congrArg₂ (ω.eval₂ (γ.val t)) ((hψ.isInvertible t).toContinuousLinearEquiv_apply v)
          ((hψ.isInvertible t).toContinuousLinearEquiv_apply w)).symm.trans h)
  obtain ⟨a, v, hvs, hvp, hvκ, hdec⟩ :=
    exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop hω hH hHper
      hJ₀.tames hu hu1 hfl γ hlim hnd hψ hκ hκper hκγ hκψ hκinj hκω hρ le_rfl
  exact ⟨ρ, hρ, ψ, hψ, κ, hκ, hκper, hκγ, hκψ, hκinj, hκopen, hκω, a, v, hvs, hvp, hvκ, hdec⟩

end SymplecticGeometry.Floer

end
