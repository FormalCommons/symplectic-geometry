/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChart.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
public import SymplecticGeometry.Geometry.Symplectic.Darboux.Loop
import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.PeriodicFamily
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChart.Structure
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.HigherOrder
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.SecondOrder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndEnergy
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.StationaryCutoff
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.TimeDependentFlow
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Exists
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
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
* `exists_loopChart_floer_of_tendsto_orbit_atBot` and
  `exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot`: the same two at
  `-∞`, in the same given charts `κ`, for `s < a`, with the bound `C e^{κ' s}`.
* `IsLoopChartAtTop` and `IsLoopChartAtBot`, in the namespace `SymplecticGeometry.Floer`: chart
  data `ρ`, `ψ`, `κ`, `a`, `v` for a cylinder `u` at `+∞` and at `-∞`, in which `κ` is a periodic
  family of Darboux charts along `γ` (`SymplecticGeometry.IsDarbouxLoopChart`), `ψ` a loop of
  unitary frames, and `u (s, t) = κ (t, v (s, t))` past `a` with `v` decaying exponentially; with
  `isInvertible_mfderiv`, the charts have invertible derivatives on the ball, and
  `eventually_norm_lt`, `v → 0` uniformly in `t` along the end.
* `exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart` and its
  version at `-∞`, in the namespace `SymplecticGeometry.Floer`: such chart data in a given `ψ`
  and `κ`, in which moreover every derivative of `v` is bounded past `a`.
* `exists_isLoopChartAtTop_of_isDarbouxLoopChart` and
  `exists_isLoopChartAtBot_of_isDarbouxLoopChart`, in the namespace `SymplecticGeometry.Floer`:
  for a given loop of unitary frames `ψ` and a given periodic family `κ` of Darboux charts with
  `d κ_t (0) = ψ t`, chart data `IsLoopChartAtTop` and `IsLoopChartAtBot` in `ψ` and `κ`.
* `exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`,
  in the namespace `SymplecticGeometry.Floer`: for `J₀` compatible with `ω`, the same decay
  with `ψ` and `κ` constructed rather than given, as chart data `IsLoopChartAtTop`. The loop of
  unitary frames is
  `SymplecticGeometry.exists_isUnitaryLoopFrame`, and the Darboux family along it is
  `TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq`; the two together
  are `SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart`.
* `exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot`,
  in the namespace `SymplecticGeometry.Floer`: the same at `-∞`, for `s < a`, with the bound
  `C e^{κ' s}`.
* `exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le` and
  `exists_isLoopChartAtBot_and_forall_norm_iteratedFDeriv_le`, in the namespace
  `SymplecticGeometry.Floer`: the two theorems above, in which moreover every derivative of `v`
  is bounded past `a`.
* `exists_isLoopChartAtTop_isLoopChartAtBot`, in the namespace `SymplecticGeometry.Floer`: for
  two half-cylinders, one converging to `γ` at `+∞` and one at `-∞`, the same `ρ`, `ψ` and `κ`
  are chart data for both, the first through `IsLoopChartAtTop` and the second through
  `IsLoopChartAtBot`: the charts are chosen once, and the two theorems above with given charts
  apply at each end.
* `exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atTop`, in the namespace
  `SymplecticGeometry.Floer`: the same decay read in the extended chart `φ` at a point `γ t₀` of
  the orbit. Near `t₀` and for `s` large, `u (s, t)` lies in the source of `φ`, and
  `loopC1Dist φ u γ s t`, plus the distance between the second derivatives of `φ ∘ u` and of
  `(s, t) ↦ φ (γ t)`, is at most `C e^{-κ s}`.
* `exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atBot`, in the namespace
  `SymplecticGeometry.Floer`: the same at `-∞`, with the bound `C e^{κ s}` for `s` near `-∞`.

The proof assembles results of the library: the inversion of the chart family along the end,
`SymplecticGeometry.exists_contDiffOn_eq_apply_of_tendsto_atTop`; the invertibility of the
differentials of the charts on the ball,
`TauCeti.SmoothTwoForm.IsSymplecticMapOn.isInvertible_mfderiv`, with the dimensions matched by
the loop of unitary frames (`SymplecticGeometry.IsUnitaryLoopFrame.finrank_eq`); Floer's
equation and the energy density in the charts, on the open set where `u` is read in them,
`SymplecticGeometry.Floer.isComplexLinearMap_and_floerEnergyDensity_loopChart_of_eqOn`; the
finite energy of the end,
`SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc_of_tames`; and the structure
at `0`, `SymplecticGeometry.IsUnitaryLoopFrame.transport_symm_apply_eq_I_smul`.

The decay follows from Tau Ceti's vector-space theorem
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`,
applied to `v` on a small closed ball `K` about `0` with the structure
`SymplecticGeometry.Floer.loopChartAlmostComplexStructure`, tamed on `K`; the second derivatives
then follow from `SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_le_exp_of_floer`, and the
bounds on every derivative from
`SymplecticGeometry.Floer.exists_norm_iteratedFDeriv_le_of_floer_atTop`, once the first
derivative is bounded. Tau Ceti's theorem wants a Hamiltonian smooth on all of `ℝ × F`, so
`H_t ∘ κ t - K_t` is first cut off by
`TauCeti.SymplecticForm.exists_contDiff_eqOn_ball_forall_periodic_eq_zero`, which also leaves `0`
as its only periodic orbit in `K`, isolated and nondegenerate. The nondegeneracy of `0` that this
asks for is that of `γ`, carried to the charts by
`SymplecticGeometry.Floer.isNondegenerateFixedPt_timeDependentFlowOf_iff_loopChart`, which asks
the Hamiltonian field of `H_t ∘ κ t - K_t` to be `C¹` only on `ℝ × ball 0 ρ`. The orbit that
Tau Ceti's theorem gives is `0`, since `v` tends to `0`.

To read the decay in the chart `φ = extChartAt I (γ t₀)`, take `F` of the dimension of `M` and
write `T (t, y) = φ (κ (t, y))`, smooth near the compact set `[t₀ - ρ, t₀ + ρ] × closedBall 0 ρ`
for `ρ` small. Then `φ ∘ u` is `T` composed with `(s, t) ↦ (t, v (s, t))` near each point with `s`
large, and `(s, t) ↦ φ (γ t)` is `T` composed with `(s, t) ↦ (t, 0)`. The first map is the
second plus `(0, v)`, whose norm and first two derivatives have the norms of those of `v`, so
`SymplecticGeometry.exists_norm_comp_add_sub_comp_add_le` bounds the differences of values,
first and second derivatives by `C (‖v‖ + ‖Dv‖ + ‖D²v‖)`.

The statements at `-∞`, apart from the reading of Floer's equation in the charts, which uses the
same lemmas with `SymplecticGeometry.exists_contDiffOn_eq_apply_of_tendsto_atBot`, and the
choice of `ψ` and `κ`, which is made as at `+∞` and then given to
`exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot`, follow
from those at `+∞` by the reflection `(s, t) ↦ (-s, -t)`, which carries their hypotheses to those
at `+∞` (`SymplecticGeometry.Floer.halfCylinder_comp_neg_atTop_of_atBot`). The
reflected cylinder `w ↦ u (-w)` solves Floer's equation for the Hamiltonian `(t, x) ↦ -H (-t) x`
(Tau Ceti's `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`), and
`t ↦ γ (-t)` is a periodic orbit of it
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`), again
nondegenerate (`isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_neg_comp_neg_iff`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The bound
for the reflected cylinder at `-t₀` is read back through
`SymplecticGeometry.Floer.loopC1Dist_comp_neg` and `SymplecticGeometry.fderiv_fderiv_comp_neg`.
For given `κ` and `ψ` at `-∞`, the reflected cylinder is given `κ (-t, y)` and `ψ (-t)`
(`SymplecticGeometry.IsUnitaryLoopFrame.comp_neg`), and the map `w` that it gives is reflected
back to `v (s, t) = w (-s, -t)`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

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
  have hinv : ∀ t, ∀ y ∈ ball (0 : F) ρ, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible :=
    fun t _ hy ↦ (hκω t).isInvertible_mfderiv
      (imInnerSymplecticForm F).isNondegenerate_constSmooth hψ.finrank_eq hy
  -- the inversion of `κ` along the end, and the start of Floer's equation
  obtain ⟨a₀, v, hvs, hvp, hvκ, hv0⟩ := exists_contDiffOn_eq_apply_of_tendsto_atTop hκ hκper hκγ
    hκinj hinv hu (fun s t ↦ hu1 (s, t)) hlim hr hrρ
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.1 hfl
  -- beyond `a₀`, Floer's equation and the energy density of `u` read in the charts
  have hHd (t : ℝ) (x : M) : MDifferentiableAt I 𝓘(ℝ) (H t) x :=
    hH.curry_right.mdifferentiable (by simp) x
  have hkey {z : ℝ × ℝ} (hz : z ∈ Ioi a₀ ×ˢ univ) :=
    isComplexLinearMap_and_floerEnergyDensity_loopChart_of_eqOn hω.isClosed isOpen_ball
      ((convex_ball 0 ρ).starConvex (mem_ball_self hρ)) hκ hinv hκω hσ hHd
      (isOpen_Ioi.prod isOpen_univ) (hvs.differentiableOn (by simp))
      (fun w hw ↦ mem_ball_zero_iff.2 ((hvκ w.1 hw.1 w.2).1.trans_le hrρ))
      (fun w hw ↦ (hvκ w.1 hw.1 w.2).2) (J := J₀.almostComplexStructureAt) (z := z) hz
  have ha (s : ℝ) (hs : max a₀ a₁ < s) : a₀ < s := (le_max_left _ _).trans_lt hs
  refine ⟨max a₀ a₁, v, hvs.mono (prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl), hvp,
    fun s hs t ↦ hvκ s (ha s hs) t, fun s hs t ↦ (hkey (z := (s, t)) ⟨ha s hs, mem_univ _⟩).1
      (ha₁ s ((le_max_right _ _).trans hs.le) t), ?_, hv0,
    fun t hinv' w ↦ hψ.transport_symm_apply_eq_I_smul (hκγ t).symm _
      (fun y ↦ (hinv'.toContinuousLinearEquiv_apply y).trans (congrArg (· y) (hκψ t))) w⟩
  -- the energy of `v` is that of `u`, finite by the convergence to the orbit
  have hE := integrableOn_floerEnergyDensity_Ici_prod_Icc_of_tames hω hH hHper hJ₀ hu hu1
    (s₀ := a₁) ha₁ γ hlim
  refine (hE.mono_set (prod_mono (Ioi_subset_Ici (le_max_right _ _)) subset_rfl)).congr_fun
    ?_ (measurableSet_Ioi.prod measurableSet_Icc)
  rintro ⟨s, t⟩ ⟨hs, -⟩
  exact (hkey (z := (s, t)) ⟨ha s hs, mem_univ _⟩).2.symm

/-- **Exponential `C²` decay of a Floer half-cylinder read in a periodic family of Darboux
charts.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_loopChart_floer_of_tendsto_orbit_atTop`, let moreover `γ 0` be a
nondegenerate fixed point of the time-one map of `X_H`. Then for every `r ∈ (0, ρ]` there are `a`
and `v`, smooth on `Ioi a ×ˢ univ` and of period one in `t`, with `‖v (s, t)‖ < r` and
`u (s, t) = κ (t, v (s, t))` for `s > a`, and constants `κ' > 0` and `C` such that
`‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{-κ' s}` for all `s > a` and all `t`;
and for every `m` there is `C_m` with `‖D^m v (s, t)‖ ≤ C_m` for all `s > a` and all `t`. -/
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
      (∃ κ' > 0, ∃ C, ∀ s > a, ∀ t,
        ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
          C * Real.exp (-(κ' * s))) ∧
      ∀ m : ℕ, ∃ C, ∀ s > a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  set ω₀ := imInnerSymplecticForm F
  set σ : F [⋀^Fin 2]→L[ℝ] ℝ := ω₀.constSmooth.val 0
  have hσ : ∀ a b, σ ![a, b] = ω₀ a b := fun a b ↦ ω₀.constSmooth_val_apply_pair 0 a b
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hinv : ∀ t, ∀ y ∈ ball (0 : F) ρ, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible :=
    fun t _ hy ↦ (hκω t).isInvertible_mfderiv
      (imInnerSymplecticForm F).isNondegenerate_constSmooth hψ.finrank_eq hy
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
  -- the nondegeneracy of `γ`, read in the charts
  have hnd₁ : ∀ w : F, dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H₁ t)) 0) 1 w = w → w = 0 := by
    refine (isNondegenerateFixedPt_timeDependentFlowOf_iff_loopChart hω.isClosed isOpen_ball hU₀
      hκ hinv hκω hσ (fun z ↦ by simpa using hκper 0 z) ?_ ?_ hHd
      (fun _ _ _ ↦ EventuallyEq.rfl) (mem_ball_self hρ) (γ := γ.val) hγd hκγ).1 hnd
    · exact hω.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
        (hH.of_le (by simp))
    · rintro ⟨t, x⟩ hp
      refine (contMDiffAt_tangentBundle_mk_modelSpace contMDiffAt_snd
        (contMDiffAt_prod_modelWithCornersSelf_iff.2 (contMDiffAt_iff_contDiffAt.2
          (ω₀.contDiffAt_hamiltonianVectorField_uncurry (K := H₁) (n := 1) ?_)))).contMDiffWithinAt
      exact (hH₁.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hp)).of_le (by simp)
  -- the cut-off Hamiltonian `H''` of Tau Ceti's theorem, whose only orbit near `0` is `0`
  have hH₁per : Periodic H₁ 1 := fun t ↦ funext fun x ↦ by
    simp only [H₁, hHper t, hκper, periodic_loopChartHamiltonian σ hκper t]
  obtain ⟨r₂, hr₂, -, H₂, hH₂, hH₂per, ⟨r', hr', hH₂eq⟩, hiso₂, hnd₂, -⟩ :=
    SymplecticForm.exists_contDiff_eqOn_ball_forall_periodic_eq_zero ω₀ (n := (⊤ : ℕ∞))
      (by simp) hρ hH₁ hH₁per hX₁0 hnd₁
  -- near `closedBall 0 r₂`, the Hamiltonian fields of `H''` and `H'` agree
  have hX₂ (t : ℝ) (x : F) (hx : ‖x‖ < r') :
      ω₀.hamiltonianVectorField (H₂ t) x = ω₀.hamiltonianVectorField (H₁ t) x := by
    have hx' : x ∈ ball (0 : F) r' := mem_ball_zero_iff.2 hx
    refine ω₀.hamiltonianVectorField_congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    exact hH₂eq (x := (t, y)) ⟨mem_univ t, hy⟩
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
  have hsmall (x : F) (hx : ‖x‖ ≤ ρ') : ‖x‖ < r' := hx.trans_lt (hρ'r₂.trans_lt hr')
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
  have heq (s t : ℝ) (hs : a' < s) : fderiv ℝ v (s, t) (1, 0) +
      loopChartAlmostComplexStructure I J₀ κ t (v (s, t))
        (fderiv ℝ v (s, t) (0, 1) - ω₀.hamiltonianVectorField (H₂ t) (v (s, t))) = 0 := by
    have h := (ω₀.isComplexLinearMap_perturbedFDeriv_iff _ _ _ v (s, t)).1
      (hfloer (s, t) (ha' s hs))
    simpa [stdComplexLineReal, stdComplexLineImag, SymplecticForm.hamiltonianVectorField_const]
      using h
  obtain ⟨C', hC'⟩ := exists_norm_fderiv_fderiv_le_exp_of_floer
    (J' := loopChartAlmostComplexStructure I J₀ κ)
    (X' := fun p ↦ ω₀.hamiltonianVectorField (H₂ p.1) p.2) (v := v) (a := a') hρ' hκ'
    ((hJ'c.of_le (by simp)).mono
      (prod_mono subset_rfl (ball_subset_ball (hρ'r₁.trans hr₁ρ.le))))
    (ω₀.contDiff_hamiltonianVectorField_uncurry (n := 3) (hH₂.of_le (by simp))).contDiffOn
    (fun t _ ↦ by rw [periodic_loopChartAlmostComplexStructure J₀ hκper t])
    (fun t _ ↦ by simp only [hH₂per t]) (fun t w ↦ by
      rw [hJ'0 t]; exact AlmostComplexStructure.ofComplexModule_apply w)
    (hvs.mono (prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl)) hvp heq
    (fun s t hs ↦ ha₂ s (le_max_right _ _ |>.trans hs.le) t)
  -- beyond `a'`, `D v` is bounded, so `HigherOrder.lean` bounds every derivative
  have hdv (s t : ℝ) (hs : a' < s) : ‖fderiv ℝ v (s, t)‖ ≤ |C| * Real.exp (-(κ' * a')) := by
    have h := ha₂ s ((le_max_right a a₂).trans hs.le) t
    have hexp : Real.exp (-(κ' * s)) ≤ Real.exp (-(κ' * a')) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hs.le hκ'.le))
    calc ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ' * s)) := by linarith [norm_nonneg (v (s, t))]
      _ ≤ |C| * Real.exp (-(κ' * s)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * Real.exp (-(κ' * a')) := mul_le_mul_of_nonneg_left hexp (abs_nonneg C)
  have hbd (m : ℕ) : ∃ C'', ∀ s > a' + 1, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C'' := by
    obtain ⟨C'', h⟩ := exists_norm_iteratedFDeriv_le_of_floer_atTop
      (J' := loopChartAlmostComplexStructure I J₀ κ)
      (X' := fun p ↦ ω₀.hamiltonianVectorField (H₂ p.1) p.2) (v := v) (a := a') (b := a' + 1)
      m (hρ'r₁.trans_lt hr₁ρ) (by linarith) (hJ'c.of_le (by exact_mod_cast le_top))
      (ω₀.contDiff_hamiltonianVectorField_uncurry (n := m) (hH₂.of_le (by simp))).contDiffOn
      (fun t _ ↦ by rw [periodic_loopChartAlmostComplexStructure J₀ hκper t])
      (fun t _ ↦ by simp only [hH₂per t])
      ((hvs.of_le (by simp)).mono (prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl))
      heq (fun s t hs ↦ hvle (s, t) (ha' s hs)) hdv
    exact ⟨C'', fun s hs t ↦ h s t hs.le⟩
  refine ⟨a' + 1, v, hvs.mono (prod_mono (Ioi_subset_Ioi (by linarith [le_max_left a a₂]))
    subset_rfl), hvp, fun s hs t ↦ ?_, ⟨κ', hκ', C + C', fun s hs t ↦ ?_⟩, hbd⟩
  · have h := hvκ s (ha' s (by linarith)) t
    exact ⟨h.1.trans_le hρ'r, h.2⟩
  · rw [add_mul]
    exact add_le_add (ha₂ s ((le_max_right a a₂).trans (by linarith)) t) (hC' s t hs.le)

/-! ### Chart data at an end of a half-cylinder -/

/-- **Chart data for a cylinder at `+∞`.** Let `ω` be a two-form on `M`, `J₀` an almost complex
structure, `γ : ℝ → M` a loop and `u : ℝ × ℝ → M`. The predicate says that `κ : ℝ × F → M` is a
periodic family of Darboux charts along `γ` on the ball of radius `ρ`, from `Im ⟪·, ·⟫` to `ω`,
with derivative `ψ t` at `0` (`SymplecticGeometry.IsDarbouxLoopChart`); that `ψ` is a loop of
unitary frames along `γ` for `ω` and `J₀`; that `v` is smooth on `Ioi a ×ˢ univ` and of period one
in `t`, with `‖v (s, t)‖ < ρ` and `u (s, t) = κ (t, v (s, t))` for `s > a`; and that
`‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{-κ' s}` for all `s > a` and all `t`, for some
constants `κ' > 0` and `C`. -/
structure IsLoopChartAtTop (ω : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (γ : ℝ → M) (u : ℝ × ℝ → M) (ρ : ℝ) (ψ : ℝ → F →L[ℝ] E) (κ : ℝ × F → M) (a : ℝ)
    (v : ℝ × ℝ → F) : Prop extends IsDarbouxLoopChart (imInnerSymplecticForm F) ω γ ψ ρ κ where
  /-- `ψ` is a loop of unitary frames along `γ`. -/
  isUnitaryLoopFrame : IsUnitaryLoopFrame ω J₀ γ ψ
  /-- The map `v` is smooth on `Ioi a ×ˢ univ`. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi a ×ˢ univ)
  /-- The map `v` has period one in `t`. -/
  periodic_snd : ∀ s t, v (s, t + 1) = v (s, t)
  /-- For `s > a`, `v (s, t)` lies in the ball of radius `ρ`. -/
  norm_lt : ∀ s > a, ∀ t, ‖v (s, t)‖ < ρ
  /-- For `s > a`, the cylinder at `(s, t)` is `κ (t, v (s, t))`. -/
  apply_eq : ∀ s > a, ∀ t, u (s, t) = κ (t, v (s, t))
  /-- The map `v` decays exponentially with its first and second derivatives. -/
  exists_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp : ∃ κ' > 0, ∃ C, ∀ s > a, ∀ t,
    ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
      C * Real.exp (-(κ' * s))

/-- **Chart data for a cylinder at `-∞`.** The predicate `IsLoopChartAtTop` at `-∞`: `κ` is a
periodic family of Darboux charts along `γ` on the ball of radius `ρ`, from `Im ⟪·, ·⟫` to `ω`,
with derivative `ψ t` at `0`; `ψ` is a loop of unitary frames along `γ` for `ω` and `J₀`; `v` is
smooth on `Iio a ×ˢ univ` and of period one in `t`, with `‖v (s, t)‖ < ρ` and
`u (s, t) = κ (t, v (s, t))` for `s < a`; and
`‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{κ' s}` for all `s < a` and all `t`, for some
constants `κ' > 0` and `C`. -/
structure IsLoopChartAtBot (ω : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (γ : ℝ → M) (u : ℝ × ℝ → M) (ρ : ℝ) (ψ : ℝ → F →L[ℝ] E) (κ : ℝ × F → M) (a : ℝ)
    (v : ℝ × ℝ → F) : Prop extends IsDarbouxLoopChart (imInnerSymplecticForm F) ω γ ψ ρ κ where
  /-- `ψ` is a loop of unitary frames along `γ`. -/
  isUnitaryLoopFrame : IsUnitaryLoopFrame ω J₀ γ ψ
  /-- The map `v` is smooth on `Iio a ×ˢ univ`. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) v (Iio a ×ˢ univ)
  /-- The map `v` has period one in `t`. -/
  periodic_snd : ∀ s t, v (s, t + 1) = v (s, t)
  /-- For `s < a`, `v (s, t)` lies in the ball of radius `ρ`. -/
  norm_lt : ∀ s < a, ∀ t, ‖v (s, t)‖ < ρ
  /-- For `s < a`, the cylinder at `(s, t)` is `κ (t, v (s, t))`. -/
  apply_eq : ∀ s < a, ∀ t, u (s, t) = κ (t, v (s, t))
  /-- The map `v` decays exponentially with its first and second derivatives. -/
  exists_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp : ∃ κ' > 0, ∃ C, ∀ s < a, ∀ t,
    ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
      C * Real.exp (κ' * s)

section IsLoopChart

variable {J₀ : SmoothAlmostComplexStructure I M} {γ : ℝ → M} {ρ : ℝ} {ψ : ℝ → F →L[ℝ] E}
  {κ : ℝ × F → M} {a : ℝ} {v : ℝ × ℝ → F}

omit [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The charts of chart data at `+∞` have invertible derivatives on their ball. -/
theorem IsLoopChartAtTop.isInvertible_mfderiv (h : IsLoopChartAtTop ω J₀ γ u ρ ψ κ a v)
    (t : ℝ) (y : F) (hy : y ∈ ball 0 ρ) :
    (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible :=
  h.toIsDarbouxLoopChart.isInvertible_mfderiv h.isUnitaryLoopFrame.finrank_eq t y hy

/-- The charts of chart data at `-∞` have invertible derivatives on their ball. -/
theorem IsLoopChartAtBot.isInvertible_mfderiv (h : IsLoopChartAtBot ω J₀ γ u ρ ψ κ a v)
    (t : ℝ) (y : F) (hy : y ∈ ball 0 ρ) :
    (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible :=
  h.toIsDarbouxLoopChart.isInvertible_mfderiv h.isUnitaryLoopFrame.finrank_eq t y hy

omit [FiniteDimensional ℝ E] in
/-- For chart data at `+∞`, `v (s, t) → 0` as `s → ∞`, uniformly in `t`. -/
theorem IsLoopChartAtTop.eventually_norm_lt (h : IsLoopChartAtTop ω J₀ γ u ρ ψ κ a v) :
    ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖v (s, t)‖ < ε := fun ε hε ↦ by
  obtain ⟨κ', hκ', C, hC⟩ := h.exists_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp
  filter_upwards [eventually_gt_atTop a,
    (tendsto_order.1 (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ')).2 ε hε] with s hs hsε t
  linarith [hC s hs t, norm_nonneg (fderiv ℝ v (s, t)),
    norm_nonneg (fderiv ℝ (fderiv ℝ v) (s, t))]

omit [FiniteDimensional ℝ E] in
/-- For chart data at `-∞`, `v (s, t) → 0` as `s → -∞`, uniformly in `t`. -/
theorem IsLoopChartAtBot.eventually_norm_lt (h : IsLoopChartAtBot ω J₀ γ u ρ ψ κ a v) :
    ∀ ε > 0, ∀ᶠ s in atBot, ∀ t, ‖v (s, t)‖ < ε := fun ε hε ↦ by
  obtain ⟨κ', hκ', C, hC⟩ := h.exists_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp
  have hexp : Tendsto (fun s ↦ C * Real.exp (κ' * s)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, mul_neg, neg_neg] using
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ').comp tendsto_neg_atBot_atTop
  filter_upwards [eventually_lt_atBot a, (tendsto_order.1 hexp).2 ε hε] with s hs hsε t
  linarith [hC s hs t, norm_nonneg (fderiv ℝ v (s, t)),
    norm_nonneg (fderiv ℝ (fderiv ℝ v) (s, t))]

end IsLoopChart

/-- **Chart data at `+∞` with every derivative bounded.** Under the hypotheses of
`exists_isLoopChartAtTop_of_isDarbouxLoopChart`, there are `a` and `v` such that
`(ρ, ψ, κ, a, v)` is chart data for `u` at `+∞` in the sense of `IsLoopChartAtTop`, and such that
for every `m` the `m`-th derivative of `v` is bounded on `Ioi a ×ˢ univ`. -/
theorem exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart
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
    (hκ : IsDarbouxLoopChart (imInnerSymplecticForm F) ω γ.val ψ ρ κ) :
    ∃ a v, IsLoopChartAtTop ω J₀ γ.val u ρ ψ κ a v ∧
      ∀ m : ℕ, ∃ C, ∀ s > a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  obtain ⟨a, v, hvs, hvp, hvκ, hdec, hbd⟩ :=
    exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop hω hH hHper
      hJ₀ hu hu1 hfl γ hlim hnd hψ hκ.contMDiffOn hκ.periodic hκ.apply_zero hκ.mfderiv_zero
      hκ.injOn hκ.isSymplecticMapOn hκ.pos le_rfl
  exact ⟨a, v, ⟨hκ, hψ, hvs, hvp, fun s hs t ↦ (hvκ s hs t).1, fun s hs t ↦ (hvκ s hs t).2,
    hdec⟩, hbd⟩

/-- **Chart data at `+∞` in a given periodic family of Darboux charts.** Let `ω`, `H`, `J₀`, `u`
and `γ` be as in `exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`,
with `γ 0` a nondegenerate fixed point of the time-one map of `X_H`. Let `ψ` be a loop of unitary
frames along `γ` for `ω` and `J₀`, and `κ` a periodic family of Darboux charts along `γ` on the
ball of radius `ρ`, from `Im ⟪·, ·⟫` to `ω`, with `d κ_t (0) = ψ t`
(`SymplecticGeometry.IsDarbouxLoopChart`). Then there are `a` and `v` such that
`(ρ, ψ, κ, a, v)` is chart data for `u` at `+∞` in the sense of `IsLoopChartAtTop`. -/
theorem exists_isLoopChartAtTop_of_isDarbouxLoopChart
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
    (hκ : IsDarbouxLoopChart (imInnerSymplecticForm F) ω γ.val ψ ρ κ) :
    ∃ a v, IsLoopChartAtTop ω J₀ γ.val u ρ ψ κ a v := by
  obtain ⟨a, v, h, -⟩ :=
    exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart hω hH hHper
      hJ₀ hu hu1 hfl γ hlim hnd hψ hκ
  exact ⟨a, v, h⟩

/-- **Chart data at `+∞` with every derivative bounded, in charts constructed along the
orbit.** Under the hypotheses of
`exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart`, but with `J₀`
compatible with `ω` rather than only tamed, without `ψ` and `κ`, and with `F` of the real
dimension of `M`, there are chart data `ρ`, `ψ`, `κ`, `a`, `v` for `u` at `+∞`
in the sense of `IsLoopChartAtTop` such that for every `m` the `m`-th derivative of `v` is
bounded on `Ioi a ×ˢ univ`. The charts are those of
`SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart`. -/
theorem exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le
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
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtTop ω J₀ γ.val u ρ ψ κ a v ∧
      ∀ m : ℕ, ∃ C, ∀ s > a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  obtain ⟨ψ, ρ, κ, hψ, hκ⟩ :=
    SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart hω hH hHper hJ₀ γ hF
  obtain ⟨a, v, h⟩ :=
    exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart hω hH hHper
      hJ₀.tames hu hu1 hfl γ hlim hnd hψ hκ
  exact ⟨ρ, ψ, κ, a, v, h⟩

/-- **Exponential `C²` decay of a Floer half-cylinder in a periodic family of Darboux charts.**
Let `ω`, `H`, `u` and `γ` be as in
`exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`, with `γ 0` a
nondegenerate fixed point of the time-one map of `X_H`, but with `J₀` compatible with `ω`
rather than only tamed, and without `ψ`, `κ` and `r`. Let `F` be a finite-dimensional complex
inner product space of the real dimension of `M`. Then there are chart data for `u` at `+∞` in
the sense of `IsLoopChartAtTop`: `ρ > 0`, a loop of unitary frames `ψ` along `γ`, and
`κ : ℝ × F → M`, smooth on `univ ×ˢ ball 0 ρ`, of period one in `t`,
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
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtTop ω J₀ γ.val u ρ ψ κ a v := by
  obtain ⟨ρ, ψ, κ, a, v, h, -⟩ := exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le hω hH
    hHper hJ₀ hu hu1 hfl γ hlim hnd hF
  exact ⟨ρ, ψ, κ, a, v, h⟩

/-- **A Floer half-cylinder at `-∞`, reflected.** Let `ω` be a symplectic form on a closed
manifold `M`, `H` a smooth Hamiltonian of period one, `J₀` an almost complex structure, and `u` a
smooth map of period one in `t`, solving Floer's equation `∂ₛu + J₀ (∂ₜu - X_{H_t}(u)) = 0` for
`s` near `-∞`, with `u (s, t') → γ t` as `s → -∞` and `t' → t`, for a periodic orbit `γ` of `X_H`
with `γ 0` a nondegenerate fixed point of the time-one map. Then the reflection `w ↦ u (-w)` is
such a map at `+∞` for the Hamiltonian `(t, x) ↦ -H (-t) x`, smooth and of period one, and the
orbit `t ↦ γ (-t)` of its Hamiltonian field, whose value at `0` is again a nondegenerate fixed
point of the time-one map. -/
theorem halfCylinder_comp_neg_atTop_of_atBot
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0)) :
    (fun t ↦ γ.val (-t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField fun x ↦ -H (-t) x) 1 ∧
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry fun t x ↦ -H (-t) x) ∧
      Periodic (fun t x ↦ -H (-t) x) 1 ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun w ↦ u (-w)) ∧
      (∀ z : ℝ × ℝ, u (-(z.1, z.2 + 1)) = u (-z)) ∧
      (∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u (-(s, t))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H (-w.2) x) (fun w ↦ u (-w))
          (s, t)).toLinearMap) ∧
      (∀ t, Tendsto (fun w ↦ u (-w)) (atTop ×ˢ 𝓝 t) (𝓝 (γ.val (-t)))) ∧
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField fun x ↦ -H (-t) x) 0 1)
        (γ.val (-0)) := by
  set H' : ℝ → M → ℝ := fun t x ↦ -H (-t) x
  have hγ' : (fun t ↦ γ.val (-t)) ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (H' t)) 1 := by
    rw [SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff]
    simpa only [H', neg_neg] using γ.property
  have hnd' : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (γ.val (-0)) := by
    rw [neg_zero]
    open SmoothTwoForm.IsNondegenerate in
    exact (isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_neg_comp_neg_iff
      hω.isNondegenerate (hH.of_le (by simp)) hHper _).2 hnd
  refine ⟨hγ', (hH.comp (contMDiff_fst.neg.prodMk contMDiff_snd)).neg,
    fun t ↦ by simp only [H', neg_add', hHper.sub_eq], hu.comp contDiff_neg.contMDiff,
    fun ⟨a, b⟩ ↦ by
      simpa only [Prod.neg_mk, neg_add', sub_add_cancel] using (hu1 (-a, -b - 1)).symm,
    (tendsto_neg_atTop_atBot.eventually hfl).mono fun s hs t ↦
      (SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff ω u (s, t) _
        (fun _ _ ↦ neg_zero.symm) fun _ _ ↦ rfl).2 (hs (-t)),
    fun t ↦ (hlim (-t)).comp (tendsto_neg_atTop_atBot.prodMap (continuous_neg.tendsto t)),
    hnd'⟩

/-- **A Floer half-cylinder at `-∞` read in a periodic family of Darboux charts.** The statement
of `SymplecticGeometry.Floer.exists_loopChart_floer_of_tendsto_orbit_atTop` at `-∞`, for the
given `ψ` and `κ`: let `u` solve Floer's equation for `s` near `-∞`, with `u (s, t') → γ t` as
`s → -∞` and `t' → t`, and let `ω`, `H`, `J₀`, `γ`, `ψ`, `κ`, `σ` and `H'_t = H_t ∘ κ t - K_t` be
as there. Then for every `r ∈ (0, ρ]` there are `a` and `v`, smooth on `Iio a ×ˢ univ` and of
period one in `t`, such that for `s < a`: `‖v (s, t)‖ < r` and `u (s, t) = κ (t, v (s, t))`; `v`
solves Floer's equation in `F` for `H'` and the structure `J₀` pulled back along `κ t`; the Floer
energy density of `v` is integrable on `Iio a ×ˢ Icc 0 1`; `v (s, t) → 0` uniformly in `t` as
`s → -∞`; and the structure `J₀` pulled back along `κ t` at `0` is multiplication by
`Complex.I`. -/
theorem exists_loopChart_floer_of_tendsto_orbit_atBot
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    {ψ : ℝ → F →L[ℝ] E} (hψ : IsUnitaryLoopFrame ω J₀ γ.val ψ) {ρ : ℝ} {κ : ℝ × F → M}
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ ball 0 ρ))
    (hκper : ∀ t y, κ (t + 1, y) = κ (t, y)) (hκγ : ∀ t, κ (t, 0) = γ.val t)
    (hκψ : ∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = ψ t)
    (hκinj : ∀ t, InjOn (fun y ↦ κ (t, y)) (ball 0 ρ))
    (hκω : ∀ t, (imInnerSymplecticForm F).constSmooth.IsSymplecticMapOn ω
      (fun y ↦ κ (t, y)) (ball 0 ρ))
    {σ : F [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ∀ a b, σ ![a, b] = imInnerSymplecticForm F a b)
    {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ (⊤ : ℕ∞) v (Iio a ×ˢ univ) ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ s < a, ∀ t, ‖v (s, t)‖ < r ∧ u (s, t) = κ (t, v (s, t))) ∧
      (∀ s < a, ∀ t, ∃ hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) (v (s, t))).IsInvertible,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((J₀.almostComplexStructureAt (κ (t, v (s, t)))).transport
            hinv.toContinuousLinearEquiv.toLinearEquiv.symm)
          ((imInnerSymplecticForm F).perturbedFDeriv (fun _ _ ↦ 0)
            (fun w x ↦ H w.2 (κ (w.2, x)) - loopChartHamiltonian I σ κ w.2 x) v (s, t) :
            ℝ × ℝ →ₗ[ℝ] F)) ∧
      IntegrableOn ((imInnerSymplecticForm F).floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ H w.2 (κ (w.2, x)) - loopChartHamiltonian I σ κ w.2 x) v)
        (Iio a ×ˢ Icc 0 1) ∧
      (∀ ε > 0, ∀ᶠ s in atBot, ∀ t, ‖v (s, t)‖ < ε) ∧
      ∀ t, ∀ hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0).IsInvertible, ∀ w : F,
        (J₀.almostComplexStructureAt (κ (t, 0))).transport
          hinv.toContinuousLinearEquiv.toLinearEquiv.symm w = Complex.I • w := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hinv : ∀ t, ∀ y ∈ ball (0 : F) ρ, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible :=
    fun t _ hy ↦ (hκω t).isInvertible_mfderiv
      (imInnerSymplecticForm F).isNondegenerate_constSmooth hψ.finrank_eq hy
  -- the inversion of `κ` along the end at `-∞`; then the proof is that at `+∞`
  obtain ⟨a₀, v, hvs, hvp, hvκ, hv0⟩ := exists_contDiffOn_eq_apply_of_tendsto_atBot hκ hκper hκγ
    hκinj hinv hu (fun s t ↦ hu1 (s, t)) hlim hr hrρ
  obtain ⟨a₁, ha₁⟩ := eventually_atBot.1 hfl
  have hHd (t : ℝ) (x : M) : MDifferentiableAt I 𝓘(ℝ) (H t) x :=
    hH.curry_right.mdifferentiable (by simp) x
  have hkey {z : ℝ × ℝ} (hz : z ∈ Iio a₀ ×ˢ univ) :=
    isComplexLinearMap_and_floerEnergyDensity_loopChart_of_eqOn hω.isClosed isOpen_ball
      ((convex_ball 0 ρ).starConvex (mem_ball_self hρ)) hκ hinv hκω hσ hHd
      (isOpen_Iio.prod isOpen_univ) (hvs.differentiableOn (by simp))
      (fun w hw ↦ mem_ball_zero_iff.2 ((hvκ w.1 hw.1 w.2).1.trans_le hrρ))
      (fun w hw ↦ (hvκ w.1 hw.1 w.2).2) (J := J₀.almostComplexStructureAt) (z := z) hz
  have ha (s : ℝ) (hs : s < min a₀ a₁) : s < a₀ := hs.trans_le (min_le_left _ _)
  refine ⟨min a₀ a₁, v, hvs.mono (prod_mono (Iio_subset_Iio (min_le_left _ _)) subset_rfl), hvp,
    fun s hs t ↦ hvκ s (ha s hs) t, fun s hs t ↦ (hkey (z := (s, t)) ⟨ha s hs, mem_univ _⟩).1
      (ha₁ s (hs.le.trans (min_le_right _ _)) t), ?_, hv0,
    fun t hinv' w ↦ hψ.transport_symm_apply_eq_I_smul (hκγ t).symm _
      (fun y ↦ (hinv'.toContinuousLinearEquiv_apply y).trans (congrArg (· y) (hκψ t))) w⟩
  have hE := integrableOn_floerEnergyDensity_Iic_prod_Icc_of_tames hω hH hHper hJ₀ hu hu1
    (s₀ := a₁) ha₁ γ hlim
  refine (hE.mono_set (prod_mono (Iio_subset_Iic_self.trans (Iic_subset_Iic.2
    (min_le_right _ _))) subset_rfl)).congr_fun ?_ (measurableSet_Iio.prod measurableSet_Icc)
  rintro ⟨s, t⟩ ⟨hs, -⟩
  exact (hkey (z := (s, t)) ⟨ha s hs, mem_univ _⟩).2.symm

/-- **Exponential `C²` decay of a Floer half-cylinder at `-∞` read in a periodic family of
Darboux charts.** The statement of
`SymplecticGeometry.Floer.exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`
at `-∞`, for the given `ψ` and `κ`: under the hypotheses of
`SymplecticGeometry.Floer.exists_loopChart_floer_of_tendsto_orbit_atBot`, let moreover `γ 0` be a
nondegenerate fixed point of the time-one map of `X_H`. Then for every `r ∈ (0, ρ]` there are `a`
and `v`, smooth on `Iio a ×ˢ univ` and of period one in `t`, with `‖v (s, t)‖ < r` and
`u (s, t) = κ (t, v (s, t))` for `s < a`, and constants `κ' > 0` and `C` such that
`‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{κ' s}` for all `s < a` and all `t`;
and for every `m` there is `C_m` with `‖D^m v (s, t)‖ ≤ C_m` for all `s < a` and all `t`. -/
theorem exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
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
    ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ (⊤ : ℕ∞) v (Iio a ×ˢ univ) ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ s < a, ∀ t, ‖v (s, t)‖ < r ∧ u (s, t) = κ (t, v (s, t))) ∧
      (∃ κ' > 0, ∃ C, ∀ s < a, ∀ t,
        ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
          C * Real.exp (κ' * s)) ∧
      ∀ m : ℕ, ∃ C, ∀ s < a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  -- the data at `+∞` of the reflected cylinder `w ↦ u (-w)`, with the frame `ψ (-t)` and the
  -- charts `κ (-t, y)`
  obtain ⟨hγ', hH', hHper', hu', hu1', hfl', hlim', hnd'⟩ :=
    halfCylinder_comp_neg_atTop_of_atBot hω hH hHper hu hu1 hfl γ hlim hnd
  obtain ⟨a, v, hvs, hvp, hvκ, ⟨κ', hκ', C, hdec⟩, hbd⟩ :=
    exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop hω hH' hHper' hJ₀
      hu' hu1' hfl' ⟨_, hγ'⟩ hlim' hnd' hψ.comp_neg (κ := fun p ↦ κ (-p.1, p.2))
      (hκ.comp (contMDiff_fst.neg.prodMk contMDiff_snd).contMDiffOn fun p hp ↦ ⟨trivial, hp.2⟩)
      (fun t y ↦ by simpa only [neg_add', sub_add_cancel] using (hκper (-t - 1) y).symm)
      (fun t ↦ hκγ (-t)) (fun t ↦ hκψ (-t)) (fun t ↦ hκinj (-t)) (fun t ↦ hκω (-t)) hr hrρ
  -- reflected back: `v (-s, -t)`
  refine ⟨-a, fun w ↦ v (-w), hvs.comp contDiff_neg.contDiffOn fun w hw ↦
      ⟨by simpa only [Prod.fst_neg, mem_Ioi, mem_Iio, lt_neg] using hw.1, trivial⟩,
    fun s t ↦ ?_, fun s hs t ↦ ?_, ⟨κ', hκ', C, fun s hs t ↦ ?_⟩, fun m ↦ ?_⟩
  · simpa only [Prod.neg_mk, neg_add', sub_add_cancel] using (hvp (-s) (-t - 1)).symm
  · simpa only [Prod.neg_mk, neg_neg] using hvκ (-s) (lt_neg.2 hs) (-t)
  · rw [TauCeti.fderiv_comp_neg, norm_neg, fderiv_fderiv_comp_neg]
    simpa only [Prod.neg_mk, mul_neg, neg_neg] using hdec (-s) (lt_neg.2 hs) (-t)
  · obtain ⟨C', hC'⟩ := hbd m
    refine ⟨C', fun s hs t ↦ ?_⟩
    rw [norm_iteratedFDeriv_comp_neg, Prod.neg_mk]
    exact hC' (-s) (lt_neg.2 hs) (-t)

/-- **Chart data at `-∞` with every derivative bounded.** Under the hypotheses of
`exists_isLoopChartAtBot_of_isDarbouxLoopChart`, there are `a` and `v` such that
`(ρ, ψ, κ, a, v)` is chart data for `u` at `-∞` in the sense of `IsLoopChartAtBot`, and such that
for every `m` the `m`-th derivative of `v` is bounded on `Iio a ×ˢ univ`. -/
theorem exists_isLoopChartAtBot_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0))
    {ψ : ℝ → F →L[ℝ] E} (hψ : IsUnitaryLoopFrame ω J₀ γ.val ψ) {ρ : ℝ} {κ : ℝ × F → M}
    (hκ : IsDarbouxLoopChart (imInnerSymplecticForm F) ω γ.val ψ ρ κ) :
    ∃ a v, IsLoopChartAtBot ω J₀ γ.val u ρ ψ κ a v ∧
      ∀ m : ℕ, ∃ C, ∀ s < a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  obtain ⟨a, v, hvs, hvp, hvκ, hdec, hbd⟩ :=
    exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot hω hH hHper
      hJ₀ hu hu1 hfl γ hlim hnd hψ hκ.contMDiffOn hκ.periodic hκ.apply_zero hκ.mfderiv_zero
      hκ.injOn hκ.isSymplecticMapOn hκ.pos le_rfl
  exact ⟨a, v, ⟨hκ, hψ, hvs, hvp, fun s hs t ↦ (hvκ s hs t).1, fun s hs t ↦ (hvκ s hs t).2,
    hdec⟩, hbd⟩

/-- **Chart data at `-∞` in a given periodic family of Darboux charts.** The statement of
`exists_isLoopChartAtTop_of_isDarbouxLoopChart` at `-∞`: let `ω`, `H`, `J₀`, `u` and `γ` be as in
`exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot`, with `γ 0` a
nondegenerate fixed point of the time-one map of `X_H`, `ψ` a loop of unitary frames along `γ`
for `ω` and `J₀`, and `κ` a periodic family of Darboux charts along `γ` on the ball of radius
`ρ`, from `Im ⟪·, ·⟫` to `ω`, with `d κ_t (0) = ψ t`. Then there are `a` and `v` such that
`(ρ, ψ, κ, a, v)` is chart data for `u` at `-∞` in the sense of `IsLoopChartAtBot`. -/
theorem exists_isLoopChartAtBot_of_isDarbouxLoopChart
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0))
    {ψ : ℝ → F →L[ℝ] E} (hψ : IsUnitaryLoopFrame ω J₀ γ.val ψ) {ρ : ℝ} {κ : ℝ × F → M}
    (hκ : IsDarbouxLoopChart (imInnerSymplecticForm F) ω γ.val ψ ρ κ) :
    ∃ a v, IsLoopChartAtBot ω J₀ γ.val u ρ ψ κ a v := by
  obtain ⟨a, v, h, -⟩ :=
    exists_isLoopChartAtBot_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart hω hH hHper
      hJ₀ hu hu1 hfl γ hlim hnd hψ hκ
  exact ⟨a, v, h⟩

/-- **Chart data at `-∞` with every derivative bounded, in charts constructed along the
orbit.** Under the hypotheses of
`exists_isLoopChartAtBot_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart`, but with `J₀`
compatible with `ω` rather than only tamed, without `ψ` and `κ`, and with `F` of the real
dimension of `M`, there are chart data `ρ`, `ψ`, `κ`, `a`, `v` for `u` at `-∞`
in the sense of `IsLoopChartAtBot` such that for every `m` the `m`-th derivative of `v` is
bounded on `Iio a ×ˢ univ`. The charts are those of
`SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart`. -/
theorem exists_isLoopChartAtBot_and_forall_norm_iteratedFDeriv_le
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0))
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtBot ω J₀ γ.val u ρ ψ κ a v ∧
      ∀ m : ℕ, ∃ C, ∀ s < a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  obtain ⟨ψ, ρ, κ, hψ, hκ⟩ :=
    SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart hω hH hHper hJ₀ γ hF
  obtain ⟨a, v, h⟩ :=
    exists_isLoopChartAtBot_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart hω hH hHper
      hJ₀.tames hu hu1 hfl γ hlim hnd hψ hκ
  exact ⟨ρ, ψ, κ, a, v, h⟩

/-- **Exponential `C²` decay of a Floer half-cylinder at `-∞` in a periodic family of Darboux
charts.** The statement of
`exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop` at
`-∞`. Let `ω`, `H`, `J₀` and `γ` be as there, and `u` a smooth map of period one in `t`, solving
Floer's equation `∂ₛu + J₀ (∂ₜu - X_{H_t}(u)) = 0` for `s` near `-∞`, with `u (s, t') → γ t` as
`s → -∞` and `t' → t`, where `γ 0` is a nondegenerate fixed point of the time-one map of `X_H`.
Let `F` be a finite-dimensional complex inner product space of the real dimension of `M`. Then
there are chart data for `u` at `-∞` in the sense of `IsLoopChartAtBot`: `ρ > 0`, a loop of
unitary frames `ψ` along `γ`, and `κ : ℝ × F → M`, smooth on
`univ ×ˢ ball 0 ρ`, of period one in `t`, with `κ (t, 0) = γ t` and `d κ_t (0) = ψ t`, each
`κ t` injective on the ball with open image there and symplectic there from `Im ⟪·, ·⟫` to `ω`;
and there are `a` and `v`, smooth on `Iio a ×ˢ univ` and of period one in `t`, with
`‖v (s, t)‖ < ρ` and `u (s, t) = κ (t, v (s, t))` for `s < a`, and constants `κ' > 0` and `C`
such that `‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{κ' s}` for all `s < a` and all
`t`. -/
theorem exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0))
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtBot ω J₀ γ.val u ρ ψ κ a v := by
  obtain ⟨ρ, ψ, κ, a, v, h, -⟩ := exists_isLoopChartAtBot_and_forall_norm_iteratedFDeriv_le hω hH
    hHper hJ₀ hu hu1 hfl γ hlim hnd hF
  exact ⟨ρ, ψ, κ, a, v, h⟩

/-- **One periodic family of Darboux charts for two half-cylinders along the same orbit.** Let
`ω`, `H`, `J₀`, `γ` and `F` be as in
`exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`,
with `J₀` compatible with `ω` and `γ 0` a nondegenerate fixed point of the time-one map of
`X_H`. Let `u₁` be a smooth map of period one in `t` solving Floer's equation for `s` large and
converging to `γ` at `+∞`, and `u₂` one solving it for `s` near `-∞` and converging to `γ` at
`-∞`. Then there are `ρ`, one loop of unitary frames `ψ` along `γ` and one periodic family `κ`
of Darboux charts along `γ`, together with `a₁`, `v₁`, `a₂`, `v₂`, such that `(ρ, ψ, κ, a₁, v₁)`
is chart data for `u₁` at `+∞` (`IsLoopChartAtTop`) and `(ρ, ψ, κ, a₂, v₂)` is chart data for
`u₂` at `-∞` (`IsLoopChartAtBot`). -/
theorem exists_isLoopChartAtTop_isLoopChartAtBot
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0))
    {u₁ : ℝ × ℝ → M} (hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u₁)
    (hu₁1 : ∀ z : ℝ × ℝ, u₁ (z.1, z.2 + 1) = u₁ z)
    (hfl₁ : ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u₁ (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u₁ (s, t)).toLinearMap)
    (hlim₁ : ∀ t, Tendsto u₁ (atTop ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    {u₂ : ℝ × ℝ → M} (hu₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u₂)
    (hu₂1 : ∀ z : ℝ × ℝ, u₂ (z.1, z.2 + 1) = u₂ z)
    (hfl₂ : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u₂ (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u₂ (s, t)).toLinearMap)
    (hlim₂ : ∀ t, Tendsto u₂ (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a₁ v₁ a₂ v₂, IsLoopChartAtTop ω J₀ γ.val u₁ ρ ψ κ a₁ v₁ ∧
      IsLoopChartAtBot ω J₀ γ.val u₂ ρ ψ κ a₂ v₂ := by
  -- one loop of unitary frames `ψ` and one Darboux family `κ` along `γ`, for both ends
  obtain ⟨ψ, ρ, κ, hψ, hκ⟩ :=
    SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart hω hH hHper hJ₀ γ hF
  obtain ⟨a₁, v₁, h₁⟩ := exists_isLoopChartAtTop_of_isDarbouxLoopChart hω hH hHper hJ₀.tames
    hu₁ hu₁1 hfl₁ γ hlim₁ hnd hψ hκ
  obtain ⟨a₂, v₂, h₂⟩ := exists_isLoopChartAtBot_of_isDarbouxLoopChart hω hH hHper hJ₀.tames
    hu₂ hu₂1 hfl₂ γ hlim₂ hnd hψ hκ
  exact ⟨ρ, ψ, κ, a₁, v₁, a₂, v₂, h₁, h₂⟩

/-- **Exponential `C²` convergence of a Floer half-cylinder at `+∞`, in the charts along the
orbit.** Let `ω` be a symplectic form on a closed manifold `M`, `H` a smooth Hamiltonian of
period one, `J₀` a smooth almost complex structure compatible with `ω`, and `u` a smooth map of
period one in `t`, solving Floer's equation `∂ₛu + J₀ (∂ₜu - X_{H_t}(u)) = 0` for `s` large,
with `u (s, t') → γ t` as `s → ∞` and `t' → t`, for a periodic orbit `γ` of `X_H` such that `γ 0`
is a nondegenerate fixed point of the time-one map. Then for every `t₀` there are `ρ > 0`,
`κ > 0` and `C` such that, with `φ` the extended chart at `γ t₀`, for `s` large and
`t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the source of `φ`, and the `C¹` distance
`loopC1Dist φ u γ s t` between `u` and the stationary cylinder `(s, t) ↦ γ t`, plus the norm of
the difference of the second derivatives of `φ ∘ u` and `(s, t) ↦ φ (γ t)` at `(s, t)`, is at
most `C e^{-κ s}`. -/
theorem exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atTop
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0)) :
    ∀ t₀, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      u (s, t) ∈ (extChartAt I (γ.val t₀)).source ∧
      loopC1Dist (extChartAt I (γ.val t₀)) u γ.val s t +
          ‖fderiv ℝ (fderiv ℝ (extChartAt I (γ.val t₀) ∘ u)) (s, t) -
            fderiv ℝ (fderiv ℝ (fun z : ℝ × ℝ ↦ extChartAt I (γ.val t₀) (γ.val z.2))) (s, t)‖ ≤
        C * Real.exp (-(κ * s)) := by
  intro t₀
  -- a complex inner product space `F` of the real dimension of `M`
  obtain ⟨m, hm⟩ := (J₀.almostComplexStructureAt (γ.val 0)).even_finrank_real
  -- the tangent space `TangentSpace I (γ 0)` is `E` by definition
  have hm' : Module.finrank ℝ E = m + m := hm
  set F := EuclideanSpace ℂ (Fin m)
  have hF : Module.finrank ℝ F = Module.finrank ℝ E := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, hm']
    ring
  -- the decay of `u` read as `v` in a periodic family `χ` of Darboux charts
  obtain ⟨ρ₀, -, χ, a, v, ⟨hρ₀, hχ, -, hχγ, -, -, -, -⟩, -, hvs, -, -, hvχ, κ, hκ, C, hdec⟩ :=
    exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop
      hω hH hHper hJ₀ hu hu1 hfl γ hlim hnd hF
  set φ := extChartAt I (γ.val t₀)
  -- `T (t, y) = φ (χ (t, y))` is smooth on an open set `U` containing `(t₀, 0)`
  set T : ℝ × F → E := fun p ↦ φ (χ p)
  set U := univ ×ˢ ball (0 : F) ρ₀ ∩ χ ⁻¹' φ.source
  have hUo : IsOpen U := hχ.continuousOn.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball)
    (isOpen_extChartAt_source _)
  have hT (p : ℝ × F) (hp : p ∈ U) : ContDiffAt ℝ 3 T p := by
    have hχp := (hχ p hp.1).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hp.1)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hχp
    exact (hχp.contDiffAt_extChartAt_comp hp.2).of_le (by simp)
  have h0U : ((t₀, 0) : ℝ × F) ∈ U :=
    ⟨⟨trivial, mem_ball_self hρ₀⟩, by simp [φ, hχγ]⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo _ h0U
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hKU : closedBall ((t₀, 0) : ℝ × F) δ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hmemK {t : ℝ} {y : F} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) (hy : ‖y‖ ≤ δ) :
      ((t, y) : ℝ × F) ∈ closedBall ((t₀, 0) : ℝ × F) δ := by
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc]
    exact ⟨ht, by simpa using hy⟩
  -- `G₀ (s, t) = (t, 0)`, and the bound on `T` composed with `G₀` perturbed
  set G₀ : ℝ × ℝ →L[ℝ] ℝ × F :=
    (ContinuousLinearMap.inl ℝ ℝ F).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hG₀ (z : ℝ × ℝ) : G₀ z = (z.2, 0) := by simp [G₀]
  set ι := LinearIsometry.inr ℝ ℝ F
  have hG₁ (z : ℝ × ℝ) : G₀ z + ι (v z) = (z.2, v z) := by simp [hG₀, ι]
  obtain ⟨C₁, hC₁⟩ := exists_norm_comp_add_sub_comp_add_le
    (isCompact_closedBall ((t₀, 0) : ℝ × F) δ) (fun p hp ↦ hT p (hKU hp)) G₀ 1
  have hTG₀ : T ∘ G₀ = fun z : ℝ × ℝ ↦ φ (γ.val z.2) := by
    funext z
    simp only [Function.comp_apply, hG₀, T, hχγ]
  have hexp := (tendsto_order.1 (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)).2 _
    (lt_min hδ one_pos)
  refine ⟨δ, hδ, κ, hκ, max C₁ 0 * C, ?_⟩
  filter_upwards [eventually_gt_atTop a, hexp] with s hs hsmall t ht
  have hb := (hdec s hs t).trans hsmall.le
  have hv0 := norm_nonneg (v (s, t))
  have hv1 := norm_nonneg (fderiv ℝ v (s, t))
  have hv2 := norm_nonneg (fderiv ℝ (fderiv ℝ v) (s, t))
  have hvδ : ‖v (s, t)‖ ≤ δ := by linarith [min_le_left δ 1]
  have hU₀ : ((t, 0) : ℝ × F) ∈ U := hKU (hmemK ht (by simpa using hδ.le))
  -- near `(s, t)`, `φ ∘ u` is `T ∘ (G₀ + ι ∘ v)`, and `v` is `C²`
  have hnhds : Ioi a ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, t) := prod_mem_nhds (Ioi_mem_nhds hs) univ_mem
  have hnear : φ ∘ u =ᶠ[𝓝 (s, t)] fun z ↦ T (G₀ z + ι (v z)) := by
    filter_upwards [hnhds] with z hz
    simp only [Function.comp_apply, hG₁, T, hvχ z.1 hz.1 z.2]
  have hv2 : ContDiffAt ℝ 2 v (s, t) := (hvs.contDiffAt hnhds).of_le (by simp)
  -- `ι` is a linear isometry, so composing with it keeps the norms of `v` and its derivatives
  have hw0 : ‖ι (v (s, t))‖ = ‖v (s, t)‖ := ι.norm_map _
  have hw1 : ‖fderiv ℝ (fun z ↦ ι (v z)) (s, t)‖ = ‖fderiv ℝ v (s, t)‖ := by
    have := ι.norm_iteratedFDeriv_comp_left hv2 (i := 1) (by norm_num)
    rwa [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at this
  have hw2 : ‖fderiv ℝ (fderiv ℝ (fun z ↦ ι (v z))) (s, t)‖ =
      ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ := by
    have := ι.norm_iteratedFDeriv_comp_left hv2 (i := 2) (by norm_num)
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at this
  have h := hC₁ (s, t) (fun z ↦ ι (v z)) (ι.toContinuousLinearMap.contDiff.contDiffAt.comp _ hv2)
    (by rw [hG₀]; exact hmemK ht (by simp [hδ.le])) (by rw [hG₁]; exact hmemK ht hvδ)
    (by rw [hw1]; linarith [min_le_right δ 1]) (by rw [hw2]; linarith [min_le_right δ 1])
  rw [hw0, hw1, hw2] at h
  -- the stationary cylinder `(s, t) ↦ φ (γ t)` is `T ∘ G₀`
  have hφγ : DifferentiableAt ℝ (φ ∘ γ.val) t := by
    have : φ ∘ γ.val = T ∘ fun t' : ℝ ↦ ((t', 0) : ℝ × F) := by
      funext t'
      simp only [Function.comp_apply, T, hχγ]
    rw [this]
    exact ((hT _ hU₀).differentiableAt (by simp)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hdG₀ : fderiv ℝ (T ∘ G₀) (s, t) =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (φ ∘ γ.val) t) := by
    rw [hTG₀]
    exact (hφγ.hasDerivAt.hasFDerivAt_comp_snd (z := (s, t))).fderiv
  refine ⟨by rw [hvχ s hs t]; exact (hKU (hmemK ht hvδ)).2, ?_⟩
  have hval : φ (u (s, t)) - φ (γ.val t) = T (G₀ (s, t) + ι (v (s, t))) - T (G₀ (s, t)) := by
    rw [hG₁, hG₀]
    simp only [T, hχγ, hvχ s hs t]
  rw [loopC1Dist_def, hnear.fderiv_eq, hnear.fderiv.fderiv_eq, ← hTG₀, ← hdG₀, hval]
  calc _ ≤ C₁ * (‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖) := h
    _ ≤ max C₁ 0 * (‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C₁ 0 * C * Real.exp (-(κ * s)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hdec s hs t) (le_max_right _ _)

/-- **Exponential `C²` convergence of a Floer half-cylinder at `-∞`, in the charts along the
orbit.** Let `ω` be a symplectic form on a closed manifold `M`, `H` a smooth Hamiltonian of
period one, `J₀` a smooth almost complex structure compatible with `ω`, and `u` a smooth map of
period one in `t`, solving Floer's equation `∂ₛu + J₀ (∂ₜu - X_{H_t}(u)) = 0` for `s` near `-∞`,
with `u (s, t') → γ t` as `s → -∞` and `t' → t`, for a periodic orbit `γ` of `X_H` such that
`γ 0` is a nondegenerate fixed point of the time-one map. Then for every `t₀` there are `ρ > 0`,
`κ > 0` and `C` such that, with `φ` the extended chart at `γ t₀`, for `s` near `-∞` and
`t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the source of `φ`, and the `C¹` distance
`loopC1Dist φ u γ s t` between `u` and the stationary cylinder `(s, t) ↦ γ t`, plus the norm of
the difference of the second derivatives of `φ ∘ u` and `(s, t) ↦ φ (γ t)` at `(s, t)`, is at
most `C e^{κ s}`. -/
theorem exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atBot
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t)))
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (γ.val 0)) :
    ∀ t₀, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ᶠ s in atBot, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      u (s, t) ∈ (extChartAt I (γ.val t₀)).source ∧
      loopC1Dist (extChartAt I (γ.val t₀)) u γ.val s t +
          ‖fderiv ℝ (fderiv ℝ (extChartAt I (γ.val t₀) ∘ u)) (s, t) -
            fderiv ℝ (fderiv ℝ (fun z : ℝ × ℝ ↦ extChartAt I (γ.val t₀) (γ.val z.2))) (s, t)‖ ≤
        C * Real.exp (κ * s) := by
  intro t₀
  -- the reflection `(s, t) ↦ (-s, -t)` carries `u`, `H` and `γ` to data at `+∞`
  obtain ⟨hγ', hH', hHper', hu', hu1', hfl', hlim', hnd'⟩ :=
    halfCylinder_comp_neg_atTop_of_atBot hω hH hHper hu hu1 hfl γ hlim hnd
  obtain ⟨ρ, hρ, κ, hκ, C, h⟩ :=
    exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atTop
      hω hH' hHper' hJ₀ hu' hu1' hfl' ⟨_, hγ'⟩ hlim' hnd' (-t₀)
  refine ⟨ρ, hρ, κ, hκ, C, ?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually h] with s hs t ht
  obtain ⟨hmem, hle⟩ := hs (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [Prod.neg_mk, neg_neg] at hmem hle
  refine ⟨hmem, ?_⟩
  -- the second derivatives of the reflected maps at `(-s, -t)` are those at `(s, t)`
  have e₁ : (extChartAt I (γ.val t₀) ∘ fun w ↦ u (-w)) =
      fun w ↦ (extChartAt I (γ.val t₀) ∘ u) (-w) := rfl
  have e₂ := fderiv_fderiv_comp_neg (𝕜 := ℝ)
    (fun z : ℝ × ℝ ↦ extChartAt I (γ.val t₀) (γ.val z.2)) (-s, -t)
  simp only [Prod.snd_neg] at e₂
  rw [loopC1Dist_comp_neg, e₁, e₂, fderiv_fderiv_comp_neg] at hle
  simpa only [Prod.neg_mk, neg_neg, mul_neg] using hle

end SymplecticGeometry.Floer

end
