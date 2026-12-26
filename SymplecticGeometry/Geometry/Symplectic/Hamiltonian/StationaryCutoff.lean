/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Cutting off a periodic Hamiltonian around a nondegenerate stationary point

Let `V` be a real space of finite dimension with a symplectic form, and `H'` a Hamiltonian on it,
`1`-periodic in time and smooth only on `ℝ × B(0, ρ)`, whose Hamiltonian vector field vanishes at
`0` at all times, and
such that the constant orbit `0` is nondegenerate: the return map of the linearized equation
`ζ' = dX_{H'_t}(0) ζ` fixes no nonzero vector. Multiplying `H'` by a cutoff of `x` alone gives
a Hamiltonian `H''`, smooth on all of `ℝ × V` and `1`-periodic, which agrees with `H'` near
`ℝ × closedBall 0 r` for a small radius `r`, and whose only `1`-periodic orbit with values in
`closedBall 0 r` is the constant `0`. That orbit is isolated among all `1`-periodic orbits and
nondegenerate. These are the hypotheses on the orbits in a compact set of Tau Ceti's
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`.

The cut-off Hamiltonian vanishes outside a compact set of `V`, so its suspended vector field is
globally Lipschitz
(`TauCeti.SymplecticForm.exists_lipschitzWith_timeDependentHamiltonianSuspension`) and its
evolution is defined. The return map at `0` is the derivative of the time-one map
(`TauCeti.SymplecticForm.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft`), so `0` is a
nondegenerate fixed point of it, and hence an isolated orbit
(`TauCeti.SymplecticForm.exists_pos_forall_eq_of_isNondegenerateFixedPt`).

The proof that `0` is a nondegenerate fixed point follows that of Tau Ceti's
`TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse`, and the
Lipschitz bound, like the private `exists_lipschitzWith_bump_smul` of Tau Ceti's
`TauCeti/Geometry/Symplectic/Annulus/PlaneIsotopy.lean`, applies
`Function.Periodic.exists_lipschitzWith_of_isCompact` to one period of the support.

## Main results

* `TauCeti.SymplecticForm.exists_lipschitzWith_timeDependentHamiltonianSuspension`: a jointly
  `C²`, `1`-periodic Hamiltonian that vanishes outside a compact set has a globally Lipschitz
  suspension.
* `TauCeti.SymplecticForm.exists_contDiff_eqOn_ball_forall_periodic_eq_zero`: the cut-off
  extension of a periodic Hamiltonian from a ball, with the constant orbit `0` as its only
  `1`-periodic orbit in a small closed ball, isolated and nondegenerate.
-/

public section

open Function Metric Set Filter
open scoped NNReal Topology Manifold ContDiff

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A compactly supported periodic Hamiltonian has a Lipschitz suspension.** If `H` is jointly
`C²`, `1`-periodic in time, and each `H t` vanishes outside a fixed compact set `K`, then the
suspended Hamiltonian vector field `(t, x) ↦ (1, X_{H_t}(x))` is globally Lipschitz. -/
theorem exists_lipschitzWith_timeDependentHamiltonianSuspension (omega : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hper : Periodic H 1) {K : Set V}
    (hK : IsCompact K) (hsupp : ∀ t, support (H t) ⊆ K) :
    ∃ L, LipschitzWith L (omega.timeDependentHamiltonianSuspension H) := by
  set f : ℝ × V → V := fun p ↦ omega.hamiltonianVectorField (H p.1) p.2
  have hf : ContDiff ℝ 1 f := omega.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hfper : Periodic f (1, 0) := fun p ↦ by
    simp only [f, Prod.fst_add, Prod.snd_add, add_zero, hper p.1]
  -- Off `K`, which is closed, each `H t` vanishes near the point, and so does its field.
  have hfK : tsupport f ⊆ univ ×ˢ K := by
    refine closure_minimal (fun p hp ↦ ⟨mem_univ _, by_contra fun hpK ↦ hp ?_⟩)
      (isClosed_univ.prod hK.isClosed)
    have h0 : H p.1 =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with x hx
      exact notMem_support.1 fun h ↦ hx (hsupp p.1 h)
    exact (omega.hamiltonianVectorField_congr_of_eventuallyEq h0).trans
      (by simp [hamiltonianVectorField_def])
  obtain ⟨L, hL⟩ := hfper.exists_lipschitzWith_of_isCompact hf (isCompact_Icc.prod hK)
    fun p hp ↦ ⟨-⌊p.1⌋, by
      have hp' : p + (-⌊p.1⌋ : ℤ) • ((1 : ℝ), (0 : V)) = (Int.fract p.1, p.2) := by
        ext <;> simp [Int.fract, sub_eq_add_neg]
      rw [hp']
      exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, (hfK hp).2⟩⟩
  rw [timeDependentHamiltonianSuspension_eq]
  exact ⟨L, lipschitzWith_timeDependentSuspension hL⟩

/-- **Cutting off a periodic Hamiltonian around a nondegenerate stationary point.** Let `H'` be
`1`-periodic in time and smooth on `ℝ × B(0, ρ)`, with `X_{H'_t}(0) = 0` for all `t`, and with the
constant orbit `0` nondegenerate: the return map at time `1` of `ζ' = dX_{H'_t}(0) ζ` fixes no
nonzero vector. Then there are `0 < r < ρ` and a `1`-periodic Hamiltonian `H''`, smooth on
`ℝ × V`, equal to `H'` on `ℝ × B(0, r')` for some `r' > r`, such that every `1`-periodic orbit of
`H''` with values in `closedBall 0 r` is isolated among all `1`-periodic orbits and nondegenerate,
and in fact is the constant orbit `0`. -/
theorem exists_contDiff_eqOn_ball_forall_periodic_eq_zero (omega : SymplecticForm V)
    {H' : ℝ → V → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hH' : ContDiffOn ℝ ∞ (uncurry H') (univ ×ˢ ball 0 ρ))
    (hper : Periodic H' 1) (h0 : ∀ t, omega.hamiltonianVectorField (H' t) 0 = 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (omega.hamiltonianVectorField (H' t)) 0) 1 v = v →
      v = 0) :
    ∃ r, 0 < r ∧ r < ρ ∧ ∃ H'' : ℝ → V → ℝ, ContDiff ℝ ∞ (uncurry H'') ∧ Periodic H'' 1 ∧
      (∃ r' > r, EqOn (uncurry H'') (uncurry H') (univ ×ˢ ball 0 r')) ∧
      (∀ x : ℝ → V, Periodic x 1 →
        (∀ t, HasDerivAt x (omega.hamiltonianVectorField (H'' t) (x t)) t) →
        (∀ t, x t ∈ closedBall 0 r) →
        ∃ ε > 0, ∀ y : ℝ → V, Periodic y 1 →
          (∀ t, HasDerivAt y (omega.hamiltonianVectorField (H'' t) (y t)) t) →
          dist (y 0) (x 0) < ε → y = x) ∧
      (∀ x : ℝ → V, Periodic x 1 →
        (∀ t, HasDerivAt x (omega.hamiltonianVectorField (H'' t) (x t)) t) →
        (∀ t, x t ∈ closedBall 0 r) →
        ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (omega.hamiltonianVectorField (H'' t)) (x t)) 1 v =
          v → v = 0) ∧
      ∀ x : ℝ → V, Periodic x 1 →
        (∀ t, HasDerivAt x (omega.hamiltonianVectorField (H'' t) (x t)) t) →
        (∀ t, x t ∈ closedBall 0 r) → x = 0 := by
  -- Cut `H'` off by a bump of `x` equal to `1` on `B(0, ρ / 2)` and supported in `B(0, 3ρ / 4)`.
  let χ : ContDiffBump (0 : V) := ⟨ρ / 2, 3 * ρ / 4, by positivity, by linarith⟩
  set H'' : ℝ → V → ℝ := fun t x ↦ χ x * H' t x
  have hχρ : closedBall (0 : V) χ.rOut ⊆ ball 0 ρ :=
    closedBall_subset_ball (show 3 * ρ / 4 < ρ by linarith)
  have hH'' : ContDiff ℝ ∞ (uncurry H'') :=
    hH'.contDiff_smul_of_tsupport_subset (isOpen_univ.prod isOpen_ball)
      (χ.contDiff.comp contDiff_snd).contDiffOn
      ((tsupport_comp_subset_preimage χ continuous_snd).trans fun p hp ↦
        ⟨mem_univ _, hχρ (χ.tsupport_eq ▸ hp)⟩)
  have hH''per : Periodic H'' 1 := fun t ↦ by simp only [H'', hper t]
  have hEq : EqOn (uncurry H'') (uncurry H') (univ ×ˢ ball 0 (ρ / 2)) := fun ⟨t, x⟩ hp ↦ by
    simp only [uncurry_apply_pair, H'', χ.one_of_mem_closedBall (ball_subset_closedBall hp.2),
      one_mul]
  -- Near `0`, the fields of `H''` and `H'` agree, and so do their derivatives.
  have hX (t : ℝ) :
      omega.hamiltonianVectorField (H'' t) =ᶠ[𝓝 0] omega.hamiltonianVectorField (H' t) := by
    filter_upwards [ball_mem_nhds (0 : V) (half_pos hρ)] with y hy
    refine omega.hamiltonianVectorField_congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hEq (x := (t, z)) ⟨mem_univ t, hz⟩
  have h0'' (t : ℝ) : omega.hamiltonianVectorField (H'' t) 0 = 0 := (hX t).eq_of_nhds.trans (h0 t)
  have hD : (fun t ↦ fderiv ℝ (omega.hamiltonianVectorField (H'' t)) 0) =
      fun t ↦ fderiv ℝ (omega.hamiltonianVectorField (H' t)) 0 := funext fun t ↦ (hX t).fderiv_eq
  have hx0 (t : ℝ) : HasDerivAt (fun _ ↦ (0 : V)) (omega.hamiltonianVectorField (H'' t) 0) t := by
    simpa only [h0''] using hasDerivAt_const t (0 : V)
  -- `H''` vanishes outside `closedBall 0 (3ρ / 4)`, so its evolution is defined.
  obtain ⟨L, hL⟩ := omega.exists_lipschitzWith_timeDependentHamiltonianSuspension
    (hH''.of_le (by norm_cast)) hH''per (isCompact_closedBall (0 : V) χ.rOut) fun t x hx ↦
      χ.tsupport_eq ▸ subset_tsupport _ (left_ne_zero_of_mul hx)
  have hH''2 : ContDiff ℝ 2 (uncurry H'') := hH''.of_le (by norm_cast)
  -- The return map at `0` is the derivative of the time-one map, so `0` is nondegenerate.
  have hfix : IsNondegenerateFixedPt 𝓘(ℝ, V) (omega.timeDependentHamiltonianFlow H'' hL 0 1) 0 := by
    have hd := omega.differentiable_timeDependentHamiltonianFlow hL hH''2 0 1 0
    refine isNondegenerateFixedPt_iff.2 ⟨?_, hd.mdifferentiableAt, fun v hv ↦ hnd v ?_⟩
    · exact (omega.eq_timeDependentHamiltonianFlow H'' hL hx0 0 1).symm
    · rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv,
        omega.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft hL hH''2 hx0 0 1] at hv
      simp only [zero_add, sub_zero, hD] at hv
      exact hv
  obtain ⟨ε, hε, hiso⟩ := omega.exists_pos_forall_eq_of_isNondegenerateFixedPt hL hx0 hfix
  -- A periodic orbit in `closedBall 0 r`, for `r < ε`, starts within `ε` of `0`, so it is `0`.
  set r := min (ε / 2) (ρ / 4)
  have hr : 0 < r := lt_min (half_pos hε) (by positivity)
  have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hrρ : r < ρ / 2 := (min_le_right _ _).trans_lt (by linarith)
  have heq (x : ℝ → V) (hxper : Periodic x 1)
      (hx : ∀ t, HasDerivAt x (omega.hamiltonianVectorField (H'' t) (x t)) t)
      (hxK : ∀ t, x t ∈ closedBall 0 r) : x = 0 :=
    hiso x hxper hx ((mem_closedBall.1 (hxK 0)).trans_lt hrε)
  refine ⟨r, hr, hrρ.trans (half_lt_self hρ), H'', hH'', hH''per, ⟨ρ / 2, hrρ, hEq⟩,
    fun x hxper hx hxK ↦ ?_, fun x hxper hx hxK v hv ↦ ?_, heq⟩
  · obtain rfl := heq x hxper hx hxK
    exact ⟨ε, hε, fun y hyper hy hyx ↦ hiso y hyper hy hyx⟩
  · obtain rfl := heq x hxper hx hxK
    exact hnd v (by simpa only [Pi.zero_apply, hD] using hv)

end TauCeti.SymplecticForm

end
