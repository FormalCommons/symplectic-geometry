/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.LastRound
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Rounds
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Topology.Maps.Proper.Basic

/-!
# The recursion over the critical points

For a Weinstein structure `(ω₀, X₀, f₀)` on a Hausdorff manifold whose function is Morse and
takes distinct values at distinct critical points, and barrier levels `b`, this file builds a
record `SymplecticGeometry.SteinInduction ω₀ X₀ f₀ b` of the induction over sublevels. The
critical points are listed by value with the levels between them
(`TauCeti.IsMorse.exists_criticalPoints_levels`), the recursion starts from the first state
(`SymplecticGeometry.SteinInductionState.exists_init`), and its rounds can all be taken
(`SymplecticGeometry.SteinInductionState.iterate_roundBound_spec`). With infinitely many
critical points the record is that of
`SymplecticGeometry.SteinInductionState.nonempty_steinInduction_of_forall_canStep`; with
finitely many, the state after the last round meets the hypotheses of the end step
(`SymplecticGeometry.SteinInductionState.criticalPoints_next_subset_preimage_Iio_l` and
`SymplecticGeometry.SteinInductionState.l_lt_v_of_a_le`), and the record is that of
`SymplecticGeometry.SteinInductionState.nonempty_steinInduction_of_canStep`. On an empty manifold
it is `SymplecticGeometry.IsWeinsteinStructure.nonempty_steinInduction_of_isEmpty`.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.nonempty_steinInduction`: the record of the
  induction exists.

The induction over sublevels follows the proof of Theorem 13.9 of [CieliebakEliashberg2012].

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold Topology

namespace SymplecticGeometry

open Set Filter TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}
  {b : ℕ → ℝ}

namespace IsWeinsteinStructure

/-- **The record of the induction over sublevels.** Let `(ω₀, X₀, f₀)` be a Weinstein structure
on a Hausdorff manifold, with `f₀` a Morse function injective on its critical points, and `b` a
strictly increasing sequence of regular values of `f₀` tending to infinity. Then there is a
record `SymplecticGeometry.SteinInduction ω₀ X₀ f₀ b` of the induction over sublevels: Weinstein
homotopies from `(ω₀, X₀, f₀)`, glued end to end, with regular barriers starting at `b`, whose
ends are Stein on an exhausting increasing sequence of open sets. -/
theorem nonempty_steinInduction [T2Space M] (hW₀ : IsWeinsteinStructure ω₀ X₀ f₀)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hinj : InjOn f₀ (criticalPoints 𝓘(ℝ, E) f₀))
    (hb : StrictMono b) (hb' : Tendsto b atTop atTop)
    (hbreg : ∀ j, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ (b j)) :
    Nonempty (SteinInduction ω₀ X₀ f₀ b) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact nonempty_steinInduction_of_isEmpty hW₀ hb hb'
  obtain ⟨N, p, β, hN, hnd, hsurj, hlt, hmin, hk, hβb⟩ :=
    hf₀.exists_criticalPoints_levels hW₀.isProperMap hW₀.bddBelow hinj hb.monotone hb' hbreg
  -- An almost complex structure for the first stage.
  have := hW₀.isProperMap.sigmaCompactSpace
  obtain ⟨J, -⟩ := hW₀.isSymplectic.isNondegenerate.exists_compatible
  -- The first state, at level `β 0`.
  obtain ⟨st, hσ, hX, hf, -, -, hc, hv, -⟩ := SteinInductionState.exists_init (β := β 0) hW₀ J hb
    hb' hbreg hmin fun j hj ↦ by
      have hne : b j ≠ f₀ (p 0) := fun h ↦
        isRegularValue_iff_notMem_image_criticalPoints.1 (hbreg j)
          ⟨_, (hnd 0 (by simpa using hN)).mem_criticalPoints, h.symm⟩
      exact not_lt.1 fun h ↦ ((hk 0 (by simpa using hN)).2.2.2.1 j)
        ⟨lt_of_le_of_ne hj hne.symm, h⟩
  let x₀ : Σ β, SteinInductionState ω₀ X₀ f₀ b β := ⟨β 0, st⟩
  have hspec := SteinInductionState.iterate_roundBound_spec (x₀ := x₀) (p := p) (β := β) rfl hc
    hnd (fun k hk' ↦ (hk k hk').1) (fun k hk' ↦ (hk k hk').2.2.1)
    (fun k hk' ↦ (hk k hk').2.2.2.2.2.1) (fun k hk' ↦ (hk k hk').2.2.2.2.2.2) hβb
  set u := SteinInductionState.roundBound (fun i ↦ f₀ (p i)) β N
  set β' := SteinInductionState.roundLevel (fun i ↦ f₀ (p i)) β N
  induction N using ENat.recTopCoe with
  | top =>
    exact SteinInductionState.nonempty_steinInduction_of_forall_canStep hσ hX hf hv
      fun k ↦ (hspec k (ENat.natCast_lt_top k)).2.2.2
  | coe n =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 (by exact_mod_cast hN)
    have hcan : ∀ k < m + 1, (SteinInductionState.iterate x₀ p u β' k).2.CanStep (p k) (u k)
        (β' k) := fun k hk' ↦ (hspec k (by exact_mod_cast hk')).2.2.2
    have hlast : ¬ ((m + 1 : ℕ) : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := lt_irrefl _
    have hm := hcan m m.lt_succ_self
    refine SteinInductionState.nonempty_steinInduction_of_canStep hσ hX hf hv hcan ?_ ?_
    · rw [SteinInductionState.iterate_succ hm]
      refine SteinInductionState.criticalPoints_next_subset_preimage_Iio_l _ hm fun x hx ↦ ?_
      obtain ⟨i, hi, rfl⟩ := hsurj x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < m + 1 by exact_mod_cast hi) with hi' | rfl
      · exact (hlt i m hi' (by exact_mod_cast m.lt_succ_self)).le
      · exact le_rfl
    · rw [SteinInductionState.iterate_succ hm]
      exact fun j ↦ SteinInductionState.l_lt_v_of_a_le _
        ((SteinInductionState.next_l_lt _ hm).trans_le
          (SteinInductionState.roundLevel_of_not_lt hlast).ge)

end IsWeinsteinStructure

end SymplecticGeometry

end
