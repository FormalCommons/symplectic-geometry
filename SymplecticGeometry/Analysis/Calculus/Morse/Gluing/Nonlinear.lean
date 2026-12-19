/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow

/-!
# Gluing through one box for a flow that is not linear

Let `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` be a semiflow on the box `‖x‖ ≤ r`, `‖y‖ ≤ r` around a hyperbolic
fixed point, whose time-`s` maps, `0 < s ≤ 1`, satisfy the box estimates of the λ-lemma
(`SymplecticGeometry.BoxEstimates`), as in the continuous-time λ-lemma
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. An entrance disc is the graph
`{(g₀ w, w)}` of an `S`-Lipschitz map over a part of `Eᵤ`, and an exit disc the graph
`{(z, h₀ z)}` of an `S'`-Lipschitz map over a part of `Eₛ`. This file is about the orbit segments
of `Φ` through the box from an entrance disc to an exit disc.

## Main results

* `SymplecticGeometry.eq_of_flow_eq_of_flow_eq`: when `S * S' < 1`, for every transit time
  `t ≥ 0`, at most one point of the entrance disc has its orbit segment over `[0, t]` in the box
  and its image under `Φ t` on the exit disc.

## Implementation notes

This is a cone argument. Two points of the entrance disc differ by a vector of the unstable cone
`‖Δx‖ ≤ S ‖Δy‖`; each time-`s` map keeps that cone and does not shrink `‖Δy‖`
(`SymplecticGeometry.BoxEstimates.mul_norm_snd_sub_le_and_norm_fst_sub_le`), and writing `t` as a
sum of steps of length at most one carries this to time `t`
(`SymplecticGeometry.norm_fst_flow_sub_le_and_norm_snd_sub_le`). Two points of the exit disc
differ by a vector of the stable cone `‖Δy‖ ≤ S' ‖Δx‖`, which meets the unstable cone only in `0`
when `S * S' < 1`. For the linear flow of a split box, Tau Ceti's
`TauCeti.exists_setOf_mem_splitPassage_source_graph_eq_image` is the corresponding result for the
passage map to the exit face: it describes all such orbits as one family indexed by the gluing
parameter.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Function Metric Set
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **At most one orbit segment through the box from an entrance disc to an exit disc.** Let `Φ`
be a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` whose time-`s` maps, `0 < s ≤ 1`, satisfy
the box estimates of the λ-lemma with a slope bound `S` (the hypotheses on the time-`s` maps of
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`). Let the entrance disc be the graph
`{(g₀ w, w)}` of an `S`-Lipschitz map `g₀` on a set `D ⊆ closedBall 0 r` of `Eᵤ`, with values in
the ball of radius `r`, and the exit disc the graph `{(z, h₀ z)}` of an `S'`-Lipschitz map `h₀`
on a set `D'` of `Eₛ`, with `S * S' < 1`. If for some `t ≥ 0` two points `(g₀ w, w)` and
`(g₀ w', w')` of the entrance disc have their orbit segments over `[0, t]` in the box and their
images under `Φ t` on the exit disc, then `w = w'`.

For the linear flow of a split box, the corresponding result is Tau Ceti's
`TauCeti.exists_setOf_mem_splitPassage_source_graph_eq_image`, about the passage map to the exit
face rather than a fixed transit time: it describes all such orbits as one family indexed by the
gluing parameter. -/
theorem eq_of_flow_eq_of_flow_eq
    (hΦ₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    {S S' : ℝ≥0}
    (hΦs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k' m' ε' : ℝ≥0) (B' : Eᵤ ≃L[ℝ] Eᵤ), 1 ≤ m' ∧
      m' + ε' * (1 + S) ≤ ‖(B'.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
      BoxEstimates (Φ s) r k' ε' B')
    (hSS' : S * S' < 1) {D : Set Eᵤ} (hDr : D ⊆ closedBall 0 r) {g₀ : Eᵤ → Eₛ}
    (hg₀ : LipschitzOnWith S g₀ D) (hg₀r : MapsTo g₀ D (closedBall 0 r))
    {D' : Set Eₛ} {h₀ : Eₛ → Eᵤ} (hh₀ : LipschitzOnWith S' h₀ D') {t : ℝ} (ht : 0 ≤ t)
    {w w' : Eᵤ} (hw : w ∈ D) (hw' : w' ∈ D)
    (hwt : ∀ u ∈ Icc 0 t, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hwt' : ∀ u ∈ Icc 0 t, Φ u (g₀ w', w') ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    {z z' : Eₛ} (hz : z ∈ D') (hz' : z' ∈ D')
    (hwz : Φ t (g₀ w, w) = (z, h₀ z)) (hwz' : Φ t (g₀ w', w') = (z', h₀ z')) :
    w = w' := by
  have hp : (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := ⟨hg₀r hw, hDr hw⟩
  have hq : (g₀ w', w') ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := ⟨hg₀r hw', hDr hw'⟩
  obtain ⟨hcone, hmono⟩ := norm_fst_flow_sub_le_and_norm_snd_sub_le hΦ₀ hadd hΦs hp hq
    (lipschitzOnWith_iff_norm_sub_le.1 hg₀ hw hw') ht hwt hwt'
  rw [hwz, hwz'] at hcone hmono
  -- The difference of the two exit points lies in both cones, so it is zero.
  have hSS'r : (S : ℝ) * S' < 1 := by exact_mod_cast hSS'
  have hh : ‖h₀ z - h₀ z'‖ ≤ S' * ‖z - z'‖ := lipschitzOnWith_iff_norm_sub_le.1 hh₀ hz hz'
  have h0 : ‖h₀ z - h₀ z'‖ ≤ 0 := by
    have : ‖h₀ z - h₀ z'‖ ≤ (S * S' : ℝ) * ‖h₀ z - h₀ z'‖ := by
      calc ‖h₀ z - h₀ z'‖ ≤ S' * (S * ‖h₀ z - h₀ z'‖) := hh.trans (by gcongr)
        _ = (S * S' : ℝ) * ‖h₀ z - h₀ z'‖ := by ring
    nlinarith [norm_nonneg (h₀ z - h₀ z')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (hmono.trans h0))

end SymplecticGeometry

end
