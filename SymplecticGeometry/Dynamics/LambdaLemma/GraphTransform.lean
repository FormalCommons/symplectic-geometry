/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Nonlinear
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A uniform λ-lemma at integer times, with orbits kept in the box

Let `F` be a map of `Eₛ × Eᵤ`, with stable coordinate `x` and unstable coordinate `y`, which on
the box `‖x‖ ≤ r`, `‖y‖ ≤ r` keeps both axes invariant, contracts `x` by a factor `k` and expands
`y` like an invertible linear map `B`, up to errors bounded by `ε`. These are the hypotheses of
Tau Ceti's λ-lemma `TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`
(`TauCeti/Dynamics/LambdaLemma/Nonlinear.lean`). Its proof iterates the graph transform
`TauCeti.graphTransform`: starting from a map `g₀` on the ball of radius `ρ₀`, the maps
`TauCeti.graphIter F m ρ₀ r g₀ n` have graphs in the images under `F^[n]` of the graph of `g₀`.
Tau Ceti keeps these steps `private`; the library has them, made public, in
`SymplecticGeometry/Dynamics/LambdaLemma/Nonlinear.lean`.

Tau Ceti's theorem is about one disc, and says nothing of the intermediate iterates. This file
strengthens it in both directions.

## Main results

* `SymplecticGeometry.graphIter_spec`: for `k ≤ 1 ≤ m` and a slope bound `S` preserved by `F`,
  the `n`-th map is `S`-Lipschitz with sup norm at most `k ^ n r`, and each point of its graph is
  `F^[n]` of a point of the graph of `g₀` whose iterates `F^[j]`, `j ≤ n`, stay in the box.
* `SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith`: the λ-lemma at integer times,
  uniform in the disc. For `k < 1 < m` and every `τ > 0` there is `N`, which does not depend on
  `g₀`, such that for every `S`-Lipschitz `g₀` on the ball of radius `ρ₀` with values in the
  ball of radius `r`, and every `n ≥ N`, the `n`-th map is defined on the whole ball of radius `r`,
  is `τ`-Lipschitz there and has sup norm at most `τ`, with orbits kept in the box.

## Implementation notes

`SymplecticGeometry.graphIter_spec` adds the orbits to Tau Ceti's `TauCeti.graphIter_spec`, by
induction on `n` with `TauCeti.graphIter_succ`. The proof of
`SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith` adapts that of
`TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`, with the same
steps: the bounds there depend on `g₀` only through `S` and `ρ₀`, so the thresholds can be chosen
before `g₀`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Function Metric Set Topology TauCeti
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {F : Eₛ × Eᵤ → Eₛ × Eᵤ} {B : Eᵤ ≃L[ℝ] Eᵤ} {r : ℝ} {k ε : ℝ≥0}

/-- The invariants of the iterated graph transform, for `k ≤ 1 ≤ m` and a slope bound `S`
preserved by `F`. The `n`-th map is `S`-Lipschitz on the ball of radius `min (m ^ n * ρ₀) r`, with
sup norm at most `k ^ n * r` there, and each point `(gₙ z, z)` of its graph over that ball is
`F^[n]` of a point `(g₀ w, w)` of the graph of `g₀` whose iterates `F^[j]`, `j ≤ n`, all lie in
the box `closedBall 0 r ×ˢ closedBall 0 r`. -/
theorem graphIter_spec [CompleteSpace Eᵤ]
    (hF₁₀ : ∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0)
    (hF₂₀ : ∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0)
    (hF₁ : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ‖(F p).1 - (F q).1‖ ≤ k * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖)
    (hF₂ : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ‖(F p).2 - (F q).2 - B (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖))
    {m S : ℝ≥0} (hk : k ≤ 1) (hm : 1 ≤ m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {g₀ : Eᵤ → Eₛ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ₀r : ρ₀ ≤ r)
    (hg₀ : LipschitzOnWith S g₀ (closedBall 0 ρ₀))
    (hg₀r : MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r)) (n : ℕ) :
    (∀ z ∈ closedBall (0 : Eᵤ) (min ((m : ℝ) ^ n * ρ₀) r), ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ j ≤ n, F^[j] (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        F^[n] (g₀ w, w) = (graphIter F m ρ₀ r g₀ n z, z)) ∧
    LipschitzOnWith S (graphIter F m ρ₀ r g₀ n) (closedBall 0 (min ((m : ℝ) ^ n * ρ₀) r)) ∧
    ∀ z ∈ closedBall (0 : Eᵤ) (min ((m : ℝ) ^ n * ρ₀) r),
      ‖graphIter F m ρ₀ r g₀ n z‖ ≤ (k : ℝ) ^ n * r := by
  have hr : 0 ≤ r := hρ₀.trans hρ₀r
  have hspec := TauCeti.graphIter_spec hF₁₀ hF₂₀ hF₁ hF₂ hk hm hmS hS hρ₀ hρ₀r hg₀ hg₀r
  refine ⟨?_, (hspec n).2⟩
  have hbox : ∀ n, ∀ z ∈ closedBall (0 : Eᵤ) (min ((m : ℝ) ^ n * ρ₀) r),
      (graphIter F m ρ₀ r g₀ n z, z) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    fun n z hz ↦ ⟨mem_closedBall_zero_iff.2 (((hspec n).2.2 z hz).trans
      (mul_le_of_le_one_left hr (pow_le_one₀ k.coe_nonneg (by exact_mod_cast hk)))),
      closedBall_subset_closedBall (min_le_right _ _) hz⟩
  induction n with
  | zero =>
    intro z hz
    obtain ⟨-, ⟨w, hw, rfl⟩, hwz⟩ := (hspec 0).1 z hz
    refine ⟨w, hw, fun j hj ↦ ?_, hwz⟩
    obtain rfl := Nat.le_zero.1 hj
    exact hwz ▸ hbox 0 z hz
  | succ n ih =>
    intro z hz
    have hkn : (k : ℝ) ^ n * r ≤ r :=
      mul_le_of_le_one_left hr (pow_le_one₀ k.coe_nonneg (by exact_mod_cast hk))
    obtain ⟨y, hy, hFy⟩ := (TauCeti.graphIter_succ (L := S) hF₁₀ hF₂₀ hr
      (fun p hp q hq _ _ ↦ hF₁ p hp q hq) hF₂ hm hmS hρ₀ hρ₀r hkn hkn (hspec n).2.1 (hspec n).2.1
      (hspec n).2.2).1 z hz
    obtain ⟨w, hw, hwbox, hwy⟩ := ih y hy
    have hn : F^[n + 1] (g₀ w, w) = (graphIter F m ρ₀ r g₀ (n + 1) z, z) := by
      rw [iterate_succ_apply', hwy, hFy]
    refine ⟨w, hw, fun j hj ↦ ?_, hn⟩
    rcases Nat.of_le_succ hj with hj | rfl
    · exact hwbox j hj
    · exact hn ▸ hbox (n + 1) z hz

/-- **The λ-lemma at integer times, uniform in the disc.** Let `F` preserve the stable axis
`y = 0` and the unstable axis `x = 0` of the box `‖x‖, ‖y‖ ≤ r` in `Eₛ × Eᵤ`, contract the
stable coordinate by `k < 1`, and expand the unstable one by at least `m > 1`, up to the errors
bounded by `ε` and, near the unstable axis, by arbitrarily small `η`; let `S` be a slope bound
preserved by `F` (`k S + ε ≤ m S`). Then for every `τ > 0` there is `N` such that, for every
`S`-Lipschitz map `g₀` on the ball of radius `ρ₀` with values in the ball of radius `r` and every
`n ≥ N`, the `n`-th iterated graph transform `graphIter F m ρ₀ r g₀ n` is defined on the whole
ball of radius `r`, where it is `τ`-Lipschitz with sup norm at most `τ`, and each point
`(gₙ z, z)` of its graph is `F^[n]` of a point of the graph of `g₀` whose iterates `F^[j]`,
`j ≤ n`, stay in the box.

This is Tau Ceti's `TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`
with `N` chosen independently of `g₀` and with the orbits kept in the box. -/
theorem exists_forall_graphIter_lipschitzOnWith [CompleteSpace Eᵤ]
    (hF₁₀ : ∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0)
    (hF₂₀ : ∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0)
    (hF₁ : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ‖(F p).1 - (F q).1‖ ≤ k * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖)
    (hF₁' : ∀ η : ℝ≥0, 0 < η → ∃ δ > 0, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ‖p.1‖ ≤ δ → ‖q.1‖ ≤ δ →
        ‖(F p).1 - (F q).1‖ ≤ k * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖)
    (hF₂ : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ‖(F p).2 - (F q).2 - B (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖))
    {m S : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ n ≥ N,
        (∀ z ∈ closedBall (0 : Eᵤ) r, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
          (∀ j ≤ n, F^[j] (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
            F^[n] (g₀ w, w) = (graphIter F m ρ₀ r g₀ n z, z)) ∧
        LipschitzOnWith τ (graphIter F m ρ₀ r g₀ n) (closedBall 0 r) ∧
        ∀ z ∈ closedBall (0 : Eᵤ) r, ‖graphIter F m ρ₀ r g₀ n z‖ ≤ τ := by
  -- The domains eventually fill the ball of radius `r`.
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hm)).atTop_mul_const
      hρ₀).eventually_ge_atTop r)
  -- The sup norms `k ^ n * r` tend to zero.
  have hsup : Tendsto (fun n ↦ (k : ℝ) ^ n * r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one k.coe_nonneg
      (by exact_mod_cast hk)).mul_const r
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hsup.eventually (ge_mem_nhds (τ.coe_pos.2 hτ)))
  have hkm : k < m := hk.trans hm
  set η : ℝ≥0 := (m - k) * (τ / 2) with hη_def
  have hη : 0 < η := mul_pos (tsub_pos_of_lt hkm) (half_pos hτ)
  obtain ⟨δ, hδ, hδη⟩ := hF₁' η hη
  obtain ⟨N, hN⟩ := (hsup.eventually (ge_mem_nhds hδ)).exists
  have hgeom : Tendsto (fun j : ℕ ↦ S * (k / m) ^ j) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      ((div_lt_one (zero_lt_one.trans hm)).2 hkm)).const_mul S
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hgeom.eventually (ge_mem_nhds (half_pos hτ)))
  refine ⟨max (max N₁ N₂) (N + J), fun g₀ hg₀ hg₀r n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hfill : min ((m : ℝ) ^ (N + j) * ρ₀) r = r := min_eq_right (hN₁ _ (by omega))
  have hspec := SymplecticGeometry.graphIter_spec hF₁₀ hF₂₀ hF₁ hF₂ hk.le hm.le hmS hS hρ₀.le
    hρ₀r hg₀ hg₀r (N + j)
  have hlip := TauCeti.graphIter_lipschitzOnWith hF₁₀ hF₂₀ hF₁ hF₂ hk hm hmS hS hρ₀.le hρ₀r hg₀
    hg₀r hδ.le hδη hN j
  rw [hfill] at hspec hlip
  rw [hη_def, mul_div_cancel_left₀ _ (tsub_pos_of_lt hkm).ne'] at hlip
  refine ⟨hspec.1, hlip.weaken ?_, fun z hz ↦ (hspec.2.2 z hz).trans (hN₂ _ (by omega))⟩
  calc S * (k / m) ^ j + τ / 2 ≤ τ / 2 + τ / 2 := by
        gcongr; exact hJ j (by omega)
    _ = τ := add_halves τ

end SymplecticGeometry

end
