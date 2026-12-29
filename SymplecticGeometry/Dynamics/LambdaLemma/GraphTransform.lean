/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Nonlinear
import Mathlib.Analysis.SpecificLimits.Basic
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions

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

## Main definitions

* `SymplecticGeometry.BoxEstimates F r k ε B`: `F` keeps both axes of the box of radius `r` and
  satisfies the Lipschitz estimates of the λ-lemma there, with constants `k`, `ε` and linear part
  `B` in the unstable direction.
* `SymplecticGeometry.SlabBoxEstimates F r k ε B`: the same, together with the slab estimate near
  the unstable axis that the λ-lemma needs for the Lipschitz constants of the iterated graph
  transform to tend to zero.

## Main results

* `SymplecticGeometry.BoxEstimates.congr`, `SymplecticGeometry.SlabBoxEstimates.congr`: the box
  estimates depend only on the values of the map on the box.
* `SymplecticGeometry.BoxEstimates.mono`, `SymplecticGeometry.SlabBoxEstimates.mono`: the box
  estimates, with or without the slab estimate, hold on every smaller box.

* `SymplecticGeometry.norm_fst_apply_le_mul_norm_fst` and
  `SymplecticGeometry.mul_norm_snd_le_norm_snd_apply`: on the box, `F` multiplies the norm of the
  stable coordinate by at most `k`, and that of the unstable coordinate by at least `m` when
  `m + ε ≤ ‖B⁻¹‖⁻¹`.
* `SymplecticGeometry.mul_norm_snd_le_and_norm_fst_le`: the cone step for vectors, from the two
  Lipschitz estimates of the box written for a single vector and its image. Its two halves are
  `ContinuousLinearEquiv.mul_norm_le_norm_of_norm_sub_apply_le`, the lower bound on the unstable
  part (in `SymplecticGeometry/Analysis/Normed/Operator/LowerBound.lean`), and
  `SymplecticGeometry.norm_fst_le_of_mul_norm_snd_le`, the cone condition.
* `SymplecticGeometry.BoxEstimates.mul_norm_snd_sub_le_and_norm_fst_sub_le`: the cone step. When
  `k S + ε ≤ m S`, `F` keeps the unstable cone `‖Δx‖ ≤ S ‖Δy‖` of differences of points of the
  box, and multiplies the unstable part of such a difference by at least `m`.
* `SymplecticGeometry.BoxEstimates.lipschitzOnWith`: a map with the box estimates is Lipschitz on
  the box, with the constant `k + ‖B‖ + 2 ε`.
* `SymplecticGeometry.exists_forall_iterate_mem_graphIter`: for `k ≤ 1 ≤ m` and a slope bound
  `S` preserved by `F`, each point of the graph of the `n`-th map is `F^[n]` of a point of the
  graph of `g₀` whose iterates `F^[j]`, `j ≤ n`, stay in the box.
* `SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith`: the λ-lemma at integer times,
  uniform in the disc. For `k < 1 < m` and every `τ > 0` there is `N`, which does not depend on
  `g₀`, such that for every `S`-Lipschitz `g₀` on the ball of radius `ρ₀` with values in the
  ball of radius `r`, and every `n ≥ N`, the `n`-th map is defined on the whole ball of radius `r`,
  is `τ`-Lipschitz there and has sup norm at most `τ`, with orbits kept in the box.

## Implementation notes

`SymplecticGeometry.exists_forall_iterate_mem_graphIter` is proved from Tau Ceti's
`TauCeti.graphIter_spec`, by induction on `n` with `TauCeti.graphIter_succ`. The proof of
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

/-- The box estimates of the λ-lemma for a map `F` of `Eₛ × Eᵤ` on the box `‖x‖ ≤ r`, `‖y‖ ≤ r`:
`F` keeps the unstable axis `x = 0` and the stable axis `y = 0` of the box, its stable component
is `k`-Lipschitz in `x` up to an `ε`-Lipschitz error in `y`, and its unstable component is the
linear map `B` in `y` up to an `ε`-Lipschitz error. With the slab estimate of
`SymplecticGeometry.SlabBoxEstimates` and conditions on the constants, these are the hypotheses of
Tau Ceti's λ-lemma `TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`. -/
structure BoxEstimates (F : Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) (k ε : ℝ≥0) (B : Eᵤ ≃L[ℝ] Eᵤ) : Prop where
  /-- `F` keeps the unstable axis `x = 0` of the box. -/
  fst_apply_zero_left : ∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0
  /-- `F` keeps the stable axis `y = 0` of the box. -/
  snd_apply_zero_right : ∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0
  /-- The stable component is `k`-Lipschitz in `x` up to an `ε`-Lipschitz error in `y`. -/
  norm_fst_sub_le : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
    ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖(F p).1 - (F q).1‖ ≤ k * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖
  /-- The unstable component is `B` in `y` up to an `ε`-Lipschitz error. -/
  norm_snd_sub_sub_le : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
    ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖(F p).2 - (F q).2 - B (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖)

/-- The box estimates of `SymplecticGeometry.BoxEstimates` together with the slab estimate: for
every `η > 0` there is `δ > 0` such that, on the points of the box in the slab `‖x‖ ≤ δ` around
the unstable axis, the stable component of `F` is `k`-Lipschitz in `x` up to an `η`-Lipschitz
error in `y`. -/
structure SlabBoxEstimates (F : Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) (k ε : ℝ≥0) (B : Eᵤ ≃L[ℝ] Eᵤ) : Prop
    extends BoxEstimates F r k ε B where
  /-- Near the unstable axis, the error in `y` of the stable component is arbitrarily small. -/
  exists_norm_fst_sub_le : ∀ η : ℝ≥0, 0 < η → ∃ δ > 0,
    ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ‖p.1‖ ≤ δ → ‖q.1‖ ≤ δ →
        ‖(F p).1 - (F q).1‖ ≤ k * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖

/-- The box estimates depend only on the values of the map on the box. -/
theorem BoxEstimates.congr {F G : Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ} {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ}
    (hF : BoxEstimates F r k ε B)
    (h : EqOn F G (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :
    BoxEstimates G r k ε B where
  fst_apply_zero_left y hy := by
    rw [← h (Prod.zero_mk_mem_closedBall_prod_iff.2 (mem_closedBall_zero_iff.1 hy))]
    exact hF.fst_apply_zero_left y hy
  snd_apply_zero_right x hx := by
    rw [← h (Prod.mk_zero_mem_closedBall_prod_iff.2 (mem_closedBall_zero_iff.1 hx))]
    exact hF.snd_apply_zero_right x hx
  norm_fst_sub_le p hp q hq := by
    rw [← h hp, ← h hq]
    exact hF.norm_fst_sub_le p hp q hq
  norm_snd_sub_sub_le p hp q hq := by
    rw [← h hp, ← h hq]
    exact hF.norm_snd_sub_sub_le p hp q hq

/-- The box estimates with the slab estimate depend only on the values of the map on the box. -/
theorem SlabBoxEstimates.congr {F G : Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ} {k ε : ℝ≥0}
    {B : Eᵤ ≃L[ℝ] Eᵤ} (hF : SlabBoxEstimates F r k ε B)
    (h : EqOn F G (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :
    SlabBoxEstimates G r k ε B where
  toBoxEstimates := hF.toBoxEstimates.congr h
  exists_norm_fst_sub_le η hη := by
    obtain ⟨δ, hδ, hF'⟩ := hF.exists_norm_fst_sub_le η hη
    refine ⟨δ, hδ, fun p hp q hq hpδ hqδ ↦ ?_⟩
    rw [← h hp, ← h hq]
    exact hF' p hp q hq hpδ hqδ

/-- The box estimates on a box hold on every smaller box. -/
theorem BoxEstimates.mono {r' : ℝ} (hF : BoxEstimates F r k ε B) (hr : r' ≤ r) :
    BoxEstimates F r' k ε B :=
  have hsub : closedBall (0 : Eₛ) r' ×ˢ closedBall (0 : Eᵤ) r' ⊆
      closedBall 0 r ×ˢ closedBall 0 r :=
    closedBall_prod_closedBall_subset_of_le hr
  { fst_apply_zero_left := fun y hy ↦
      hF.fst_apply_zero_left y (closedBall_subset_closedBall hr hy)
    snd_apply_zero_right := fun x hx ↦
      hF.snd_apply_zero_right x (closedBall_subset_closedBall hr hx)
    norm_fst_sub_le := fun p hp q hq ↦ hF.norm_fst_sub_le p (hsub hp) q (hsub hq)
    norm_snd_sub_sub_le := fun p hp q hq ↦ hF.norm_snd_sub_sub_le p (hsub hp) q (hsub hq) }

/-- The box estimates with the slab estimate on a box hold on every smaller box, with the same
width `δ` of the slab for each `η`. -/
theorem SlabBoxEstimates.mono {r' : ℝ} (hF : SlabBoxEstimates F r k ε B) (hr : r' ≤ r) :
    SlabBoxEstimates F r' k ε B :=
  have hsub : closedBall (0 : Eₛ) r' ×ˢ closedBall (0 : Eᵤ) r' ⊆
      closedBall 0 r ×ˢ closedBall 0 r :=
    closedBall_prod_closedBall_subset_of_le hr
  { toBoxEstimates := hF.toBoxEstimates.mono hr
    exists_norm_fst_sub_le := fun η hη ↦ (hF.exists_norm_fst_sub_le η hη).imp
      fun _ ⟨hδ, h⟩ ↦ ⟨hδ, fun p hp q hq ↦ h p (hsub hp) q (hsub hq)⟩ }

omit [NormedSpace ℝ Eᵤ] in
/-- A map of `Eₛ × Eᵤ` that keeps the unstable axis `x = 0` of the box and whose stable component
is `k`-Lipschitz in the stable coordinate, up to an error in the unstable one, multiplies the norm
of the stable coordinate of a point of the box by at most `k`. -/
theorem norm_fst_apply_le_mul_norm_fst
    (hF₁₀ : ∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0)
    (hF₁ : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ‖(F p).1 - (F q).1‖ ≤ k * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖)
    {x : Eₛ × Eᵤ} (hx : x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ‖(F x).1‖ ≤ k * ‖x.1‖ := by
  simpa [hF₁₀ x.2 hx.2] using
    hF₁ x hx (0, x.2) (Prod.zero_mk_mem_closedBall_prod_iff.2 (mem_closedBall_zero_iff.1 hx.2))

/-- A map of `Eₛ × Eᵤ` that keeps the stable axis `y = 0` of the box and whose unstable component
is `B` on unstable coordinates, up to an error bounded by `ε`, with `m + ε ≤ ‖B⁻¹‖⁻¹`, multiplies
the norm of the unstable coordinate of a point of the box by at least `m`. -/
theorem mul_norm_snd_le_norm_snd_apply [CompleteSpace Eᵤ]
    (hF₂₀ : ∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0)
    (hF₂ : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ‖(F p).2 - (F q).2 - B (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖))
    {m : ℝ≥0} (hm : 0 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹)
    {x : Eₛ × Eᵤ} (hx : x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    m * ‖x.2‖ ≤ ‖(F x).2‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hx.2)
  have := (mul_norm_sub_le_and_exists_snd_eq (S := 0) (g := fun _ ↦ x.1) hF₂₀ hF₂ hm
    (by simpa using hmε) hr le_rfl (LipschitzWith.const x.1).lipschitzOnWith
    (fun _ _ ↦ hx.1)).1 x.2 hx.2 0 (mem_closedBall_self hr)
  simpa [hF₂₀ x.1 hx.1] using this

omit [NormedSpace ℝ Eᵤ] in
/-- **The cone condition for vectors.** Let `k S + ε ≤ m S'`, and let `v`, `w` be vectors of
`Eₛ × Eᵤ` with `‖w.1‖ ≤ k ‖v.1‖ + ε ‖v.2‖` and `m ‖v.2‖ ≤ ‖w.2‖`. If `v` lies in the unstable cone
`‖v.1‖ ≤ S ‖v.2‖`, then `w` lies in the cone `‖w.1‖ ≤ S' ‖w.2‖`. -/
theorem norm_fst_le_of_mul_norm_snd_le {m S S' : ℝ≥0} (hS : k * S + ε ≤ m * S')
    {v w : Eₛ × Eᵤ} (h₁ : ‖w.1‖ ≤ k * ‖v.1‖ + ε * ‖v.2‖) (h₂ : m * ‖v.2‖ ≤ ‖w.2‖)
    (hv : ‖v.1‖ ≤ S * ‖v.2‖) : ‖w.1‖ ≤ S' * ‖w.2‖ := by
  have hS' : (k : ℝ) * S + ε ≤ m * S' := by exact_mod_cast hS
  calc ‖w.1‖ ≤ k * ‖v.1‖ + ε * ‖v.2‖ := h₁
    _ ≤ k * (S * ‖v.2‖) + ε * ‖v.2‖ := by gcongr
    _ = (k * S + ε) * ‖v.2‖ := by ring
    _ ≤ (m * S') * ‖v.2‖ := by gcongr
    _ = S' * (m * ‖v.2‖) := by ring
    _ ≤ S' * ‖w.2‖ := by gcongr

/-- **The cone step for vectors.** Let `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S'`, and let
`v`, `w` be vectors of `Eₛ × Eᵤ` with `‖w.1‖ ≤ k ‖v.1‖ + ε ‖v.2‖` and
`‖w.2 - B v.2‖ ≤ ε (‖v.1‖ + ‖v.2‖)`. If `v` lies in the unstable cone `‖v.1‖ ≤ S ‖v.2‖`, then
`m ‖v.2‖ ≤ ‖w.2‖`, and `w` lies in the cone `‖w.1‖ ≤ S' ‖w.2‖`. -/
theorem mul_norm_snd_le_and_norm_fst_le {m S S' : ℝ≥0}
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S')
    {v w : Eₛ × Eᵤ} (h₁ : ‖w.1‖ ≤ k * ‖v.1‖ + ε * ‖v.2‖)
    (h₂ : ‖w.2 - B v.2‖ ≤ ε * (‖v.1‖ + ‖v.2‖)) (hv : ‖v.1‖ ≤ S * ‖v.2‖) :
    m * ‖v.2‖ ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ S' * ‖w.2‖ := by
  have hy : (m : ℝ) * ‖v.2‖ ≤ ‖w.2‖ := by
    refine B.mul_norm_le_norm_of_norm_sub_apply_le hmS (h₂.trans ?_)
    push_cast
    nlinarith [ε.coe_nonneg, norm_nonneg v.2]
  exact ⟨hy, norm_fst_le_of_mul_norm_snd_le hS h₁ hy hv⟩

/-- **The cone step.** Let `F` satisfy the box estimates with `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and
`k S + ε ≤ m S`. If two points `p`, `q` of the box differ by a vector of the unstable cone
`‖Δx‖ ≤ S ‖Δy‖`, then `F` multiplies the norm of the unstable part `Δy` of their difference by at
least `m`, and `F p`, `F q` again differ by a vector of that cone. -/
theorem BoxEstimates.mul_norm_snd_sub_le_and_norm_fst_sub_le (hF : BoxEstimates F r k ε B)
    {m S : ℝ≥0} (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹)
    (hS : k * S + ε ≤ m * S) {p q : Eₛ × Eᵤ}
    (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hpq : ‖p.1 - q.1‖ ≤ S * ‖p.2 - q.2‖) :
    m * ‖p.2 - q.2‖ ≤ ‖(F p).2 - (F q).2‖ ∧
      ‖(F p).1 - (F q).1‖ ≤ S * ‖(F p).2 - (F q).2‖ :=
  mul_norm_snd_le_and_norm_fst_le (v := p - q) (w := F p - F q) hmS hS
    (by simpa using hF.norm_fst_sub_le p hp q hq) (by simpa using hF.norm_snd_sub_sub_le p hp q hq)
    (by simpa using hpq)

/-- A map with the box estimates is Lipschitz on the box, for the sup norm of `Eₛ × Eᵤ`, with
the constant `k + ‖B‖ + 2 ε`. -/
theorem BoxEstimates.lipschitzOnWith (hF : BoxEstimates F r k ε B) :
    LipschitzOnWith (k + ‖(B : Eᵤ →L[ℝ] Eᵤ)‖₊ + 2 * ε) F
      (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have h2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
  have hB : ‖B (p.2 - q.2)‖ ≤ ‖(B : Eᵤ →L[ℝ] Eᵤ)‖ * ‖p - q‖ :=
    ((B : Eᵤ →L[ℝ] Eᵤ).le_opNorm _).trans (by gcongr)
  have hx := hF.norm_fst_sub_le p hp q hq
  have hy := (norm_sub_norm_le _ _).trans (hF.norm_snd_sub_sub_le p hp q hq)
  have hk := k.coe_nonneg
  have hε := ε.coe_nonneg
  have hn := norm_nonneg (B : Eᵤ →L[ℝ] Eᵤ)
  push_cast
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_left h2 hε,
      mul_nonneg hn (norm_nonneg (p - q)), mul_nonneg hε (norm_nonneg (p - q))]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hε, mul_le_mul_of_nonneg_left h2 hε,
      mul_nonneg hk (norm_nonneg (p - q)), mul_nonneg hε (norm_nonneg (p - q))]


/-- The orbits of the iterated graph transform stay in the box, for `k ≤ 1 ≤ m` and a slope bound
`S` preserved by `F`: each point `(gₙ z, z)` of the graph of the `n`-th map over the ball of radius
`min (m ^ n * ρ₀) r` is `F^[n]` of a point `(g₀ w, w)` of the graph of `g₀` whose iterates
`F^[j]`, `j ≤ n`, all lie in the box `closedBall 0 r ×ˢ closedBall 0 r`. The Lipschitz and
sup-norm bounds of the `n`-th map are those of `TauCeti.graphIter_spec`. -/
theorem exists_forall_iterate_mem_graphIter [CompleteSpace Eᵤ]
    (hF : BoxEstimates F r k ε B)
    {m S : ℝ≥0} (hk : k ≤ 1) (hm : 1 ≤ m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {g₀ : Eᵤ → Eₛ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ₀r : ρ₀ ≤ r)
    (hg₀ : LipschitzOnWith S g₀ (closedBall 0 ρ₀))
    (hg₀r : MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r)) (n : ℕ) :
    ∀ z ∈ closedBall (0 : Eᵤ) (min ((m : ℝ) ^ n * ρ₀) r), ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ j ≤ n, F^[j] (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        F^[n] (g₀ w, w) = (graphIter F m ρ₀ r g₀ n z, z) := by
  have hr : 0 ≤ r := hρ₀.trans hρ₀r
  have hspec := graphIter_spec hF.fst_apply_zero_left hF.snd_apply_zero_right hF.norm_fst_sub_le
    hF.norm_snd_sub_sub_le hk hm hmS hS hρ₀ hρ₀r hg₀ hg₀r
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
    obtain ⟨y, hy, hFy⟩ := (graphIter_succ (L := S) hF.fst_apply_zero_left
      hF.snd_apply_zero_right hr (fun p hp q hq _ _ ↦ hF.norm_fst_sub_le p hp q hq)
      hF.norm_snd_sub_sub_le hm hmS hρ₀ hρ₀r hkn hkn (hspec n).2.1 (hspec n).2.1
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
    (hF : SlabBoxEstimates F r k ε B)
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
  obtain ⟨δ, hδ, hδη⟩ := hF.exists_norm_fst_sub_le η hη
  obtain ⟨N, hN⟩ := (hsup.eventually (ge_mem_nhds hδ)).exists
  have hgeom : Tendsto (fun j : ℕ ↦ S * (k / m) ^ j) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      ((div_lt_one (zero_lt_one.trans hm)).2 hkm)).const_mul S
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hgeom.eventually (ge_mem_nhds (half_pos hτ)))
  refine ⟨max (max N₁ N₂) (N + J), fun g₀ hg₀ hg₀r n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hfill : min ((m : ℝ) ^ (N + j) * ρ₀) r = r := min_eq_right (hN₁ _ (by omega))
  have horb := exists_forall_iterate_mem_graphIter hF.toBoxEstimates hk.le hm.le hmS hS hρ₀.le
    hρ₀r hg₀ hg₀r (N + j)
  have hspec := graphIter_spec hF.fst_apply_zero_left hF.snd_apply_zero_right hF.norm_fst_sub_le
    hF.norm_snd_sub_sub_le hk.le hm.le hmS hS hρ₀.le hρ₀r hg₀ hg₀r (N + j)
  have hlip := graphIter_lipschitzOnWith hF.fst_apply_zero_left hF.snd_apply_zero_right
    hF.norm_fst_sub_le hF.norm_snd_sub_sub_le hk hm hmS hS hρ₀.le hρ₀r hg₀ hg₀r hδ.le hδη hN j
  rw [hfill] at horb hspec hlip
  rw [hη_def, mul_div_cancel_left₀ _ (tsub_pos_of_lt hkm).ne'] at hlip
  refine ⟨horb, hlip.weaken ?_, fun z hz ↦ (hspec.2.2 z hz).trans (hN₂ _ (by omega))⟩
  calc S * (k / m) ^ j + τ / 2 ≤ τ / 2 + τ / 2 := by
        gcongr; exact hJ j (by omega)
    _ = τ := add_halves τ

end SymplecticGeometry

end
