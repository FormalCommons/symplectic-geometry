/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Families of small Lipschitz maps under a change of frame

Consider a family of maps `h τ p : F → G`, indexed by a parameter `τ` that tends along a filter
`l` and by points `p` of a set `Q`, such that for each `δ > 0`, eventually along `l`, all the maps
`h τ p` with `p ∈ Q` are `δ`-Lipschitz on a set `s` and bounded by `δ` in norm there. Such
families arise as graphs of maps that become flat, uniformly over a family of data, as a parameter
tends to a limit.

This file shows that the property survives a change of frame on both sides: for a continuous
linear map `e' : G →L[𝕜] G'` and a map `φ : F' → F` that is Lipschitz on a set `s'` and maps it
into `s`, the maps `e' ∘ h τ p ∘ φ` have the same property on `s'`
(`ContinuousLinearMap.eventually_forall_lipschitzOnWith_comp_and_norm_le`). The constants change
by the factors `‖e'‖` and the Lipschitz constant of `φ`, which the choice of `δ` absorbs. Joint
continuity of `(τ, p, z) ↦ h τ p z` gives continuity in `(τ, p)` of the transported maps at each
point of `s'` (`ContinuousOn.comp_apply_const_of_mapsTo`).

Typically `e'` and `φ` are continuous linear equivalences, or the inverse of one, between two
decompositions of a space into a pair of complementary subspaces.

## Main declarations

* `ContinuousLinearMap.eventually_forall_lipschitzOnWith_comp_and_norm_le`: the transport of
  families of small Lipschitz maps.
* `ContinuousOn.comp_apply_const_of_mapsTo`: the transport of their joint continuity.
-/

public section

open Filter Set

open scoped NNReal

variable {𝕜 F F' G G' ι X : Type*} [NontriviallyNormedField 𝕜] [PseudoEMetricSpace F]
  [PseudoEMetricSpace F'] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']

namespace ContinuousLinearMap

/-- Let `h τ p : F → G` be maps such that for every `δ > 0`, eventually along `l`, every `h τ p`
with `p ∈ Q` is `δ`-Lipschitz on `s` with norm at most `δ` there. Let `e' : G →L[𝕜] G'` be a
continuous linear map, and `φ : F' → F` a map that is Lipschitz on `s'` and maps `s'` into `s`.
Then the maps `e' ∘ h τ p ∘ φ` have the same property on `s'`. -/
theorem eventually_forall_lipschitzOnWith_comp_and_norm_le {l : Filter ι} {Q : Set X}
    {h : ι → X → F → G} {s : Set F} (e' : G →L[𝕜] G') {φ : F' → F} {K : ℝ≥0} {s' : Set F'}
    (hφ : LipschitzOnWith K φ s') (hφs : MapsTo φ s' s)
    (hh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ τ in l, ∀ p ∈ Q,
      LipschitzOnWith δ (h τ p) s ∧ ∀ z ∈ s, ‖h τ p z‖ ≤ δ)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∀ᶠ τ in l, ∀ p ∈ Q,
      LipschitzOnWith δ (e' ∘ h τ p ∘ φ) s' ∧ ∀ z ∈ s', ‖e' (h τ p (φ z))‖ ≤ δ := by
  set C : ℝ≥0 := (‖e'‖₊ + 1) * (K + 1)
  have hC : 0 < C := by positivity
  have hle : ∀ K' ≤ K + 1, ‖e'‖₊ * (δ / C * K') ≤ δ := fun K' hK' ↦ calc
    ‖e'‖₊ * (δ / C * K') ≤ (‖e'‖₊ + 1) * (δ / C * (K + 1)) := by gcongr; exact le_self_add
    _ = δ / C * C := by ring
    _ = δ := div_mul_cancel₀ δ hC.ne'
  filter_upwards [hh (δ / C) (div_pos hδ hC)] with τ hτ p hp
  obtain ⟨hL, hb⟩ := hτ p hp
  refine ⟨(e'.lipschitzWith.comp_lipschitzOnWith (hL.comp hφ hφs)).weaken
    (hle K le_self_add), fun z hz ↦ ?_⟩
  rw [← coe_nnNorm, NNReal.coe_le_coe]
  calc ‖e' (h τ p (φ z))‖₊ ≤ ‖e'‖₊ * (δ / C * 1) := by
        rw [mul_one]
        have hz' : ‖h τ p (φ z)‖₊ ≤ δ / C := mod_cast hb _ (hφs hz)
        exact (e'.le_opNNNorm _).trans (by gcongr)
    _ ≤ δ := hle 1 le_add_self

end ContinuousLinearMap

/-- If `(τ, p, z) ↦ h τ p z` is continuous on `S ×ˢ s`, then for a continuous map `e` and a map `φ`
sending `s'` into `s`, the map `(τ, p) ↦ e (h τ p (φ u))` is continuous on `S` for each `u ∈ s'`. -/
theorem ContinuousOn.comp_apply_const_of_mapsTo [TopologicalSpace ι] [TopologicalSpace X]
    {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace γ] [TopologicalSpace δ]
    {h : ι → X → α → γ} {S : Set (ι × X)} {s : Set α}
    (hh : ContinuousOn (fun x : (ι × X) × α ↦ h x.1.1 x.1.2 x.2) (S ×ˢ s)) {e : γ → δ}
    (he : Continuous e) {φ : β → α} {s' : Set β} (hφs : MapsTo φ s' s) {u : β} (hu : u ∈ s') :
    ContinuousOn (fun x : ι × X ↦ e (h x.1 x.2 (φ u))) S :=
  he.comp_continuousOn <| hh.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx ↦ ⟨hx, hφs hu⟩

end
