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
tends to a limit; `SymplecticGeometry.EventuallyFlatOn` names this property. A family `h τ`
indexed by the parameter alone is stated with the one member set `(univ : Set Unit)`, as
`EventuallyFlatOn l univ (fun τ _ ↦ h τ) s`; `SymplecticGeometry.eventuallyFlatOn_univ_unit_iff`
states that form without the dummy member.

This file shows that the property survives a change of frame on both sides: for a continuous
linear map `e' : G →L[𝕜] G'` and a map `φ : F' → F` that is Lipschitz on a set `s'` and maps it
into `s`, the maps `e' ∘ h τ p ∘ φ` have the same property on `s'`
(`SymplecticGeometry.EventuallyFlatOn.comp`). The constants change
by the factors `‖e'‖` and the Lipschitz constant of `φ`, which the choice of `δ` absorbs. Joint
continuity carries over by Mathlib's `ContinuousOn.uncurry_right` followed by
`Continuous.comp_continuousOn`, so it needs no lemma here.

Typically `e'` and `φ` are continuous linear equivalences, or the inverse of one, between two
decompositions of a space into a pair of complementary subspaces.

## Main declarations

* `SymplecticGeometry.EventuallyFlatOn`: a family of maps that become flat on a set along a filter,
  uniformly over a set of members.
* `SymplecticGeometry.eventuallyFlatOn_univ_unit_iff`: the property for a family indexed by the
  parameter alone.
* `SymplecticGeometry.EventuallyFlatOn.eventually_norm_le`: the norm bound of such a family, for
  a real bound.
* `SymplecticGeometry.EventuallyFlatOn.norm_apply_eq_zero`: such a family vanishes in norm at a
  parameter that every set of the filter contains.
* `SymplecticGeometry.EventuallyFlatOn.apply_eq_zero`: for a normed codomain, such a family
  vanishes at that parameter.
* `SymplecticGeometry.EventuallyFlatOn.comp`: the transport of such families.
-/

public section

open Filter Set

open scoped NNReal

variable {𝕜 F F' G G' ι X : Type*} [NontriviallyNormedField 𝕜] [PseudoEMetricSpace F]
  [PseudoEMetricSpace F'] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']

namespace SymplecticGeometry

/-- The maps `h τ p : F → G`, for `p ∈ Q`, become flat on `s` along `l`, uniformly in `p`: for
every `δ > 0`, eventually along `l`, every `h τ p` with `p ∈ Q` is `δ`-Lipschitz on `s` and has
norm at most `δ` there. -/
def EventuallyFlatOn (l : Filter ι) (Q : Set X) (h : ι → X → F → G) (s : Set F) : Prop :=
  ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ τ in l, ∀ p ∈ Q, LipschitzOnWith δ (h τ p) s ∧ ∀ z ∈ s, ‖h τ p z‖ ≤ δ

theorem eventuallyFlatOn_iff {l : Filter ι} {Q : Set X} {h : ι → X → F → G} {s : Set F} :
    EventuallyFlatOn l Q h s ↔
      ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ τ in l, ∀ p ∈ Q,
        LipschitzOnWith δ (h τ p) s ∧ ∀ z ∈ s, ‖h τ p z‖ ≤ δ :=
  Iff.rfl

/-- A family `h τ` indexed by the parameter alone, stated with the one member set
`(univ : Set Unit)`, becomes flat on `s` along `l` if and only if, for every `δ > 0`, eventually
along `l`, `h τ` is `δ`-Lipschitz on `s` and has norm at most `δ` there. -/
theorem eventuallyFlatOn_univ_unit_iff {l : Filter ι} {h : ι → F → G} {s : Set F} :
    EventuallyFlatOn l (univ : Set Unit) (fun τ _ ↦ h τ) s ↔
      ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ τ in l, LipschitzOnWith δ (h τ) s ∧ ∀ z ∈ s, ‖h τ z‖ ≤ δ := by
  simp [eventuallyFlatOn_iff]

namespace EventuallyFlatOn

variable {l : Filter ι} {Q : Set X} {h : ι → X → F → G} {s : Set F}

/-- A family that becomes flat on `s` over `Q` becomes flat on any smaller set, over any smaller
set of members. -/
theorem mono (hh : EventuallyFlatOn l Q h s) {Q' : Set X} {s' : Set F} (hQ : Q' ⊆ Q)
    (hs : s' ⊆ s) : EventuallyFlatOn l Q' h s' :=
  eventuallyFlatOn_iff.2 fun δ hδ ↦ (eventuallyFlatOn_iff.1 hh δ hδ).mono fun _ hτ p hp ↦
    ⟨(hτ p (hQ hp)).1.mono hs, fun z hz ↦ (hτ p (hQ hp)).2 z (hs hz)⟩

/-- The norm bound of a family that becomes flat on `s` along `l`, for a real bound: for every
real `η > 0`, eventually along `l`, every `h τ p` with `p ∈ Q` has norm at most `η` on `s`. -/
theorem eventually_norm_le (hh : EventuallyFlatOn l Q h s) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ in l, ∀ p ∈ Q, ∀ z ∈ s, ‖h τ p z‖ ≤ η :=
  (eventuallyFlatOn_iff.1 hh η.toNNReal (Real.toNNReal_pos.2 hη)).mono fun _ hτ p hp z hz ↦
    Real.coe_toNNReal η hη.le ▸ (hτ p hp).2 z hz

/-- If every set of `l` contains `τ` (`pure τ ≤ l`), a family that becomes flat on `s` along `l`
has norm `0` on `s` at `τ`, for every member. -/
theorem norm_apply_eq_zero (hh : EventuallyFlatOn l Q h s) {τ : ι} (hl : pure τ ≤ l) {p : X}
    (hp : p ∈ Q) {z : F} (hz : z ∈ s) : ‖h τ p z‖ = 0 :=
  le_antisymm (le_of_forall_gt_imp_ge_of_dense fun _ hδ ↦
    mem_pure.1 (hl (hh.eventually_norm_le hδ)) p hp z hz) (norm_nonneg _)

/-- If every set of `l` contains `τ` (`pure τ ≤ l`), a family of maps into a normed group that
becomes flat on `s` along `l` vanishes on `s` at `τ`, for every member. -/
theorem apply_eq_zero {E : Type*} [NormedAddCommGroup E] {h : ι → X → F → E}
    (hh : EventuallyFlatOn l Q h s) {τ : ι} (hl : pure τ ≤ l) {p : X} (hp : p ∈ Q) {z : F}
    (hz : z ∈ s) : h τ p z = 0 :=
  norm_eq_zero.1 (hh.norm_apply_eq_zero hl hp hz)

/-- Let the maps `h τ p : F → G`, for `p ∈ Q`, become flat on `s` along `l`. Let
`e' : G →L[𝕜] G'` be a continuous linear map, and `φ : F' → F` a map that is Lipschitz on `s'`
and maps `s'` into `s`. Then the maps `e' ∘ h τ p ∘ φ`, for `p ∈ Q`, become flat on `s'` along
`l`. -/
theorem comp (hh : EventuallyFlatOn l Q h s) (e' : G →L[𝕜] G') {φ : F' → F} {K : ℝ≥0}
    {s' : Set F'} (hφ : LipschitzOnWith K φ s') (hφs : MapsTo φ s' s) :
    EventuallyFlatOn l Q (fun τ p ↦ e' ∘ h τ p ∘ φ) s' := by
  refine eventuallyFlatOn_iff.2 fun δ hδ ↦ ?_
  set C : ℝ≥0 := (‖e'‖₊ + 1) * (K + 1)
  have hC : 0 < C := by positivity
  have hle : ∀ K' ≤ K + 1, ‖e'‖₊ * (δ / C * K') ≤ δ := fun K' hK' ↦ calc
    ‖e'‖₊ * (δ / C * K') ≤ (‖e'‖₊ + 1) * (δ / C * (K + 1)) := by gcongr; exact le_self_add
    _ = δ / C * C := by ring
    _ = δ := div_mul_cancel₀ δ hC.ne'
  filter_upwards [eventuallyFlatOn_iff.1 hh (δ / C) (div_pos hδ hC)] with τ hτ p hp
  obtain ⟨hL, hb⟩ := hτ p hp
  refine ⟨(e'.lipschitzWith.comp_lipschitzOnWith (hL.comp hφ hφs)).weaken
    (hle K le_self_add), fun z hz ↦ ?_⟩
  rw [← coe_nnNorm, NNReal.coe_le_coe]
  calc ‖e' (h τ p (φ z))‖₊ ≤ ‖e'‖₊ * (δ / C * 1) := by
        rw [mul_one]
        have hz' : ‖h τ p (φ z)‖₊ ≤ δ / C := mod_cast hb _ (hφs hz)
        exact (e'.le_opNNNorm _).trans (by gcongr)
    _ ≤ δ := hle 1 le_add_self

end EventuallyFlatOn

end SymplecticGeometry

end
