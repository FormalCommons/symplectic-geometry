/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Topology.Frontier

/-!
# A descending flow across a band with a set removed

Let `f` be a smooth real function on a boundaryless finite-dimensional manifold `M`, let `a ≤ b`,
and let `W ⊆ M` be a set out of which `f` cannot be left upwards: every point `y ∈ W` lies in a
subset `D ⊆ W` on whose frontier `f` is everywhere smaller than `f y`. The example to have in mind
is a union of discs `D i` around local maxima of `f`, with `f > c i` on `D i` and `f ≤ c i` on the
boundary of `D i` (`SymplecticGeometry.forall_exists_subset_frontier_lt_iUnion`).

Along a flow on which `f` never increases, an orbit starting outside such a `W` stays outside it
for all positive times (`Flow.isForwardInvariant_compl_of_forall_frontier_lt`): to enter some
`D` it would have to cross the frontier of `D`, where `f` is lower than at the point it reaches.

If moreover the band with `W` removed, `f⁻¹[a, b] \ W`, is compact and has no critical point of
`f`, there is a smooth flow along which `f` never increases, which keeps the complement of `W`,
and which lowers `f` at unit speed through the band off `W`
(`exists_flow_apply_eq_sub_diff`). Points of `W` itself may be critical, and the band inside `W`
need not be compact. For `W = ∅` this is `TauCeti.exists_flow_apply_eq_sub`. The proof takes the
flow of `TauCeti.exists_flow_apply_eq_sub_of_isCompact` for the compact set `f⁻¹[a, b] \ W` and
follows the proof of `TauCeti.exists_flow_apply_eq_sub`, with the invariance of the complement of
`W` keeping the orbit inside that compact set. In particular the time-`(b - a)` map pushes
`{f ≤ b} \ W` into `{f ≤ a} \ W` (`exists_flow_mapsTo_sublevel_diff`).

## Main declarations

* `Flow.isForwardInvariant_compl_of_forall_frontier_lt`: the complement of `W` is forward
  invariant under a flow along which `f` never increases.
* `exists_flow_apply_eq_sub_diff`: a descending flow lowering `f` at unit speed through
  `f⁻¹[a, b] \ W`.
* `exists_flow_mapsTo_sublevel_diff`: its time-`(b - a)` map carries `{f ≤ b} \ W` into
  `{f ≤ a} \ W`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

section Invariance

variable {M : Type*} [TopologicalSpace M] {f : M → ℝ} {W : Set M}

/-- **An antitone flow does not enter a set that `f` drops into.** Let `φ` be a flow along which
`f` never increases, and let every point `y` of `W` lie in a subset `D ⊆ W` with `f z < f y` for
every `z` on the frontier of `D`. Then the complement of `W` is forward invariant under `φ`. -/
theorem Flow.isForwardInvariant_compl_of_forall_frontier_lt (φ : Flow ℝ M)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    (hW : ∀ y ∈ W, ∃ D ⊆ W, y ∈ D ∧ ∀ z ∈ frontier D, f z < f y) :
    IsForwardInvariant φ Wᶜ := by
  intro t ht x hx hxt
  obtain ⟨D, hDW, hxD, hfr⟩ := hW _ hxt
  have hc : Continuous fun s ↦ φ s x := φ.continuous continuous_id continuous_const
  obtain ⟨_, ⟨s, hs, rfl⟩, hsD⟩ :=
    (isPreconnected_Icc.image _ hc.continuousOn).inter_frontier_nonempty
      ⟨_, ⟨t, right_mem_Icc.2 ht, rfl⟩, hxD⟩
      ⟨_, ⟨0, left_mem_Icc.2 ht, rfl⟩, by
        simp only [φ.map_zero_apply]; exact fun h ↦ hx (hDW h)⟩
  exact (hfr _ hsD).not_ge (hanti x hs.2)

namespace SymplecticGeometry

/-- A union of sets `D i`, with `f > c i` on `D i` and `f ≤ c i` on the frontier of `D i`, has the
property that `Flow.isForwardInvariant_compl_of_forall_frontier_lt` asks of `W`. -/
theorem forall_exists_subset_frontier_lt_iUnion {ι : Type*} {D : ι → Set M} {c : ι → ℝ}
    (hD : ∀ i, ∀ x ∈ D i, c i < f x) (hfr : ∀ i, ∀ x ∈ frontier (D i), f x ≤ c i) :
    ∀ y ∈ ⋃ i, D i, ∃ D' ⊆ ⋃ i, D i, y ∈ D' ∧ ∀ z ∈ frontier D', f z < f y := by
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  exact ⟨D i, subset_iUnion D i, hi, fun z hz ↦ (hfr i z hz).trans_lt (hD i y hi)⟩

end SymplecticGeometry

end Invariance

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ M] {f : M → ℝ} {a b : ℝ} {W : Set M}

/-- **A unit-speed descending flow across a band with a set removed.** Let `f` be smooth, and let
every point `y` of `W` lie in a subset `D ⊆ W` on whose frontier `f` is smaller than `f y`. If
`f⁻¹[a, b] \ W` is compact and contains no critical point of `f`, there is a flow `φ` on `M`,
jointly smooth in time and space, along which `f` never increases, for which the complement of
`W` is forward invariant, along which `f` strictly decreases from every point of
`f⁻¹[a, b] \ W`, and which lowers `f` at unit speed off `W`: if `x ∉ W`, `f x ≤ b`, `t ≥ 0` and
`f x - t ≥ a`, then `f (φ t x) = f x - t`. For `W = ∅` this is `TauCeti.exists_flow_apply_eq_sub`.
-/
theorem exists_flow_apply_eq_sub_diff (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hW : ∀ y ∈ W, ∃ D ⊆ W, y ∈ D ∧ ∀ z ∈ frontier D, f z < f y)
    (hcompact : IsCompact (f ⁻¹' Icc a b \ W))
    (hreg : ∀ x ∉ W, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ φ : Flow ℝ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      (∀ x, Antitone fun t ↦ f (φ t x)) ∧ IsForwardInvariant φ Wᶜ ∧
      (∀ x t, x ∉ W → a ≤ f x → f x ≤ b → 0 < t → f (φ t x) < f x) ∧
      ∀ x t, x ∉ W → 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t := by
  obtain ⟨φ, hφs, hanti, U, hU, hKU, hφU⟩ :=
    TauCeti.exists_flow_apply_eq_sub_of_isCompact hf hcompact fun x hx ↦ hreg x hx.2 hx.1.1 hx.1.2
  have hmaps := φ.isForwardInvariant_compl_of_forall_frontier_lt hanti hW
  -- After a time at which its orbit is in `U`, the orbit of `x` stays in `U` for a while.
  have hnear : ∀ x u, φ u x ∈ U → ∃ v, u < v ∧ ∀ s ∈ Ico u v, φ s x ∈ U := fun x u hu ↦
    exists_Ico_subset_of_mem_nhds ((hU.preimage (φ.continuous continuous_id
      continuous_const)).mem_nhds hu) ⟨u + 1, by linarith⟩
  refine ⟨φ, hφs, hanti, hmaps, fun x t hxW hxa hxb ht ↦ ?_, fun x t hxW ht hxt hxb ↦ ?_⟩
  · obtain ⟨v, hv, hvU⟩ := hnear x 0 (by rw [φ.map_zero_apply]; exact hKU ⟨⟨hxa, hxb⟩, hxW⟩)
    have hs : 0 < min (v / 2) t := lt_min (by linarith) ht
    have h := hφU x 0 (min (v / 2) t) hs.le fun s hs' ↦
      hvU s ⟨hs'.1, hs'.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
    rw [φ.map_zero_apply] at h
    calc f (φ t x) ≤ f (φ (min (v / 2) t) x) := hanti x (min_le_right _ _)
      _ < f x := by linarith
  -- The times `u` with `f (φ u x) = f x - u` form a closed set containing `0`, and from such a
  -- time before `t` the orbit runs in `f⁻¹[a, b] \ W`, hence in `U`, for a while.
  let S := {u : ℝ | f (φ u x) = f x - u}
  have hS : IsClosed S := isClosed_eq (hf.continuous.comp
    (φ.continuous continuous_id continuous_const)) (continuous_const.sub continuous_id)
  suffices Icc 0 t ⊆ S from this ⟨ht, le_rfl⟩
  refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (by simp [S]) ?_
  rintro u ⟨hu, hu0, hut⟩
  have hu' : f (φ u x) = f x - u := hu
  obtain ⟨v, huv, hvU⟩ := hnear x u
    (hKU ⟨⟨by rw [hu']; linarith, by rw [hu']; linarith⟩, hmaps hu0 hxW⟩)
  filter_upwards [Ioo_mem_nhdsGT huv] with s hs
  have h := hφU x u s hs.1.le fun r hr ↦ hvU r ⟨hr.1, hr.2.trans_lt hs.2⟩
  simp only [S, mem_ofPred_eq]
  linarith

/-- **Pushing a band with a set removed down.** Under the hypotheses of
`exists_flow_apply_eq_sub_diff`, and for `a ≤ b`, there is a flow `φ` on `M`, jointly smooth in
time and space, along which `f` never increases, for which the complement of `W` is forward
invariant, and whose time-`(b - a)` map carries `{f ≤ b} \ W` into `{f ≤ a} \ W`. -/
theorem exists_flow_mapsTo_sublevel_diff (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hW : ∀ y ∈ W, ∃ D ⊆ W, y ∈ D ∧ ∀ z ∈ frontier D, f z < f y)
    (hcompact : IsCompact (f ⁻¹' Icc a b \ W))
    (hreg : ∀ x ∉ W, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ φ : Flow ℝ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      (∀ x, Antitone fun t ↦ f (φ t x)) ∧ IsForwardInvariant φ Wᶜ ∧
      MapsTo (φ (b - a)) (f ⁻¹' Iic b \ W) (f ⁻¹' Iic a \ W) := by
  obtain ⟨φ, hφs, hanti, hmaps, -, hsub⟩ := exists_flow_apply_eq_sub_diff hf hW hcompact hreg
  refine ⟨φ, hφs, hanti, hmaps, fun x hx ↦ ?_⟩
  simp only [mem_sdiff, mem_preimage, mem_Iic] at hx ⊢
  obtain ⟨hxb, hxW⟩ := hx
  refine ⟨?_, hmaps (sub_nonneg.2 hab) hxW⟩
  rcases le_total a (f x) with hax | hxa
  · calc f (φ (b - a) x) ≤ f (φ (f x - a) x) := hanti x (by linarith)
      _ = a := by rw [hsub x _ hxW (by linarith) (by linarith) hxb]; ring
  · calc f (φ (b - a) x) ≤ f (φ 0 x) := hanti x (by linarith)
      _ ≤ a := by rwa [φ.map_zero_apply]

end SymplecticGeometry

end
