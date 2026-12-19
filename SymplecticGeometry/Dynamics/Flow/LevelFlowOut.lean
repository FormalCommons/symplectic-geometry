/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Dynamics.Flow.Invariant
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Topology.Algebra.Support

/-!
# The weighted flow-out of a function from a level

Let `Φ` be a flow on a topological space `M`, `G : M → ℝ`, `O` a set invariant under `Φ`,
`f : M → ℝ` and `β : ℝ → ℝ`. On a point `x` of `O` whose orbit meets the level `{G = 0}`, at the
time `s = Flow.levelCrossingTime Φ G 0 x` and the point `π x = Φ s x`, the function
`Flow.levelFlowOut Φ G O f β` is `f (π x) * β (-s)`, and it is `0` elsewhere. Thus
`x = Φ (-s) (π x)`, and the weight is taken at the time of `x` along the orbit of its crossing
point: when the orbits of `O` meet the level at most once, the function is `f y * β t` at
`Φ t y`, for `y` on the level in `O` (`Flow.levelFlowOut_flow_apply_of_mem`).

Its support lies in the image of `Function.support β ×ˢ (Function.support f ∩ G ⁻¹' {0})` under
`(t, y) ↦ Φ t y`, so it has compact support when `β` does and `tsupport f` meets the level in a
compact set. Its smoothness, and its derivative along the field, for the flow of a vector field
that crosses the level upwards, are in `SymplecticGeometry.Geometry.Manifold.Flow.LevelFlowOut`.

## Main definitions

* `Flow.levelFlowOut`: the weighted flow-out of `f` from the level `{G = 0}` inside `O`.

## Main results

* `Flow.levelFlowOut_flow_apply`, `Flow.levelFlowOut_flow_apply_of_mem`: its values along an
  orbit.
* `Flow.support_levelFlowOut_subset`, `Flow.tsupport_levelFlowOut_subset`,
  `Flow.hasCompactSupport_levelFlowOut`: its support lies in the flow-out of the part of the level
  where `f` is nonzero, for the times where `β` is nonzero.
-/

public section

open Function Set

namespace Flow

variable {M : Type*} [TopologicalSpace M] {Φ : Flow ℝ M} {G : M → ℝ} {O : Set M} {f : M → ℝ}
  {β : ℝ → ℝ} {x : M}

variable (Φ G O f β) in
/-- **The weighted flow-out from a level.** For a flow `Φ`, a function `G`, a set `O`, a function
`f` and a weight `β : ℝ → ℝ`, the function that is `f (Φ s x) * β (-s)` at a point `x` of `O`
whose orbit meets the level `{G = 0}`, with `s = Flow.levelCrossingTime Φ G 0 x`, and `0`
elsewhere: the value of `f` where the orbit crosses the level, times the weight at the time of `x`
along the orbit of that point. -/
noncomputable def levelFlowOut : M → ℝ :=
  (O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator fun x ↦
    f (Φ (levelCrossingTime Φ G 0 x) x) * β (-levelCrossingTime Φ G 0 x)

variable (Φ G O f β) in
/-- The definition of `Flow.levelFlowOut`. -/
theorem levelFlowOut_def : levelFlowOut Φ G O f β = (O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator
    fun x ↦ f (Φ (levelCrossingTime Φ G 0 x) x) * β (-levelCrossingTime Φ G 0 x) :=
  (rfl)

/-- The weighted flow-out at a point of `O` whose orbit meets the level `{G = 0}`. -/
theorem levelFlowOut_of_mem (hx : x ∈ O ∩ {x | ∃ t, G (Φ t x) = 0}) :
    levelFlowOut Φ G O f β x =
      f (Φ (levelCrossingTime Φ G 0 x) x) * β (-levelCrossingTime Φ G 0 x) := by
  rw [levelFlowOut_def, indicator_of_mem hx]

/-- The weighted flow-out vanishes off the points of `O` whose orbits meet the level `{G = 0}`. -/
theorem levelFlowOut_of_notMem (hx : x ∉ O ∩ {x | ∃ t, G (Φ t x) = 0}) :
    levelFlowOut Φ G O f β x = 0 := by
  rw [levelFlowOut_def, indicator_of_notMem hx]

/-- **The weighted flow-out along an orbit.** If `O` is invariant and the orbits of its points
meet the level `{G = 0}` at most once, then the weighted flow-out at `Φ t x` is the weighted
flow-out at `x` with the weight shifted by `t`. -/
theorem levelFlowOut_flow_apply (hOinv : IsInvariant Φ O)
    (huniq : ∀ y ∈ O, {t | G (Φ t y) = 0}.Subsingleton) (t : ℝ) (x : M) :
    levelFlowOut Φ G O f β (Φ t x) = levelFlowOut Φ G O f (fun r ↦ β (t + r)) x := by
  have hWinv := hOinv.inter (isInvariant_setOfPred_exists_apply_eq Φ G 0)
  by_cases hx : x ∈ O ∩ {x | ∃ t, G (Φ t x) = 0}
  · rw [levelFlowOut_of_mem (hWinv t hx), levelFlowOut_of_mem hx,
      flow_levelCrossingTime_flow_of_subsingleton (huniq x hx.1) hx.2,
      levelCrossingTime_flow_of_subsingleton (huniq x hx.1) hx.2, neg_sub, sub_eq_add_neg]
  · rw [levelFlowOut_of_notMem (by rwa [hWinv.flow_apply_mem_iff]), levelFlowOut_of_notMem hx]

/-- **The weighted flow-out along the orbit of a point of the level.** If `O` is invariant and the
orbits of its points meet the level `{G = 0}` at most once, then for `y` on the level in `O` the
weighted flow-out at `Φ t y` is `f y * β t`. -/
theorem levelFlowOut_flow_apply_of_mem (hOinv : IsInvariant Φ O)
    (huniq : ∀ y ∈ O, {t | G (Φ t y) = 0}.Subsingleton) {y : M} (hyO : y ∈ O) (hy : G y = 0)
    (t : ℝ) : levelFlowOut Φ G O f β (Φ t y) = f y * β t := by
  rw [levelFlowOut_flow_apply hOinv huniq, levelFlowOut_of_mem ⟨hyO, 0, by rwa [map_zero_apply]⟩,
    levelCrossingTime_eq_zero_of_subsingleton (huniq y hyO) hy, map_zero_apply, neg_zero,
    add_zero]

/-- **The support of the weighted flow-out.** A point where `Flow.levelFlowOut Φ G O f β` does not
vanish is `Φ t y` for a point `y` of the level `{G = 0}` with `f y ≠ 0` and a time `t` with
`β t ≠ 0`. -/
theorem support_levelFlowOut_subset :
    support (levelFlowOut Φ G O f β) ⊆
      (fun p : ℝ × M ↦ Φ p.1 p.2) '' (support β ×ˢ (support f ∩ G ⁻¹' {0})) := by
  intro x hx
  have hxW : x ∈ O ∩ {x | ∃ t, G (Φ t x) = 0} := by
    by_contra h
    exact hx (levelFlowOut_of_notMem h)
  rw [mem_support, levelFlowOut_of_mem hxW] at hx
  obtain ⟨hf0, hβ0⟩ := mul_ne_zero_iff.1 hx
  exact ⟨(-levelCrossingTime Φ G 0 x, Φ (levelCrossingTime Φ G 0 x) x),
    ⟨hβ0, hf0, apply_flow_levelCrossingTime hxW.2⟩, map_neg_apply_map _ _ _⟩

/-- **The closed support of the weighted flow-out.** If `β` has compact support and
`tsupport f ∩ G ⁻¹' {0}` is compact, then the closed support of `Flow.levelFlowOut Φ G O f β` lies
in the image of the compact set `tsupport β ×ˢ (tsupport f ∩ G ⁻¹' {0})` under
`(t, y) ↦ Φ t y`. -/
theorem tsupport_levelFlowOut_subset [T2Space M] (hβ : HasCompactSupport β)
    (hK : IsCompact (tsupport f ∩ G ⁻¹' {0})) :
    tsupport (levelFlowOut Φ G O f β) ⊆
      (fun p : ℝ × M ↦ Φ p.1 p.2) '' (tsupport β ×ˢ (tsupport f ∩ G ⁻¹' {0})) :=
  closure_minimal (support_levelFlowOut_subset.trans (image_mono
      (prod_mono (subset_tsupport β) (inter_subset_inter_left _ (subset_tsupport f)))))
    ((hβ.isCompact.prod hK).image (Φ.continuous continuous_fst continuous_snd)).isClosed

/-- **The weighted flow-out has compact support**, if `β` has compact support and
`tsupport f ∩ G ⁻¹' {0}` is compact. -/
theorem hasCompactSupport_levelFlowOut [T2Space M] (hβ : HasCompactSupport β)
    (hK : IsCompact (tsupport f ∩ G ⁻¹' {0})) : HasCompactSupport (levelFlowOut Φ G O f β) :=
  .of_tsupport_subset_image (hβ.isCompact.prod hK)
    (Φ.continuous continuous_fst continuous_snd).continuousOn (tsupport_levelFlowOut_subset hβ hK)

end Flow

end
