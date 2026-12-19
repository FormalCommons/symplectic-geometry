/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# The signed trajectory count on any slice

Let `X` be a Morse–Smale pseudo-gradient adapted to a Morse function `f` on a compact manifold,
and `p`, `q` critical points with `ind p = ind q + 1`. Tau Ceti's signed count
`TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount` sums the trajectory signs over the
points of `W^u(p) ∩ W^s(q)` on the middle level `f = (f p + f q) / 2`. This file shows that the
middle level may be replaced by any set `S` that every trajectory from `p` to `q` meets at exactly
one time: following the flow from the middle level to `S` is a bijection of the two slices
(`Flow.bijOn_inter_of_existsUnique`), and the sign is constant along the flow
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign_flow`).

## Main results

* `TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount_eq_finsum_of_existsUnique`: the signed
  count is the sum of the signs over `W^u(p) ∩ W^s(q) ∩ S`, for any set `S` that every trajectory
  from `p` to `q` meets once.
* `TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount_eq_finsum_level`: in particular `S` may be
  a level `{h = c}` of a continuous function `h` that strictly decreases along the trajectories
  from `p` to `q`, with `h q < c < h p`.
* `TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount_eq_finsum_morseTrajectorySlice`: if `X`
  is also an adapted pseudo-gradient for a second function `g`, as for the change of function of
  `SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Basic`, the signed count of `f` can be
  read on the middle level of `g`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 3 and 4 (spaces of trajectories represented on a level; the signed count).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X} {p q : M} {φp : MorseChart E f p} {φq : MorseChart E f q}
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))}
  {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))}
  {hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1}

/-- The middle-level slice is the part of `W^u(p) ∩ W^s(q)` on the level `(f p + f q) / 2`. -/
theorem morseTrajectorySlice_eq_inter (hX : IsAdaptedPseudoGradient f X) (p q : M) :
    hX.morseTrajectorySlice p q =
      hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {z | f z = (f p + f q) / 2} := by
  ext z
  simp only [mem_morseTrajectorySlice, mem_inter_iff, mem_ofPred_eq, and_assoc]

/-- **The signed count on any slice that meets each trajectory once.** Let `X` be a Morse–Smale
pseudo-gradient adapted to a Morse function `f`, linear in the Morse charts `φp` and `φq`, and
`p`, `q` critical points with `ind p = ind q + 1`. If every point of `W^u(p) ∩ W^s(q)` flows into
the set `S` at exactly one time, the signed count of the trajectories from `p` to `q` is the sum
of their signs over `W^u(p) ∩ W^s(q) ∩ S`. -/
theorem signedTrajectoryCount_eq_finsum_of_existsUnique
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {S : Set M}
    (hS : ∀ y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q, ∃! t, hX.flow t y ∈ S) :
    hX.signedTrajectoryCount φp φq op oq hpq =
      ∑ᶠ y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ S,
        hX.trajectorySign φp φq op oq hpq y := by
  have hne : p ≠ q := by rintro rfl; omega
  have hmid : ∀ y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q,
      ∃! t, hX.flow t y ∈ {z | f z = (f p + f q) / 2} := fun y hy ↦ by
    have h := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hne hy
    exact hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy (by linarith [h.1, h.2])
      (by linarith [h.1, h.2])
  choose! τ hτ using fun y hy ↦ (hS y hy).exists
  rw [signedTrajectoryCount_def, morseTrajectorySlice_eq_inter]
  refine finsum_mem_eq_of_bijOn _ (Flow.bijOn_inter_of_existsUnique
    (hX.flow.isInvariant_unstableSet_inter_stableSet p q) hS hmid fun y hy ↦ hτ y hy.1)
    fun y hy ↦ ?_
  exact (trajectorySign_flow hφp hφq hMS hf hy.1 _).symm

/-- **The signed count on a level of a decreasing function.** Let `h` be a continuous function
that strictly decreases along every trajectory from `p` to `q`, and `h q < c < h p`. Then the
signed count of the trajectories from `p` to `q` is the sum of their signs over the points of
`W^u(p) ∩ W^s(q)` on the level `h = c`. -/
theorem signedTrajectoryCount_eq_finsum_level
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {h : M → ℝ} (hh : Continuous h)
    (hanti : ∀ y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q,
      StrictAnti fun t ↦ h (hX.flow t y))
    {c : ℝ} (hc : h q < c ∧ c < h p) :
    hX.signedTrajectoryCount φp φq op oq hpq =
      ∑ᶠ y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {z | h z = c},
        hX.trajectorySign φp φq op oq hpq y :=
  signedTrajectoryCount_eq_finsum_of_existsUnique hφp hφq hMS hf fun y hy ↦
    Flow.existsUnique_apply_flow_eq_of_mem_unstableSet_inter_stableSet
      (hh.comp (hX.flow.continuous continuous_id continuous_const)) hh.continuousAt
      hh.continuousAt (hanti y hy) hy hc

/-- **The signed count on the middle level of a second function.** If `X` is also a
pseudo-gradient adapted to a second function `g`, the signed count of the trajectories of `X`
from `p` to `q`, defined with `f`, is the sum of their signs over the middle-level slice
`W^u(p) ∩ W^s(q) ∩ {g = (g p + g q) / 2}` of `g`. -/
theorem signedTrajectoryCount_eq_finsum_morseTrajectorySlice
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {g : M → ℝ}
    (hX' : IsAdaptedPseudoGradient g X) :
    hX.signedTrajectoryCount φp φq op oq hpq =
      ∑ᶠ y ∈ hX'.morseTrajectorySlice p q, hX.trajectorySign φp φq op oq hpq y := by
  have hne : p ≠ q := by rintro rfl; omega
  have hfl := hX.flow_congr hX'
  rw [morseTrajectorySlice_eq_inter, ← hfl]
  by_cases hW : (hX.flow.unstableSet p ∩ hX.flow.stableSet q).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hW
    have hg := hX'.mem_Ioo_of_mem_unstableSet_inter_stableSet hne (hfl ▸ hy₀)
    refine signedTrajectoryCount_eq_finsum_level hφp hφq hMS hf hX'.mdifferentiable.continuous
      (fun y hy ↦ hfl ▸ hX'.strictAnti_flow_of_mem_unstableSet_inter_stableSet hne (hfl ▸ hy))
      ⟨by linarith [hg.1, hg.2], by linarith [hg.1, hg.2]⟩
  · -- Without trajectories from `p` to `q`, both sums are empty.
    rw [not_nonempty_iff_eq_empty] at hW
    rw [signedTrajectoryCount_def, morseTrajectorySlice_eq_inter, hW, empty_inter, empty_inter]

end IsAdaptedPseudoGradient

end TauCeti

end
