/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Data.Fin.StrictAnti
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# The Morse index along a broken trajectory of a Morse–Smale negative gradient

Let `M` be a compact boundaryless manifold, `f` a Morse function on `M` and `g` a smooth
Riemannian metric on `M` for which the negative gradient of `f` is Morse–Smale
(`SymplecticGeometry.IsMorseSmaleGradient g f`). Each component of a broken trajectory of the flow
`SymplecticGeometry.negGradientFlow g hf` runs between two distinct critical points, and along it
the Morse index drops strictly (`SymplecticGeometry.IsMorseSmaleGradient.manifoldMorseIndex_lt`).
So the Morse indices of the chain of critical points of a broken trajectory decrease strictly, a
broken trajectory from `p` to `r` has at most `ind p - ind r` components, and when
`ind p ≤ ind r + 1` every broken trajectory from `p` to `r` is unbroken.

The proofs follow those of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.strictAnti_manifoldMorseIndex_of_chain`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.add_manifoldMorseIndex_le_of_chain`
and `morseBrokenTrajectoryRecords_eq_morseTrajectoryRecords`
(`TauCeti/Geometry/Manifold/Morse/Stable/Compactification.lean`), which are stated for the flow of
an adapted pseudo-gradient; here they are run for the negative gradient flow of an arbitrary
smooth metric.

## Main declarations

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `strictAnti_manifoldMorseIndex_of_chain`: the Morse index decreases strictly along the chain of
  critical points of a broken trajectory;
* `add_manifoldMorseIndex_le_of_chain`: a chain from `p` to `r` with `k` steps has
  `k + ind r ≤ ind p`;
* `manifoldMorseIndex_lt_of_mem_brokenTrajectoryRecords` and
  `manifoldMorseIndex_lt_of_mem_brokenTrajectorySpace`: a broken trajectory from `x` to `y` gives
  `ind y < ind x`;
* `brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords`: when `ind p ≤ ind r + 1`,
  broken trajectories from `p` to `r` are unbroken.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1.
-/

public section

open Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace IsMorseSmaleGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {ι : Type*} {p r : M} {c : ι → ℝ}

/-- **The Morse index drops strictly along a broken trajectory.** Let `f` be a Morse function whose
negative gradient for `g` is Morse–Smale. For a chain `x 0, …, x k` of points, consecutive ones
distinct, with a point `z j` of `W^u(x j) ∩ W^s(x (j + 1))` for the flow of `-∇f` for each `j`,
the Morse indices `j ↦ ind (x j)` decrease strictly. The `x j` are not assumed to be
critical: for `k > 0` each is a limit of a trajectory of the chain, hence a critical point. -/
theorem strictAnti_manifoldMorseIndex_of_chain (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hmorse : IsMorse 𝓘(ℝ, E) f) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
      (negGradientFlow g hf).stableSet (x j.succ)) :
    StrictAnti fun j ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x j) := by
  refine Fin.strictAnti_iff_succ_lt.2 fun j ↦ h.manifoldMorseIndex_lt hf ?_ ?_ (hxne j) (hz j)
  · -- `x j` is a rest point of the flow, being the limit in backward time of a trajectory.
    exact hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints <|
      (forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_mem_unstableSet (hz j).1)
  · exact hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints <|
      (forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_mem_stableSet (hz j).2)

/-- **A broken trajectory from `p` to `r` has at most `ind p - ind r` components.** Let `f` be a
Morse function whose negative gradient for `g` is Morse–Smale. A chain `p = x 0, …, x k = r` as in
`IsMorseSmaleGradient.strictAnti_manifoldMorseIndex_of_chain` has `k + ind r ≤ ind p`. -/
theorem add_manifoldMorseIndex_le_of_chain (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hmorse : IsMorse 𝓘(ℝ, E) f) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hx0 : x 0 = p) (hxk : x (Fin.last k) = r)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
      (negGradientFlow g hf).stableSet (x j.succ)) :
    k + manifoldMorseIndex 𝓘(ℝ, E) f r ≤ manifoldMorseIndex 𝓘(ℝ, E) f p := by
  -- Each step of the chain lowers the index by at least one.
  have := (h.strictAnti_manifoldMorseIndex_of_chain hf hmorse hxne hz).add_sub_le_nat
    (Fin.zero_le (Fin.last k))
  simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero, hx0, hxk] at this
  omega

/-- **The Morse index drops along a broken trajectory.** Let `f` be a Morse function whose
negative gradient for `g` is Morse–Smale, and `p ≠ r`. If some family records a broken trajectory
of the flow of `-∇f` from `p` to `r`, then `ind r < ind p`. -/
theorem manifoldMorseIndex_lt_of_mem_brokenTrajectoryRecords (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hmorse : IsMorse 𝓘(ℝ, E) f) (hpr : p ≠ r)
    {w : ι → M} (hw : w ∈ (negGradientFlow g hf).brokenTrajectoryRecords f p r c) :
    manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f p := by
  obtain ⟨k, x, z, hx0, hxk, -, hxne, hz, -⟩ := Flow.mem_brokenTrajectoryRecords.1 hw
  have hk := h.add_manifoldMorseIndex_le_of_chain hf hmorse hx0 hxk hxne hz
  -- A chain without steps would make `p = r`.
  obtain _ | k := k
  · exact absurd (hx0.symm.trans hxk) hpr
  · omega

/-- **The Morse index drops along a space of broken trajectories.** Let `f` be a Morse function
whose negative gradient for `g` is Morse–Smale. If the space of broken trajectories of the flow of
`-∇f` from `x` to `y` on the levels `c` is nonempty, then `ind y < ind x`. -/
theorem manifoldMorseIndex_lt_of_mem_brokenTrajectorySpace (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hmorse : IsMorse 𝓘(ℝ, E) f) {x y : M}
    {w : c ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) :
    manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x :=
  h.manifoldMorseIndex_lt_of_mem_brokenTrajectoryRecords hf hmorse
    (Flow.mem_brokenTrajectorySpace.1 hw).1 (Flow.mem_brokenTrajectorySpace.1 hw).2

/-- **Between consecutive indices broken trajectories are unbroken.** Let `f` be a Morse function
whose negative gradient for `g` is Morse–Smale, and `p ≠ r` points of `M` with
`ind p ≤ ind r + 1`. Then every broken trajectory of the flow of `-∇f` from `p` to `r` has a single
component: the records of broken trajectories from `p` to `r` are those of the trajectories from
`p` to `r`. -/
theorem brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hmorse : IsMorse 𝓘(ℝ, E) f) (hpr : p ≠ r)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f r + 1) (c : ι → ℝ) :
    (negGradientFlow g hf).brokenTrajectoryRecords f p r c =
      (negGradientFlow g hf).trajectoryRecords f p r c := by
  refine Subset.antisymm (fun w hw ↦ ?_) fun w hw ↦ ?_
  · obtain ⟨k, x, z, hx0, hxk, -, hxne, hz, hw⟩ := Flow.mem_brokenTrajectoryRecords.1 hw
    have hk := h.add_manifoldMorseIndex_le_of_chain hf hmorse hx0 hxk hxne hz
    -- A chain without steps would make `p = r`, and one with two steps would drop the index by
    -- two.
    obtain _ | _ | k := k
    · exact absurd (hx0.symm.trans hxk) hpr
    · exact Flow.mem_trajectoryRecords_of_chain_one hx0 hxk hz hw
    · omega
  · -- A trajectory from `p` to `r` makes `p` and `r` rest points of the flow.
    obtain ⟨y, hy, -⟩ := Flow.mem_trajectoryRecords.1 hw
    exact trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords g hf
      ((forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_mem_unstableSet hy.1))
      ((forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_mem_stableSet hy.2)) hpr c hw

end IsMorseSmaleGradient

end SymplecticGeometry

end
