/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Compact
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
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
`ind p ≤ ind r + 1` every broken trajectory from `p` to `r` is unbroken. When `ind p = ind r + 1`,
every level slice of `Wᵘ(p) ∩ Wˢ(r)` is finite.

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
* `manifoldMorseIndex_pos_and_lt_of_chain`: a point of such a chain, other than a start of
  index `finrank ℝ E` or an end of index `0`, is a nondegenerate critical point of index strictly
  between `0` and `finrank ℝ E`;
* `add_manifoldMorseIndex_le_of_chain`: a chain from `p` to `r` with `k` steps has
  `k + ind r ≤ ind p`;
* `manifoldMorseIndex_lt_of_mem_brokenTrajectoryRecords` and
  `manifoldMorseIndex_lt_of_mem_brokenTrajectorySpace`: a broken trajectory from `x` to `y` gives
  `ind y < ind x`;
* `brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords`: when `ind p ≤ ind r + 1`,
  broken trajectories from `p` to `r` are unbroken;
* `finite_unstableSet_inter_stableSet_inter_level`: when `ind p = ind r + 1`, every level slice
  `Wᵘ(p) ∩ Wˢ(r) ∩ {f = c}` is finite.

The finiteness adapts the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.finite_unstableSet_inter_stableSet_inter_level`
(`TauCeti/Geometry/Manifold/Morse/Stable/Breaking.lean`): outside `(f r, f p)` the slice is
empty, and inside it is closed, hence compact, and discrete, hence finite. It differs in how the
closedness is obtained. The closedness of the records of broken trajectories
(`SymplecticGeometry.isClosed_brokenTrajectoryRecords_negGradientFlow`) holds only on levels that
are not critical values, so the slice is shown closed, and finite, on such a level `c'` in
`(f r, f p)`, where by `brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords` it is the
preimage of those records; following the flow
(`SymplecticGeometry.bijOn_negGradientFlow_levelCrossingTime`) then carries the finiteness to
every level in `(f r, f p)`.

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
      mem_criticalPoints_of_mem_unstableSet_negGradientFlow g hf (hz j).1
  · exact hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints <|
      mem_criticalPoints_of_mem_stableSet_negGradientFlow g hf (hz j).2

/-- **The critical points of a broken trajectory that get a box are saddles.** Let `f` be a Morse
function whose negative gradient is Morse–Smale, and `c 0, …, c (k + 1)` a chain of points,
consecutive ones distinct, joined by trajectories `z s` from `c s` to `c (s + 1)`. Let `c i`
be a point of the chain that is the start only if the index of the start is less than
`finrank ℝ E`, and the end only if the index of the end is positive. Then `c i` is a
nondegenerate critical point whose index is neither `0` nor `finrank ℝ E`. -/
theorem manifoldMorseIndex_pos_and_lt_of_chain (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hmorse : IsMorse 𝓘(ℝ, E) f) {k : ℕ}
    {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (hcc : ∀ j : Fin (k + 1), c j.castSucc ≠ c j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ)) (i : Fin (k + 2))
    (hi₀ : i = 0 → manifoldMorseIndex 𝓘(ℝ, E) f (c 0) < Module.finrank ℝ E)
    (hil : i = Fin.last _ → 0 < manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last _))) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (c i) ∧
      0 < manifoldMorseIndex 𝓘(ℝ, E) f (c i) ∧
      manifoldMorseIndex 𝓘(ℝ, E) f (c i) < Module.finrank ℝ E := by
  have hanti := h.strictAnti_manifoldMorseIndex_of_chain hf hmorse hcc hz
  refine ⟨?_, ?_, ?_⟩
  · exact hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (mem_criticalPoints_of_chain g hf hz i)
  · by_cases hil' : i = Fin.last _
    · exact hil' ▸ hil hil'
    · exact (Nat.zero_le _).trans_lt (hanti (Fin.lt_last_iff_ne_last.2 hil'))
  · by_cases hi₀' : i = 0
    · exact hi₀' ▸ hi₀ hi₀'
    · exact manifoldMorseIndex_lt_finrank_of_lt (hanti (Fin.pos_iff_ne_zero.2 hi₀'))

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
  refine Subset.antisymm
    (fun w hw ↦ (Flow.mem_trajectoryRecords_or_exists_chain hpr hw).resolve_right ?_)
    (trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords g hf hpr c)
  -- A chain with two steps or more would drop the index by two.
  rintro ⟨k, x, z, hx0, hxk, -, hxne, hz, -⟩
  have := h.add_manifoldMorseIndex_le_of_chain hf hmorse hx0 hxk hxne hz
  omega

/-- In consecutive index, a level slice on a level that is not a critical value is closed: it is
the preimage of the closed set of records of broken trajectories on that one level. -/
private theorem isClosed_unstableSet_inter_stableSet_inter_level_of_forall_ne
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hmorse : IsMorse 𝓘(ℝ, E) f) (hpr : p ≠ r)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f r + 1) {c : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, c ≠ f y) :
    IsClosed ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
      {x | f x = c}) := by
  have hset : (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
      {x | f x = c} = (fun x (_ : Unit) ↦ x) ⁻¹'
        (negGradientFlow g hf).brokenTrajectoryRecords f p r fun _ ↦ c := by
    rw [h.brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords hf hmorse hpr hind]
    ext x
    simp only [mem_preimage, Flow.mem_trajectoryRecords, mem_inter_iff, mem_ofPred_eq,
      forall_const]
    constructor
    · rintro ⟨hx, hxc⟩
      exact ⟨x, hx, hxc, 0, Flow.map_zero_apply _ x⟩
    · rintro ⟨y, hy, hxc, t, rfl⟩
      exact ⟨(negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet p r t
        ⟨hy.1, hy.2⟩, hxc⟩
  rw [hset]
  exact (isClosed_brokenTrajectoryRecords_negGradientFlow g hf hmorse.finite_criticalPoints
    fun _ ↦ hcrit).preimage (continuous_pi fun _ ↦ continuous_id)

/-- **Finiteness of the index-one trajectories on a level.** Let `f` be a Morse function whose
negative gradient for `g` is Morse–Smale, and `p`, `r` points of `M` with `ind p = ind r + 1`.
Then for every value `c` the level slice `Wᵘ(p) ∩ Wˢ(r) ∩ {f = c}` is finite. -/
theorem finite_unstableSet_inter_stableSet_inter_level (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1) (c : ℝ) :
    ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
      {x | f x = c}).Finite := by
  have hpr : p ≠ r := by rintro rfl; omega
  by_cases hc : f r < c ∧ c < f p
  swap
  · -- Outside `(f r, f p)` the slice is empty.
    refine finite_empty.subset fun y hy ↦ hc ?_
    exact hy.2 ▸ mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpr hy.1
  rcases eq_empty_or_nonempty ((negGradientFlow g hf).unstableSet p ∩
    (negGradientFlow g hf).stableSet r ∩ {x | f x = c}) with he | ⟨z, hz⟩
  · rw [he]
    exact finite_empty
  -- The ends of a trajectory are critical points, hence nondegenerate.
  have hp := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (mem_criticalPoints_of_mem_unstableSet_negGradientFlow g hf hz.1.1)
  have hr := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (mem_criticalPoints_of_mem_stableSet_negGradientFlow g hf hz.1.2)
  -- Choose a level `c'` between `f r` and `f p` that is not a critical value.
  obtain ⟨c', hc', hc'crit⟩ := (Ioo_infinite (hc.1.trans hc.2)).exists_notMem_finite
    (hmorse.finite_criticalPoints.image f)
  have hfin : ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
      {x | f x = c'}).Finite :=
    (h.isClosed_unstableSet_inter_stableSet_inter_level_of_forall_ne hf hmorse hpr hind.le
      fun y hy hy' ↦ hc'crit ⟨y, hy, hy'.symm⟩).isCompact.finite
      (h.isDiscrete_unstableSet_inter_stableSet_level hf hp hr hind c')
  -- Following the flow to the level `c'` is a bijection from the slice at `c`.
  exact (bijOn_negGradientFlow_levelCrossingTime g hf hpr hc hc').finite_iff_finite.2 hfin

end IsMorseSmaleGradient

end SymplecticGeometry

end
