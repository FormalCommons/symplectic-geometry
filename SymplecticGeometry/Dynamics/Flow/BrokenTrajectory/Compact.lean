/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Space
import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Convergence
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Breaking

/-!
# Limits of broken trajectories of a flow with a strict Lyapunov function are broken

Let `φ` be a flow of `ℝ` on a compact metrizable space `M` with finitely many rest points, and
`f : M → ℝ` a continuous strict Lyapunov function of `φ`, in the convention of
`SymplecticGeometry/Dynamics/Flow/StrictLyapunov/Basic.lean`: `f` decreases strictly along the
orbit of each point that `φ` moves. Record broken trajectories from `p` to `r` on countably many
levels `c i`, none of which is the value of `f` at a rest point (`Flow.brokenTrajectoryRecords`).
This file shows that the set of these records is closed in `ι → M`, hence compact, and so are the
spaces of broken trajectories `Flow.brokenTrajectorySpace`.

The proof does not use that unbroken trajectories are dense among broken ones. First, a limit of
records of *unbroken* trajectories is the record of a broken trajectory
(`Flow.closure_trajectoryRecords_subset`): a subsequence of the trajectories converges to a
broken trajectory (`Flow.exists_subseq_tendsto_broken_of_antitone`), and their records converge
along it (`Flow.exists_tendsto_mem_brokenTrajectoryRecords`). Then, by induction on the number of
rest points below `f p`, a broken trajectory is unbroken or splits at its first breaking point `q`
into an unbroken trajectory from `p` to `q` and a broken trajectory from `q` to `r`; the records
of the two pieces are the restrictions of the record to the levels above and below `f q`, and the
limits of the pieces glue back (`Flow.mem_brokenTrajectoryRecords_of_domRestrict`) to a broken
trajectory from `p` to `r`.

`Flow.closure_trajectoryRecords_subset` adapts the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_morseTrajectoryRecords_subset`
(`TauCeti/Geometry/Manifold/Morse/Stable/Compactification.lean`) from the flow of an adapted
Morse–Smale pseudo-gradient to any flow with a continuous strict Lyapunov function and finitely
many rest points. The splitting at the first breaking point follows the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryRecords_eq_union`
(`TauCeti/Geometry/Manifold/Morse/Stable/Concatenation.lean`). The closedness statements are
those of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectoryRecords`
(`TauCeti/Geometry/Manifold/Morse/Gluing/Compactification.lean`),
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectorySpace` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCompact_morseBrokenTrajectorySpace`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Boundary/Basic.lean`), which Tau Ceti deduces
from the density of the unbroken trajectories. The proof that the boundary of a space of broken
trajectories is closed adapts that of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectorySpaceBoundary`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Boundary/Basic.lean`).

## Main results

In the namespace `Flow`:

* `closure_trajectoryRecords_subset`: limits of records of trajectories are records of broken
  trajectories.
* `isClosed_brokenTrajectoryRecords`, `isCompact_brokenTrajectoryRecords`: the records of broken
  trajectories form a closed, hence compact, set.
* `isClosed_brokenTrajectorySpace`, `isCompact_brokenTrajectorySpace`: so do the spaces of broken
  trajectories.
* `isClosedEmbedding_brokenTrajectorySpaceConcat`: the concatenation maps are closed embeddings.
* `isClosed_brokenTrajectorySpaceBoundary`: the boundary of a space of broken trajectories is
  closed.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 and §3 (compactness of the spaces of broken
  trajectories).
-/

public section

open Filter Set Topology

namespace Flow

universe u

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type u}

/-- **A broken trajectory is unbroken or splits at its first breaking point.** For `f` continuous
and strictly decreasing along the orbit of each point that `φ` moves, and levels `c i` strictly
between `f r` and `f p`, a record of a broken trajectory from `p` to `r ≠ p` records a trajectory
from `p` to `r`, or there is a rest point `q` with `f q < f p` such that its restriction to the
levels above `f q` records a trajectory from `p` to `q` and its restriction to the levels below
`f q` records a broken trajectory from `q` to `r`. -/
private theorem brokenTrajectoryRecords_subset_union [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {p r : M} (hpr : p ≠ r)
    {c : ι → ℝ} (hc : ∀ i, c i ∈ Ioo (f r) (f p)) :
    φ.brokenTrajectoryRecords f p r c ⊆ φ.trajectoryRecords f p r c ∪
      ⋃ q ∈ {q | (∀ t, φ t q = q) ∧ f q < f p},
        ((fun w : ι → M ↦ (c ⁻¹' Ioi (f q)).domRestrict w) ⁻¹'
            φ.trajectoryRecords f p q ((c ⁻¹' Ioi (f q)).domRestrict c) ∩
          (fun w : ι → M ↦ (c ⁻¹' Iio (f q)).domRestrict w) ⁻¹'
            φ.brokenTrajectoryRecords f q r ((c ⁻¹' Iio (f q)).domRestrict c)) := by
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  intro w hw
  refine (mem_trajectoryRecords_or_exists_chain hpr hw).imp_right ?_
  -- Split at the first breaking point `x 1`.
  rintro ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw⟩
  have h1 : f (x 1) < f p := hx0 ▸ (value_apply_one_mem_Ioo_of_chain hf hanti
    (fun y ↦ apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y)) hxne hz).2
  refine mem_iUnion₂.2 ⟨x 1, ⟨hxc 1, h1⟩, ?_, ?_⟩
  · exact mem_trajectoryRecords_of_chain hf hanti hx0 rfl hz (fun i ↦ hw i)
      fun i ↦ ⟨i.property, (hc i).2⟩
  · exact mem_brokenTrajectoryRecords_of_chain hf hanti rfl hxk hxc hxne hz (fun i ↦ hw i)
      fun i ↦ i.property

variable [TopologicalSpace.MetrizableSpace M] [CompactSpace M] [Countable ι] (hf : Continuous f)
  (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
  (hfin : {y | ∀ t, φ t y = y}.Finite)
include hf hstrict hfin

/-- **Limits of trajectories are broken trajectories.** Let `M` be compact and metrizable, `φ`
have finitely many rest points, and `f` be continuous and strictly decreasing along the orbit of
each point that `φ` moves. On countably many levels `c i` strictly between `f r` and `f p`, none
of which is the value of `f` at a rest point, every limit of records of trajectories from `p` to
`r` is the record of a broken trajectory from `p` to `r`.

This is Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_morseTrajectoryRecords_subset`
for any such flow, with levels that avoid the values at the rest points in place of regular
levels. -/
theorem closure_trajectoryRecords_subset {p r : M} {c : ι → ℝ} (hc : ∀ i, c i ∈ Ioo (f r) (f p))
    (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) :
    closure (φ.trajectoryRecords f p r c) ⊆ φ.brokenTrajectoryRecords f p r c := by
  intro w hw
  obtain ⟨v, hv, hvw⟩ := mem_closure_iff_seq_limit.1 hw
  choose y hy hvy using fun n ↦ mem_trajectoryRecords.1 (hv n)
  -- A subsequence of the trajectories converges to a broken trajectory, along which the records
  -- converge.
  obtain ⟨k, x, z, s, n, hn, hx0, hxk, hxc, hxanti, hz, -, hzlim⟩ :=
    exists_subseq_tendsto_broken_of_antitone hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y))
      (fun y ↦ apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y)) hfin hy
  obtain ⟨w₀, hw₀, hlim⟩ := exists_tendsto_mem_brokenTrajectoryRecords hf hstrict hc hx0 hxk hxc
    (fun j he ↦ (hxanti (Fin.castSucc_lt_succ (i := j))).ne' (congrArg f he))
    hz (fun i j ↦ (hcrest i _ (hxc j)).symm) hzlim (w := v ∘ n) fun a ↦ hvy (n a)
  rwa [tendsto_nhds_unique (hvw.comp hn.tendsto_atTop) hlim]

/-- **Limits of broken trajectories are broken.** Let `M` be compact and metrizable, `φ` have
finitely many rest points, and `f` be continuous and strictly decreasing along the orbit of each
point that `φ` moves. On countably many levels `c i`, none of which is the value of `f` at a rest
point, the records of broken trajectories from `p` to `r` form a closed set.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectoryRecords`
proves this for the flow of an adapted Morse–Smale pseudo-gradient, as the closure of the unbroken
trajectories; here neither condition is assumed. -/
theorem isClosed_brokenTrajectoryRecords {p r : M} {c : ι → ℝ}
    (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) :
    IsClosed (φ.brokenTrajectoryRecords f p r c) := by
  -- If a level is not strictly between `f r` and `f p`, the set is empty.
  by_cases hc : ∀ i, c i ∈ Ioo (f r) (f p)
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hc
    rw [eq_empty_of_forall_notMem fun w hw ↦
      hi (level_mem_Ioo_of_mem_brokenTrajectoryRecords hf hstrict hw i)]
    exact isClosed_empty
  -- Induction on the number of rest points below `f p`, for all countable families of levels in
  -- the universe of `ι`.
  suffices H : ∀ (n : ℕ) (p : M), {y | (∀ t, φ t y = y) ∧ f y < f p}.ncard = n →
      ∀ {κ : Type u} [Countable κ] (c : κ → ℝ), (∀ i, c i ∈ Ioo (f r) (f p)) →
        (∀ i y, (∀ t, φ t y = y) → c i ≠ f y) → IsClosed (φ.brokenTrajectoryRecords f p r c) from
    H _ p rfl c hc hcrest
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro p rfl κ _ c hc hcrest
  by_cases hpr : p = r
  · -- There is no level strictly between `f r` and `f p = f r`.
    subst hpr
    have : IsEmpty κ := ⟨fun i ↦ lt_irrefl _ ((hc i).1.trans (hc i).2)⟩
    exact subsingleton_of_subsingleton.isClosed
  rw [← closure_subset_iff_isClosed]
  refine (closure_mono (brokenTrajectoryRecords_subset_union hf hstrict hpr hc)).trans ?_
  have hfinp : {q | (∀ t, φ t q = q) ∧ f q < f p}.Finite := hfin.subset fun _ hy ↦ hy.1
  rw [closure_union, hfinp.closure_biUnion]
  refine union_subset (closure_trajectoryRecords_subset hf hstrict hfin hc hcrest)
    (iUnion₂_subset fun q ⟨hqc, hqp⟩ ↦ (closure_inter_subset_inter_closure _ _).trans ?_)
  rintro w ⟨h₁, h₂⟩
  -- The limit of the first pieces is a broken trajectory from `p` to `q`, and that of the second
  -- pieces one from `q` to `r`, by induction since fewer rest points lie below `f q`.
  have hlt : {y | (∀ t, φ t y = y) ∧ f y < f q}.ncard <
      {y | (∀ t, φ t y = y) ∧ f y < f p}.ncard :=
    ncard_lt_ncard ⟨fun y hy ↦ ⟨hy.1, hy.2.trans hqp⟩,
      fun h ↦ lt_irrefl _ (h ⟨hqc, hqp⟩).2⟩ hfinp
  refine mem_brokenTrajectoryRecords_of_domRestrict (fun i ↦ hcrest i q hqc)
    (closure_trajectoryRecords_subset hf hstrict hfin (c := (c ⁻¹' Ioi (f q)).domRestrict c)
      (fun i ↦ ⟨i.property, (hc i).2⟩)
      (fun i ↦ hcrest i.val) ((Pi.continuous_domRestrict _).closure_preimage_subset _ h₁)) ?_
  exact (ih _ hlt q rfl ((c ⁻¹' Iio (f q)).domRestrict c) (fun i ↦ ⟨(hc i).1, i.property⟩)
    fun i ↦ hcrest i.val).closure_subset
      ((Pi.continuous_domRestrict _).closure_preimage_subset _ h₂)

/-- **The records of broken trajectories form a compact set**, under the hypotheses of
`Flow.isClosed_brokenTrajectoryRecords`. -/
theorem isCompact_brokenTrajectoryRecords {p r : M} {c : ι → ℝ}
    (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) :
    IsCompact (φ.brokenTrajectoryRecords f p r c) :=
  (isClosed_brokenTrajectoryRecords hf hstrict hfin hcrest).isCompact

/-- **The spaces of broken trajectories are closed** in the space of all records on their levels,
for a flow on a compact metrizable space with finitely many rest points, a continuous function
`f` strictly decreasing along the orbit of each point that the flow moves, and countably many
levels, none of those strictly between `f y` and `f x` being the value of `f` at a rest point.
The levels outside `(f y, f x)` do not matter, since a broken trajectory from `x` to `y` is
recorded only on the levels in between. -/
theorem isClosed_brokenTrajectorySpace {c : ι → ℝ} (x y : M)
    (hcrest : ∀ i : c ⁻¹' Ioo (f y) (f x), ∀ z, (∀ t, φ t z = z) → c i ≠ f z) :
    IsClosed (φ.brokenTrajectorySpace f c x y) := by
  by_cases hxy : x = y
  · rw [hxy, brokenTrajectorySpace_self]
    exact isClosed_empty
  have h : φ.brokenTrajectorySpace f c x y =
      φ.brokenTrajectoryRecords f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) :=
    Set.ext fun _ ↦ by rw [mem_brokenTrajectorySpace, and_iff_right hxy]
  rw [h]
  exact isClosed_brokenTrajectoryRecords hf hstrict hfin hcrest

/-- **The spaces of broken trajectories are compact**, under the hypotheses of
`Flow.isClosed_brokenTrajectorySpace`. -/
theorem isCompact_brokenTrajectorySpace {c : ι → ℝ} (x y : M)
    (hcrest : ∀ i : c ⁻¹' Ioo (f y) (f x), ∀ z, (∀ t, φ t z = z) → c i ≠ f z) :
    IsCompact (φ.brokenTrajectorySpace f c x y) :=
  (isClosed_brokenTrajectorySpace hf hstrict hfin x y hcrest).isCompact

/-- **The concatenation maps are closed embeddings**, under the hypotheses of
`Flow.isClosed_brokenTrajectoryRecords`: they are continuous and injective, from a compact space to
a Hausdorff one. -/
theorem isClosedEmbedding_brokenTrajectorySpaceConcat {c : ι → ℝ}
    (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
    (hrest : ∀ y, (∀ t, f (φ t y) = f y) → ∀ t, φ t y = y) {x z y : M} (hz : ∀ i, c i ≠ f z) :
    IsClosedEmbedding (brokenTrajectorySpaceConcat (x := x) (y := y) hf hanti hrest hz) :=
  have := isCompact_iff_compactSpace.1
    (isCompact_brokenTrajectorySpace hf hstrict hfin x z fun i ↦ hcrest i.val)
  have := isCompact_iff_compactSpace.1
    (isCompact_brokenTrajectorySpace hf hstrict hfin z y fun i ↦ hcrest i.val)
  (brokenTrajectorySpaceConcat hf hanti hrest hz).continuous.isClosedEmbedding
    (brokenTrajectorySpaceConcat_injective hf hanti hrest hz)

/-- **The boundary of a space of broken trajectories is closed**, under the hypotheses of
`Flow.isClosed_brokenTrajectoryRecords`, since the images of finitely many concatenation maps cover
it and each is closed.

This adapts the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectorySpaceBoundary`, which
proves this for its boundary, a different set (see `Flow.brokenTrajectorySpaceBoundary`), for the
flow of an adapted Morse–Smale pseudo-gradient of a Morse function, on levels dense between the
critical values; here none of these is assumed. -/
theorem isClosed_brokenTrajectorySpaceBoundary {c : ι → ℝ}
    (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) (x y : M) :
    IsClosed (φ.brokenTrajectorySpaceBoundary f c x y) := by
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  have hrest y := apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y)
  rw [brokenTrajectorySpaceBoundary_eq_iUnion_range hf hanti hrest fun z hz i ↦ hcrest i z hz]
  have := hfin.to_subtype
  convert isClosed_iUnion_of_finite fun q : {z | ∀ t, φ t z = z} ↦
    isClosed_iUnion_of_finite fun _ : f q ∈ Ioo (f y) (f x) ↦
      (isClosedEmbedding_brokenTrajectorySpaceConcat hf hstrict hfin hcrest hanti hrest
        fun i ↦ hcrest i q q.property).isClosed_range using 1
  ext w
  simp only [mem_iUnion, Subtype.exists, mem_ofPred_eq]
  exact ⟨fun ⟨z, ⟨hz, hfz⟩, hw⟩ ↦ ⟨z, hz, hfz, hw⟩, fun ⟨z, hz, hfz, hw⟩ ↦ ⟨z, ⟨hz, hfz⟩, hw⟩⟩

end Flow

end
