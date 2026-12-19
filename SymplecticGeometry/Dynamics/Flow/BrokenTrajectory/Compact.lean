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
import TauCeti.Data.Fin.Basic

/-!
# Limits of broken trajectories of a flow with a strict Lyapunov function are broken

Let `φ` be a flow of `ℝ` on a compact metrizable space `M` with finitely many rest points, and
`f : M → ℝ` a continuous strict Lyapunov function of `φ`, in the convention of
`SymplecticGeometry/Dynamics/Flow/StrictLyapunov/Basic.lean`: `f` decreases strictly along the
orbit of each point that `φ` moves. Record broken trajectories from `p` to `r` on countably many
levels `c i` strictly between `f r` and `f p`, none of which is the value of `f` at a rest point
(`Flow.brokenTrajectoryRecords`). This file shows that the set of these records is closed in
`ι → M`, hence compact, and so are the spaces of broken trajectories `Flow.brokenTrajectorySpace`.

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
from the density of the unbroken trajectories.

## Main results

In the namespace `Flow`:

* `mem_brokenTrajectoryRecords_of_domRestrict`: records of broken trajectories from `p` to `q` on
  the levels above `f q` and from `q` to `r` on the levels below `f q` glue to a record of a broken
  trajectory from `p` to `r`.
* `closure_trajectoryRecords_subset`: limits of records of trajectories are records of broken
  trajectories.
* `isClosed_brokenTrajectoryRecords`, `isCompact_brokenTrajectoryRecords`: the records of broken
  trajectories form a closed, hence compact, set.
* `isClosed_brokenTrajectorySpace`, `isCompact_brokenTrajectorySpace`: so do the spaces of broken
  trajectories.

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

/-- **Gluing records of broken trajectories at a rest point.** Let no level of `c` be `f q`. If
the restriction of `w` to the levels above `f q` records a broken trajectory from `p` to `q`, and
its restriction to the levels below `f q` records a broken trajectory from `q` to `r`, then `w`
records a broken trajectory from `p` to `r`, through the two chains put end to end. -/
theorem mem_brokenTrajectoryRecords_of_domRestrict {p q r : M} {c : ι → ℝ} {w : ι → M}
    (hq : ∀ i, c i ≠ f q)
    (h₁ : (c ⁻¹' Ioi (f q)).domRestrict w ∈
      φ.brokenTrajectoryRecords f p q ((c ⁻¹' Ioi (f q)).domRestrict c))
    (h₂ : (c ⁻¹' Iio (f q)).domRestrict w ∈
      φ.brokenTrajectoryRecords f q r ((c ⁻¹' Iio (f q)).domRestrict c)) :
    w ∈ φ.brokenTrajectoryRecords f p r c := by
  obtain ⟨k₁, x₁, z₁, hx0₁, hxk₁, hxc₁, hxne₁, hz₁, hrec₁⟩ := mem_brokenTrajectoryRecords.1 h₁
  obtain ⟨k₂, x₂, z₂, hx0₂, hxk₂, hxc₂, hxne₂, hz₂, hrec₂⟩ := mem_brokenTrajectoryRecords.1 h₂
  obtain ⟨h0, hxc, hxne, hz⟩ :=
    chain_append (hxk₁.trans hx0₂.symm) hxc₁ hxne₁ hz₁ hxc₂ hxne₂ hz₂
  refine mem_brokenTrajectoryRecords.2 ⟨k₁ + k₂, _, _, h0.trans hx0₁,
    Fin.append_init_last.trans hxk₂, hxc, hxne, hz, fun i ↦ ?_⟩
  rcases (hq i).lt_or_gt with h | h
  · obtain ⟨hwc, j, t, ht⟩ := hrec₂ ⟨i, h⟩
    exact ⟨hwc, Fin.natAdd k₁ j, t, by rwa [Fin.append_right]⟩
  · obtain ⟨hwc, j, t, ht⟩ := hrec₁ ⟨i, h⟩
    exact ⟨hwc, Fin.castAdd k₂ j, t, by rwa [Fin.append_left]⟩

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
  have hanti := antitone_apply_of_strictAnti hstrict
  intro w hw
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw⟩ := mem_brokenTrajectoryRecords.1 hw
  obtain _ | _ | k := k
  · exact absurd (hx0.symm.trans hxk) hpr
  · exact Or.inl (mem_trajectoryRecords_of_chain_one hx0 hxk hz hw)
  · -- Split at the first breaking point `x 1`.
    have hlt := strictAnti_apply_of_chain hf hanti
      (fun y ↦ apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y)) hxne hz
    have h1 : f (x 1) < f p := hx0 ▸ hlt Fin.zero_lt_one
    refine Or.inr (mem_iUnion₂.2 ⟨x 1, ⟨hxc 1, h1⟩, ?_, ?_⟩)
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
    exists_subseq_tendsto_broken_of_antitone hf (antitone_apply_of_strictAnti hstrict)
      (fun y ↦ apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y)) hfin hy
  obtain ⟨w₀, hw₀, hlim⟩ := exists_tendsto_mem_brokenTrajectoryRecords hf hstrict hc hx0 hxk hxc
    (fun j he ↦ (hxanti (Fin.castSucc_lt_succ (i := j))).ne' (congrArg f he))
    hz (fun i j ↦ (hcrest i _ (hxc j)).symm) hzlim (w := v ∘ n) fun a ↦ hvy (n a)
  rwa [tendsto_nhds_unique (hvw.comp hn.tendsto_atTop) hlim]

/-- **Limits of broken trajectories are broken.** Let `M` be compact and metrizable, `φ` have
finitely many rest points, and `f` be continuous and strictly decreasing along the orbit of each
point that `φ` moves. On countably many levels `c i` strictly between `f r` and `f p`, none of
which is the value of `f` at a rest point, the records of broken trajectories from `p` to `r` form
a closed set.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectoryRecords`
proves this for the flow of an adapted Morse–Smale pseudo-gradient, as the closure of the unbroken
trajectories; here neither condition is assumed. -/
theorem isClosed_brokenTrajectoryRecords {p r : M} {c : ι → ℝ} (hc : ∀ i, c i ∈ Ioo (f r) (f p))
    (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) :
    IsClosed (φ.brokenTrajectoryRecords f p r c) := by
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
  have hres (s : Set κ) : Continuous fun w : κ → M ↦ s.domRestrict w :=
    continuous_pi fun _ ↦ continuous_apply _
  have hlt : {y | (∀ t, φ t y = y) ∧ f y < f q}.ncard <
      {y | (∀ t, φ t y = y) ∧ f y < f p}.ncard :=
    ncard_lt_ncard ⟨fun y hy ↦ ⟨hy.1, hy.2.trans hqp⟩,
      fun h ↦ lt_irrefl _ (h ⟨hqc, hqp⟩).2⟩ hfinp
  refine mem_brokenTrajectoryRecords_of_domRestrict (fun i ↦ hcrest i q hqc)
    (closure_trajectoryRecords_subset hf hstrict hfin (c := (c ⁻¹' Ioi (f q)).domRestrict c)
      (fun i ↦ ⟨i.property, (hc i).2⟩)
      (fun i ↦ hcrest i.val) ((hres _).closure_preimage_subset _ h₁)) ?_
  exact (ih _ hlt q rfl ((c ⁻¹' Iio (f q)).domRestrict c) (fun i ↦ ⟨(hc i).1, i.property⟩)
    fun i ↦ hcrest i.val).closure_subset
      ((hres _).closure_preimage_subset _ h₂)

/-- **The records of broken trajectories form a compact set**, under the hypotheses of
`Flow.isClosed_brokenTrajectoryRecords`. -/
theorem isCompact_brokenTrajectoryRecords {p r : M} {c : ι → ℝ}
    (hc : ∀ i, c i ∈ Ioo (f r) (f p)) (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) :
    IsCompact (φ.brokenTrajectoryRecords f p r c) :=
  (isClosed_brokenTrajectoryRecords hf hstrict hfin hc hcrest).isCompact

/-- **The spaces of broken trajectories are closed** in the space of all records on their levels,
for a flow on a compact metrizable space with finitely many rest points, a continuous function
`f` strictly decreasing along the orbit of each point that the flow moves, and countably many
levels none of which is the value of `f` at a rest point. -/
theorem isClosed_brokenTrajectorySpace {c : ι → ℝ}
    (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) (x y : M) :
    IsClosed (φ.brokenTrajectorySpace f c x y) := by
  by_cases hxy : x = y
  · rw [hxy, brokenTrajectorySpace_self]
    exact isClosed_empty
  have h : φ.brokenTrajectorySpace f c x y =
      φ.brokenTrajectoryRecords f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) :=
    Set.ext fun _ ↦ by rw [mem_brokenTrajectorySpace, and_iff_right hxy]
  rw [h]
  exact isClosed_brokenTrajectoryRecords hf hstrict hfin (fun i ↦ i.property)
    fun i ↦ hcrest i.val

/-- **The spaces of broken trajectories are compact**, under the hypotheses of
`Flow.isClosed_brokenTrajectorySpace`. -/
theorem isCompact_brokenTrajectorySpace {c : ι → ℝ}
    (hcrest : ∀ i y, (∀ t, φ t y = y) → c i ≠ f y) (x y : M) :
    IsCompact (φ.brokenTrajectorySpace f c x y) :=
  (isClosed_brokenTrajectorySpace hf hstrict hfin hcrest x y).isCompact

end Flow

end
