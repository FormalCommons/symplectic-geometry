/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
import SymplecticGeometry.Topology.Separation.Regular

/-!
# Neighbourhoods of the auxiliary marks and the marks that a set follows

Let `w` be an unfolding of a chart `c` of stable curves at `b` (`SymplecticGeometry.CurveChart`,
`SymplecticGeometry.CurveChart.Unfolding`), and `φ` an isomorphism of curves with auxiliary
marks from a marked curve `m` to the curve over `b`. The moving term of a thickening datum, for
stable maps ([Pardon2016], §9.1 and Definition 9.2.5) as for Floer trajectories ([Pardon2016],
§10 and Appendix C), moves the auxiliary marks of `m` to the nearby points that a map sends into
the divisor of the datum. This file has the part of that construction that does not depend on
the map, the divisor or the family, stated for `w`, `φ` and a set `D` of points of `m`:

* `SymplecticGeometry.CurveChart.Unfolding.markNbhd w φ hS k`: an open neighbourhood of the `k`-th
  auxiliary mark of `m`, with no other auxiliary mark in its closure, with closure inside a
  given neighbourhood `S` of the auxiliary marks, and such that tuples of points of these
  neighbourhoods are carried by `φ` into the open set of `w`
  (`CurveChart.Unfolding.mapPosition_mem_of_forall_mem_markNbhd`). For stable maps `S` is the
  whole curve, for Floer trajectories the points over the punctured domain.
* `SymplecticGeometry.CurveChart.Unfolding.FollowsMarks w φ hS D`: each of these neighbourhoods
  has exactly one point of `D`; these points are the followed marks
  (`CurveChart.Unfolding.followedMarks`). They lie in `D`, are carried by `φ` into the open set
  of `w`, and so are a position of the auxiliary marks
  (`CurveChart.Unfolding.followedMarks_mem_auxiliaryPositions`).
* `SymplecticGeometry.CurveChart.Unfolding.followsMarks_of_forall_mem_closure_markNbhd`: a set
  that contains the auxiliary marks, and meets the closure of each neighbourhood only in its
  mark, is followed, and its followed marks are the auxiliary marks
  (`CurveChart.Unfolding.followedMarks_of_forall_mem_closure_markNbhd`). For `D` the points that
  the map of a thickened map or trajectory sends into the divisor, this says that the map follows
  its own extra marks. Both are the case of the auxiliary marks of the single-set lemmas
  `CurveChart.Unfolding.followsMarks_of_markNbhd_inter_eq_singleton` and
  `CurveChart.Unfolding.followedMarks_of_markNbhd_inter_eq_singleton`.
* `SymplecticGeometry.CurveChart.Unfolding.markNbhd_inter_eq_singleton_of_forall_mem_closure_diff`:
  a point `q` of the `k`-th neighbourhood in `D` is the only point where that neighbourhood meets
  `D`, once some set `N` has no other point of `D` and the closure of the neighbourhood has no
  point of `D` outside the interior of `N`. Stable maps and Floer trajectories both use it to pass
  from the continuation of a mark near the mark to the whole neighbourhood.
* `SymplecticGeometry.CurveChart.Unfolding.exists_continuousAt_followedMarks_eq`: for a family
  `D τ` of sets, indexed by a topological space, in which each auxiliary mark has a continuation
  at `τ₀` that is the only point where its neighbourhood meets `D τ`, the continuations are the
  followed marks of `D τ` for `τ` near `τ₀`. So `D τ` follows the marks near `τ₀`
  (`CurveChart.Unfolding.eventually_followsMarks`), and its followed marks tend to the
  auxiliary marks (`CurveChart.Unfolding.eventually_followedMarks_mem`). Thickened maps and
  thickened trajectories only supply their continuations. For a single set this is
  `CurveChart.Unfolding.followsMarks_of_markNbhd_inter_eq_singleton`.

The neighbourhoods come from `exists_isOpen_nhds_pi_separating`: the curve `m` is compact and
Hausdorff, since `φ` is a homeomorphism onto the curve over `b`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definition 9.2.5, §10 and Appendix C.
-/

public noncomputable section

open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace CurveChart

namespace Unfolding

open TauCeti TauCeti.NodalGluing

variable {g n r : ℕ} {c : CurveChart g n r} {b : c.B} (w : c.Unfolding b)
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  {d : FlagPairData ι Flag X} {m : Marking d (Fin n ⊕ Fin r)}
  (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
  {S : Set (Σ i, X i)} (hS : ∀ k, S ∈ 𝓝 (m.point (.inr k)))

include hS in
/-- Neighbourhoods of the auxiliary marks of `m`: open, each containing its mark and no other
mark in its closure, with closures inside `S`, and with product carried by `φ` into the open set
of the unfolding `w`. -/
theorem exists_markNbhd : ∃ N : Fin r → Set (Σ i, X i),
    (∀ k, IsOpen (N k)) ∧ (∀ k, m.point (.inr k) ∈ N k) ∧
    (∀ j k, j ≠ k → m.point (.inr j) ∉ closure (N k)) ∧ (∀ k, closure (N k) ⊆ S) ∧
    Set.univ.pi N ⊆ φ.mapPosition ⁻¹' w.U := by
  -- The curve is compact and Hausdorff, since `φ` maps it onto the fibre, which is.
  let e : (Σ i, X i) ≃ₜ (Σ i, (c.fibre b).X i) := φ.toIso.toDiffeomorph.toHomeomorph
  have : CompactSpace (Σ i, X i) := e.symm.compactSpace
  have : T2Space (Σ i, X i) := e.symm.t2Space
  have hU : φ.mapPosition ⁻¹' w.U ∈ 𝓝 (m.point ∘ Sum.inr) :=
    (w.U.isOpen.preimage φ.continuous_mapPosition).mem_nhds (by simpa using w.center_mem)
  exact exists_isOpen_nhds_pi_separating (m.point_injective.comp Sum.inr_injective) hU hS

/-- **The neighbourhoods of the auxiliary marks** in which the moving term looks for the points
that a map sends into a divisor: the `k`-th is an open set that contains the `k`-th auxiliary
mark of `m` and no other auxiliary mark in its closure, its closure lies in `S`, and a tuple with
its `k`-th point in the `k`-th set, for each `k`, is carried by `φ` into the open set of the
unfolding `w`. -/
def markNbhd (k : Fin r) : Set (Σ i, X i) :=
  (w.exists_markNbhd φ hS).choose k

theorem markNbhd_def (k : Fin r) : w.markNbhd φ hS k = (w.exists_markNbhd φ hS).choose k :=
  (rfl)

/-- The neighbourhoods of the auxiliary marks are open. -/
theorem isOpen_markNbhd (k : Fin r) : IsOpen (w.markNbhd φ hS k) :=
  (w.exists_markNbhd φ hS).choose_spec.1 k

/-- The `k`-th neighbourhood contains the `k`-th auxiliary mark. -/
theorem point_inr_mem_markNbhd (k : Fin r) : m.point (.inr k) ∈ w.markNbhd φ hS k :=
  (w.exists_markNbhd φ hS).choose_spec.2.1 k

/-- The closure of the `k`-th neighbourhood contains no other auxiliary mark. -/
theorem point_inr_notMem_closure_markNbhd {j k : Fin r} (hjk : j ≠ k) :
    m.point (.inr j) ∉ closure (w.markNbhd φ hS k) :=
  (w.exists_markNbhd φ hS).choose_spec.2.2.1 j k hjk

/-- An auxiliary mark in the closure of the `k`-th neighbourhood is the `k`-th one. -/
theorem eq_point_inr_of_mem_closure_markNbhd {j k : Fin r} {z : Σ i, X i}
    (hz : z ∈ closure (w.markNbhd φ hS k)) (hj : z = m.point (.inr j)) :
    z = m.point (.inr k) := by
  obtain rfl | hjk := eq_or_ne j k
  · exact hj
  · exact (w.point_inr_notMem_closure_markNbhd φ hS hjk (hj ▸ hz)).elim

/-- The closure of each neighbourhood lies in `S`. -/
theorem closure_markNbhd_subset (k : Fin r) : closure (w.markNbhd φ hS k) ⊆ S :=
  (w.exists_markNbhd φ hS).choose_spec.2.2.2.1 k

/-- A tuple with its `k`-th point in the `k`-th neighbourhood, for each `k`, is carried by `φ`
into the open set of the unfolding `w`. -/
theorem mapPosition_mem_of_forall_mem_markNbhd {t : Fin r → Σ i, X i}
    (ht : ∀ k, t k ∈ w.markNbhd φ hS k) : φ.mapPosition t ∈ w.U :=
  (w.exists_markNbhd φ hS).choose_spec.2.2.2.2 fun k _ ↦ ht k

/-- **A set `D` follows the auxiliary marks**: for each `k`, exactly one point of the `k`-th
neighbourhood `w.markNbhd φ hS k` lies in `D`. -/
def FollowsMarks (D : Set (Σ i, X i)) : Prop :=
  ∀ k, ∃! z, z ∈ w.markNbhd φ hS k ∧ z ∈ D

/-- A set follows the auxiliary marks if and only if, for each `k`, exactly one point of the
`k`-th neighbourhood lies in it. -/
theorem followsMarks_iff (D : Set (Σ i, X i)) :
    w.FollowsMarks φ hS D ↔ ∀ k, ∃! z, z ∈ w.markNbhd φ hS k ∧ z ∈ D :=
  Iff.rfl

variable {w φ hS} {D : Set (Σ i, X i)}

/-- **The auxiliary marks followed** by a set that follows them: the `k`-th is the point of the
`k`-th neighbourhood that lies in the set. -/
def followedMarks (h : w.FollowsMarks φ hS D) (k : Fin r) : Σ i, X i :=
  ((w.followsMarks_iff φ hS D).1 h k).exists.choose

theorem followedMarks_def (h : w.FollowsMarks φ hS D) (k : Fin r) :
    followedMarks h k = ((w.followsMarks_iff φ hS D).1 h k).exists.choose :=
  (rfl)

/-- The `k`-th followed mark lies in the `k`-th neighbourhood. -/
theorem followedMarks_mem_markNbhd (h : w.FollowsMarks φ hS D) (k : Fin r) :
    followedMarks h k ∈ w.markNbhd φ hS k :=
  ((w.followsMarks_iff φ hS D).1 h k).exists.choose_spec.1

/-- Each followed mark lies in the followed set. -/
theorem followedMarks_mem (h : w.FollowsMarks φ hS D) (k : Fin r) : followedMarks h k ∈ D :=
  ((w.followsMarks_iff φ hS D).1 h k).exists.choose_spec.2

/-- The point of the `k`-th neighbourhood that lies in a followed set is the `k`-th followed
mark. -/
theorem eq_followedMarks (h : w.FollowsMarks φ hS D) {k : Fin r} {z : Σ i, X i}
    (hz : z ∈ w.markNbhd φ hS k) (hD : z ∈ D) : z = followedMarks h k :=
  ((w.followsMarks_iff φ hS D).1 h k).unique ⟨hz, hD⟩
    ⟨followedMarks_mem_markNbhd h k, followedMarks_mem h k⟩

/-- The followed marks, carried by `φ`, lie in the open set of the unfolding. -/
theorem mapPosition_followedMarks_mem (h : w.FollowsMarks φ hS D) :
    φ.mapPosition (followedMarks h) ∈ w.U :=
  w.mapPosition_mem_of_forall_mem_markNbhd φ hS (followedMarks_mem_markNbhd h)

/-- The followed marks are a position of the auxiliary marks. -/
theorem followedMarks_mem_auxiliaryPositions (h : w.FollowsMarks φ hS D) :
    followedMarks h ∈ m.auxiliaryPositions :=
  φ.mapPosition_mem_auxiliaryPositions_iff.mp
    (w.subset_auxiliaryPositions (mapPosition_followedMarks_mem h))

variable (w φ hS)

/-- **A set that meets each neighbourhood in exactly one given point follows the marks**: if,
for each `k`, the `k`-th neighbourhood meets `D` exactly in `t k`, then `D` follows the
auxiliary marks. -/
theorem followsMarks_of_markNbhd_inter_eq_singleton {t : Fin r → Σ i, X i}
    (ht : ∀ k, w.markNbhd φ hS k ∩ D = {t k}) :
    w.FollowsMarks φ hS D := fun k ↦
  ⟨t k, (ht k).ge rfl, fun _ hz ↦ (ht k).le hz⟩

/-- If, for each `k`, the `k`-th neighbourhood meets `D` exactly in `t k`, then the followed
marks of `D` are `t`. -/
theorem followedMarks_of_markNbhd_inter_eq_singleton {t : Fin r → Σ i, X i}
    (ht : ∀ k, w.markNbhd φ hS k ∩ D = {t k}) :
    followedMarks (w.followsMarks_of_markNbhd_inter_eq_singleton φ hS ht) = t :=
  funext fun k ↦ (eq_followedMarks _ ((ht k).ge rfl).1 ((ht k).ge rfl).2).symm

/-- If `D` contains the `k`-th auxiliary mark and meets the `k`-th neighbourhood only there,
then the `k`-th neighbourhood meets `D` exactly in that mark. -/
theorem markNbhd_inter_eq_singleton_of_forall_mem {k : Fin r}
    (hD : m.point (.inr k) ∈ D)
    (h : ∀ z ∈ w.markNbhd φ hS k, z ∈ D → z = m.point (.inr k)) :
    w.markNbhd φ hS k ∩ D = {m.point (.inr k)} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨w.point_inr_mem_markNbhd φ hS k, hD⟩,
    fun z hz ↦ h z hz.1 hz.2⟩

/-- **A point that is alone in `D` near the mark, with the rest of the closure off `D`, is the
only point of `D` in the neighbourhood.** Let `q` be a point of the `k`-th neighbourhood that
lies in `D`, let `N` be a set each of whose points in `D` is `q`, and suppose that no point of the
closure of the `k`-th neighbourhood outside the interior of `N` lies in `D`. Then the `k`-th
neighbourhood meets `D` exactly in `q`. -/
theorem markNbhd_inter_eq_singleton_of_forall_mem_closure_diff {k : Fin r} {q : Σ i, X i}
    {N : Set (Σ i, X i)} (hq : q ∈ w.markNbhd φ hS k) (hqD : q ∈ D)
    (hN : ∀ z ∈ N, z ∈ D → z = q)
    (hK : ∀ z ∈ closure (w.markNbhd φ hS k) \ interior N, z ∉ D) :
    w.markNbhd φ hS k ∩ D = {q} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hq, hqD⟩, fun z ⟨hz, hzD⟩ ↦ hN z ?_ hzD⟩
  by_contra h
  exact hK z ⟨subset_closure hz, fun h' ↦ h (interior_subset h')⟩ hzD

/-- **A set through the auxiliary marks that meets the closure of each neighbourhood only in its
mark follows the marks.** This is `followsMarks_of_markNbhd_inter_eq_singleton` for the tuple of
auxiliary marks. -/
theorem followsMarks_of_forall_mem_closure_markNbhd (hD : ∀ k, m.point (.inr k) ∈ D)
    (hcl : ∀ k, ∀ z ∈ closure (w.markNbhd φ hS k), z ∈ D → z = m.point (.inr k)) :
    w.FollowsMarks φ hS D :=
  w.followsMarks_of_markNbhd_inter_eq_singleton φ hS fun k ↦
    w.markNbhd_inter_eq_singleton_of_forall_mem φ hS (hD k) fun z hz ↦
      hcl k z (subset_closure hz)

/-- The followed marks of a set through the auxiliary marks that meets the closure of each
neighbourhood only in its mark are the auxiliary marks. -/
theorem followedMarks_of_forall_mem_closure_markNbhd (hD : ∀ k, m.point (.inr k) ∈ D)
    (hcl : ∀ k, ∀ z ∈ closure (w.markNbhd φ hS k), z ∈ D → z = m.point (.inr k)) :
    followedMarks (w.followsMarks_of_forall_mem_closure_markNbhd φ hS hD hcl) =
      m.point ∘ Sum.inr :=
  w.followedMarks_of_markNbhd_inter_eq_singleton φ hS fun k ↦
    w.markNbhd_inter_eq_singleton_of_forall_mem φ hS (hD k) fun z hz ↦
      hcl k z (subset_closure hz)

section Family

variable {T : Type*} [TopologicalSpace T] {τ₀ : T} {D : T → Set (Σ i, X i)}

/-- **A family of sets whose points near the marks continue the marks follows the marks.** Let
`D τ` be sets of points of `m`, indexed by a topological space, and suppose that each auxiliary
mark `k` has a continuation `ζ`: equal to the mark at `τ₀`, continuous at `τ₀`, and for `τ` near
`τ₀` the only point where the `k`-th neighbourhood meets `D τ`. Then the tuple `ζ τ` of
these continuations, which is the tuple of auxiliary marks at `τ₀` and continuous at `τ₀`, is for
`τ` near `τ₀` the tuple of followed marks of `D τ`. -/
theorem exists_continuousAt_followedMarks_eq
    (hζ : ∀ k, ∃ ζ : T → Σ i, X i, ζ τ₀ = m.point (.inr k) ∧ ContinuousAt ζ τ₀ ∧
      ∀ᶠ τ in 𝓝 τ₀, w.markNbhd φ hS k ∩ D τ = {ζ τ}) :
    ∃ ζ : T → Fin r → Σ i, X i, ζ τ₀ = m.point ∘ Sum.inr ∧ ContinuousAt ζ τ₀ ∧
      ∀ᶠ τ in 𝓝 τ₀, ∃ h : w.FollowsMarks φ hS (D τ), followedMarks h = ζ τ := by
  choose ζ hζ₀ hζc hζ using hζ
  refine ⟨fun τ k ↦ ζ k τ, funext hζ₀, continuousAt_pi.2 hζc, ?_⟩
  filter_upwards [Filter.eventually_all.2 hζ] with τ hτ
  exact ⟨_, w.followedMarks_of_markNbhd_inter_eq_singleton φ hS hτ⟩

/-- **A family of sets whose points near the marks continue the marks follows the marks near
`τ₀`**: under the hypotheses of `CurveChart.Unfolding.exists_continuousAt_followedMarks_eq`,
`D τ` follows the auxiliary marks for `τ` near `τ₀`. -/
theorem eventually_followsMarks
    (hζ : ∀ k, ∃ ζ : T → Σ i, X i, ζ τ₀ = m.point (.inr k) ∧ ContinuousAt ζ τ₀ ∧
      ∀ᶠ τ in 𝓝 τ₀, w.markNbhd φ hS k ∩ D τ = {ζ τ}) :
    ∀ᶠ τ in 𝓝 τ₀, w.FollowsMarks φ hS (D τ) := by
  obtain ⟨ζ, -, -, hζ⟩ := w.exists_continuousAt_followedMarks_eq φ hS hζ
  exact hζ.mono fun _ ⟨h, _⟩ ↦ h

/-- **The followed marks of the family tend to the auxiliary marks**: under the hypotheses of
`CurveChart.Unfolding.exists_continuousAt_followedMarks_eq`, for each neighbourhood `N` of the
tuple of auxiliary marks, for `τ` near `τ₀`, the followed marks of `D τ`, whenever it follows the
marks, lie in `N`. -/
theorem eventually_followedMarks_mem
    (hζ : ∀ k, ∃ ζ : T → Σ i, X i, ζ τ₀ = m.point (.inr k) ∧ ContinuousAt ζ τ₀ ∧
      ∀ᶠ τ in 𝓝 τ₀, w.markNbhd φ hS k ∩ D τ = {ζ τ})
    {N : Set (Fin r → Σ i, X i)} (hN : N ∈ 𝓝 (m.point ∘ Sum.inr)) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ h : w.FollowsMarks φ hS (D τ), followedMarks h ∈ N := by
  obtain ⟨ζ, hζ₀, hζc, hζ⟩ := w.exists_continuousAt_followedMarks_eq φ hS hζ
  filter_upwards [hζ, hζc.preimage_mem_nhds (hζ₀ ▸ hN)] with τ ⟨h, hτ⟩ hτN _
  exact (congrArg (· ∈ N) hτ).mpr hτN

end Family

end Unfolding

end CurveChart

end SymplecticGeometry

end
