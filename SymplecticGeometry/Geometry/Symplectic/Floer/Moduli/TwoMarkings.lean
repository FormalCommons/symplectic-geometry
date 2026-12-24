/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Hausdorff
import Mathlib.Topology.Sequences
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.GraphLimit
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Branch
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Iso
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.ProjOpen
import SymplecticGeometry.Topology.Perfect
import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Two markings of one sequence of Floer trajectories

Two classes of marked trajectories with the same trajectory, one with `r` and one with `s` extra
marks, are both obtained from a single class with `k` extra marks by keeping some of its marks,
along embeddings `e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover `Fin k`
(`SymplecticGeometry.Floer.markedModuli.exists_restrictMarks_eq_and_eq`). This file does the same
for two sequences `c ν` and `c' ν` of such classes with the same trajectories: along a subsequence,
the merged classes can be chosen with one `k`, `e` and `e'` for every `ν`. The covering condition
bounds `k` by `r + s`, so there are finitely many such patterns, and one of them occurs for
infinitely many `ν`.

If moreover the classes obtained from the merged ones by keeping the marks along `e` and along
`e'` converge for the Gromov topology, to `c₁` and `c₂`, then along a further subsequence the
points of the marked domains of the merged classes converge in the space of stable curves, which
is compact and metrizable, to the point of a stable tree `C`. Forgetting marks is continuous on
that space and agrees with keeping marks on the classes (`markedModuli.markedDomain_restrictMarks`),
and the space is Hausdorff. So `C`, with the marks outside the range of `markLabelEmbedding e`
forgotten and the unstable components contracted, has the point of the marked domain of `c₁`,
and is isomorphic to the marked domain of each representative of `c₁`; likewise for `e'` and
`c₂`. The contractions `C.contraction (markLabelEmbedding e)` and
`C.contraction (markLabelEmbedding e')`, followed by these isomorphisms, map `C` onto the two
limits.

The steps from here on hold for marked pre-trajectories: neither the Floer equation nor stability
enters them, and the convergence of the classes with fewer marks enters only through the
convergence of their graphs (`MarkedTrajectory.tendsto_graph_restrictMarks_of_tendsto_mk`). So
they serve marked thickened trajectories too, whose stability gives the special points that the
stability of a trajectory gives below.

The limits of `w` read through these maps follow from those for one sequence of converging graphs
(`MarkedPreTrajectory.tendsto_map_of_tendsto_toCurve`,
`MarkedPreTrajectory.mem_range_punctureLoop_of_mapClusterPt`). Keeping marks does not change the
trajectory, so `w` of a marked trajectory is `w` of the one with fewer marks, and points of the
universal curve that tend to the point of `z` in the fibre over `C` give, with fewer marks, points
that tend to the image of `z` in the domain of the limit
(`MarkedPreTrajectory.tendsto_toCurve_restrictMarks`). Off the punctures `w (zs ν)` then tends to
`w` there, and at a puncture its cluster points lie on the loop over it.

The limit rules need points of the domains whose images on the universal curve tend to the point
of a given `z` in the fibre over `C`. When `z` is neither a node nor one of the marks `x⁻`, `x⁺`,
its point lies off the closed set of the node locus and of the sections of these two marks; off
the node locus the projection of the universal curve sends neighbourhoods to neighbourhoods
(`StableCurve.image_proj_mem_nhds`), and in each fibre the points off that closed set are the
images of the punctured domain (`MarkedPreTrajectory.exists_toCurve_eq_of_notMem_nodeLocus`). So
every neighbourhood of the point of `z` eventually meets these images, and a sequence of such
points is chosen by `TauCeti.exists_seq_of_mem_innerLimit`.

Together the two rules control a component `v` of `C` that the contraction along `e` collapses
to one point while the contraction along `e'` keeps it as a component `w`. At each point of `v`
off a finite set, the value of `w` of the second limit, at the image of that point, is a limit of
values of `w` of the `ys ν`; read through the first contraction, these values tend to one point, or
cluster on one loop over a puncture. In either case they lie in a closed set on which the coordinate
`t` of the circle is injective (`MarkedPreTrajectory.exists_isClosed_injOn_of_contraction_eq`,
`PreTrajectory.punctureLoop_eq_of_fst_snd_eq`). By continuity this holds on the whole image of `w`,
where `t` is constant on a sphere and is the coordinate `t` on a cylinder. So the image of `w` is
a trivial component of the second limit (`PreTrajectory.isTrivialComponent_of_injOn`).

If every trivial component of the second limit carries three special points, nodes or the marks
`x⁻`, `x⁺`, as it does when the second limit is stable, then so does this one. Read back on `w`
through the isomorphism, they are flag points of `w` or projections onto `w` of marks of labels
`inl j`, which both embeddings keep
(`MarkedPreTrajectory.exists_three_special_of_two_lt_encard`). This is what the criterion for
trees of spheres `TreeCurve.isContractedBy_of_isContractedBy_of_three_special` needs, so a
component collapsed along `e` is collapsed along `e'`, and by symmetry the converse holds
(`MarkedPreTrajectory.isContractedBy_iff_isContractedBy`, and
`MarkedTrajectory.isContractedBy_iff_isContractedBy` for stable limits).

With the same components collapsed, forgetting along the two embeddings gives isomorphic trees
once only `x⁻` and `x⁺` are kept, by an isomorphism that commutes with the two contractions
(`TreeCurve.exists_iso_reindex_forget_of_isContractedBy_iff`). Read through `f₁` and `f₂` with
the extra marks forgotten, it is an isomorphism `ι` of the domains of the two limits
(`MarkedPreTrajectory.domainIsoOfReindexIso`). Let `z` be a point of the punctured domain of the
first limit that is not the image of a node of `C` or of `x⁻`, `x⁺`. It is the image of a point
`ζ` of `C`, and points of the domains of the `ys ν` tend to `ζ`; along them `w` of the `ys ν`
tends both to `w` of the first limit at `z` and to `w` of the second at `ι z`, which are therefore
equal, `M` being Hausdorff. The remaining points are finitely many, and the glued curve of a tree
is a perfect space, in which cofinite sets are dense, so by continuity (`Continuous.ext_on`) `ι`
is an isomorphism of pre-trajectories (`MarkedPreTrajectory.nonempty_hom_toPreTrajectory`), and of
trajectories when the limits are trajectories (`MarkedTrajectory.nonempty_hom_toTrajectory`).
Since `g` commutes with the two contractions, `ι` carries an extra mark `inr j₁` of the first
limit to the extra mark `inr j₂` of the second whenever `e j₁ = e' j₂`
(`MarkedPreTrajectory.exists_hom_toPreTrajectory_apply_marking_point_inr`): both are images of the
mark `inr (e j₁)` of `C` (`StableCurve.TreeCurve.contraction_mk_marking_point`).

## Main results

* `SymplecticGeometry.Floer.markedModuli.exists_strictMono_restrictMarks_eq_and_eq`: two
  sequences of classes of marked trajectories with the same trajectories merge, along a
  subsequence, into one sequence of classes with a fixed pattern of kept marks.
* `SymplecticGeometry.Floer.markedModuli.forget_eq_markedDomain`,
  `SymplecticGeometry.Floer.markedModuli.toModuli_forget_eq_markedDomain`,
  `SymplecticGeometry.Floer.markedModuli.nonempty_iso_forget_markedDomain`: a limit of the marked
  domains, with the marks outside the range of `markLabelEmbedding e` forgotten, is the marked
  domain of the limit of the classes with only the marks along `e` kept.
* `SymplecticGeometry.Floer.markedModuli.exists_strictMono_tendsto_markedDomain`: the common limit
  curve of two marked limits, along a subsequence.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.tendsto_map_of_tendsto_toCurve_contraction`,
  `SymplecticGeometry.Floer.MarkedPreTrajectory.mem_range_punctureLoop_of_mapClusterPt_contraction`:
  the limit rules for `w` through the contraction, off the punctures and at a puncture.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.exists_tendsto_toCurve`: points of the punctured
  domains whose images on the universal curve tend to the point of a given point of the limit
  curve that is neither a node nor `x⁻`, `x⁺`.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.isTrivialComponent_vertexEquiv_of_isContractedBy`:
  a component of the common limit curve collapsed by one contraction and kept by the other is
  sent to a trivial component of the second limit.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.isContractedBy_iff_isContractedBy`,
  `SymplecticGeometry.Floer.MarkedTrajectory.isContractedBy_iff_isContractedBy`: the two
  contractions of the common limit curve collapse the same components, given three special points
  on each trivial component of the limits, which stability gives for trajectories.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.exists_hom_toPreTrajectory_apply_marking_point_inr`:
  the isomorphism of the pre-trajectories of the two limits carries marks that come from one mark
  of the common limit curve to each other.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.nonempty_hom_toPreTrajectory`,
  `SymplecticGeometry.Floer.MarkedTrajectory.nonempty_hom_toTrajectory`,
  `SymplecticGeometry.Floer.MarkedTrajectory.forgetMarks_mk_eq_forgetMarks_mk`: the two limits
  have isomorphic trajectories, so the same class in `trajectoryModuli σ γx γy β`.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the
  idea of its proof of putting the added marks of two markings of one domain together, here for
  a sequence of domains, after passing to a subsequence along which the pattern is fixed; and the
  end of that proof, which compares the two limits and finds them isomorphic.
-/

public section

open CategoryTheory Filter TauCeti Topology

namespace SymplecticGeometry

open StableCurve

namespace Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

namespace markedModuli

open Groupoid.IsoClasses

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {r s : ℕ}

/-- **Two markings of one sequence of trajectories merge along a subsequence.** Let `c ν` and
`c' ν` be classes of marked trajectories with `r` and `s` extra marks and the same trajectory for
every `ν`. There are a strictly monotone `φ : ℕ → ℕ`, a number `k ≤ r + s`, embeddings
`e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover `Fin k`, and classes `d ν` with
`k` extra marks, such that keeping the marks of `d ν` along `e` gives `c (φ ν)` and keeping them
along `e'` gives `c' (φ ν)`, for every `ν`. -/
theorem exists_strictMono_restrictMarks_eq_and_eq (c : ℕ → markedModuli σ γx γy β r)
    (c' : ℕ → markedModuli σ γx γy β s) (h : ∀ ν, forgetMarks r (c ν) = forgetMarks s (c' ν)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k)
      (d : ℕ → markedModuli σ γx γy β k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
      (hd' : ∀ ν, d ν ∈ restrictMarksSet e'),
      StrictMono φ ∧ k ≤ r + s ∧ (∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t) ∧
        ∀ ν, restrictMarks ⟨d ν, hd ν⟩ = c (φ ν) ∧ restrictMarks ⟨d ν, hd' ν⟩ = c' (φ ν) := by
  -- The patterns: a number `k ≤ r + s` and two embeddings into `Fin k`.
  let T := Σ k : Fin (r + s + 1), (Fin r ↪ Fin k) × (Fin s ↪ Fin k)
  -- The pattern `t` merges `c ν` and `c' ν`.
  let P : ℕ → T → Prop := fun ν t ↦ ∃ (d : markedModuli σ γx γy β t.1)
    (hd : d ∈ restrictMarksSet t.2.1) (hd' : d ∈ restrictMarksSet t.2.2),
    restrictMarks ⟨d, hd⟩ = c ν ∧ restrictMarks ⟨d, hd'⟩ = c' ν
  have hP : ∀ ν, ∃ t : T, P ν t ∧ ∀ u, (∃ i, t.2.1 i = u) ∨ ∃ j, t.2.2 j = u := by
    intro ν
    obtain ⟨k, e, e', d, hd, hd', hdc, hdc', he⟩ := exists_restrictMarks_eq_and_eq _ _ (h ν)
    have hk : k ≤ r + s := by
      have hsurj : Function.Surjective (Sum.elim e e') := fun u ↦ by
        rcases he u with ⟨i, hi⟩ | ⟨j, hj⟩
        exacts [⟨.inl i, hi⟩, ⟨.inr j, hj⟩]
      simpa using Fintype.card_le_of_surjective _ hsurj
    exact ⟨⟨⟨k, by omega⟩, e, e'⟩, ⟨d, hd, hd', hdc, hdc'⟩, he⟩
  choose F hF hFcov using hP
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber F
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop (P := fun ν ↦ F ν = t)
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht))
  have hPt : ∀ ν, P (φ ν) t := fun ν ↦ hφt ν ▸ hF (φ ν)
  choose d hd hd' hdc hdc' using hPt
  refine ⟨φ, t.1, t.2.1, t.2.2, d, hd, hd', hφ, Nat.lt_succ_iff.1 t.1.isLt,
    hφt 0 ▸ hFcov (φ 0), fun ν ↦ ⟨hdc ν, hdc' ν⟩⟩

variable {m k : ℕ} {e : Fin m ↪ Fin k}

variable [CompactSpace M] [T2Space M]

/-- **The forgotten limit of the marked domains.** Let `d i` be classes with `k` extra marks
whose kept marks along `e` are stable, whose marked domains tend to a point `w` of the space of
stable curves, and such that keeping their marks along `e` gives classes that tend to `c` for the
Gromov topology. Then forgetting the marks of `w` outside the range of `markLabelEmbedding e`
gives the point of the marked domain of `c`. -/
theorem forget_eq_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedModuli σ γx γy β k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {w : Moduli (Fin 2 ⊕ Fin k)} (hdw : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 w))
    {c : markedModuli σ γx γy β m} (hc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 c)) :
    StableCurve.forget (markLabelEmbedding e) c.three_le_card w = markedDomain c := by
  refine tendsto_nhds_unique ?_ ((continuous_markedDomain.tendsto c).comp hc)
  refine (((continuous_forget _ c.three_le_card).tendsto _).comp hdw).congr fun i ↦ ?_
  exact (markedDomain_restrictMarks ⟨d i, hd i⟩).symm

/-- **The forgotten limit of the marked domains, for a tree.** Under the hypotheses of
`forget_eq_markedDomain`, with the limit `w` the point of a stable tree `C`: the tree `C`, with
the marks outside the range of `markLabelEmbedding e` forgotten and the unstable components
contracted, has the point of the marked domain of `c`. -/
theorem toModuli_forget_eq_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedModuli σ γx γy β k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} (hC : C.IsStable)
    (hdC : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 (C.toModuli hC)))
    {c : markedModuli σ γx γy β m} (hc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 c)) :
    (C.forget (markLabelEmbedding e)).toModuli (C.isStable_forget _ c.three_le_card) =
      markedDomain c := by
  rw [← C.toModuli_forget _ hC c.three_le_card, forget_eq_markedDomain hd hdC hc]

/-- **The forgotten limit is isomorphic to the marked domain of the limit.** Under the
hypotheses of `toModuli_forget_eq_markedDomain`, for the class `mk x` of a marked trajectory `x`,
the tree `C` with the marks outside the range of `markLabelEmbedding e` forgotten is isomorphic to
the marked domain of `x`. Composed with the contraction `C.contraction (markLabelEmbedding e)`,
such an isomorphism maps the glued curve of `C` onto that of the marked domain of `x`. -/
theorem nonempty_iso_forget_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedModuli σ γx γy β k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} (hC : C.IsStable)
    (hdC : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 (C.toModuli hC)))
    {x : MarkedTrajectory σ γx γy β m}
    (hc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 (mk x))) :
    Nonempty ((C.forget (markLabelEmbedding e)).Iso x.markedDomain) := by
  rw [TreeCurve.nonempty_iso_iff_toModuli_eq (C.isStable_forget _ x.three_le_card)
    x.isStable_markedDomain,
    toModuli_forget_eq_markedDomain hd hC hdC hc, markedDomain_mk]

/-- **The common limit curve of two marked limits.** Let `d ν` be classes with `k` extra marks
whose kept marks along `e : Fin r ↪ Fin k` and along `e' : Fin s ↪ Fin k` are stable, such that
keeping their marks along `e` gives classes that tend to `c₁` and keeping them along `e'` gives
classes that tend to `c₂`. Then along a strictly monotone `ψ` the marked domains of the
`d (ψ ν)` tend to the point of a stable tree `C`, and `C` with the marks outside the range of
`markLabelEmbedding e` (resp. `markLabelEmbedding e'`) forgotten has the point of the marked
domain of `c₁` (resp. `c₂`). -/
theorem exists_strictMono_tendsto_markedDomain {e : Fin r ↪ Fin k} {e' : Fin s ↪ Fin k}
    (d : ℕ → markedModuli σ γx γy β k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
    (hd' : ∀ ν, d ν ∈ restrictMarksSet e') {c₁ : markedModuli σ γx γy β r}
    {c₂ : markedModuli σ γx γy β s} (h₁ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd ν⟩) atTop (𝓝 c₁))
    (h₂ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd' ν⟩) atTop (𝓝 c₂)) :
    ∃ (ψ : ℕ → ℕ) (C : TreeCurve (Fin 2 ⊕ Fin k)) (hC : C.IsStable), StrictMono ψ ∧
      Tendsto (fun ν ↦ markedDomain (d (ψ ν))) atTop (𝓝 (C.toModuli hC)) ∧
      (C.forget (markLabelEmbedding e)).toModuli (C.isStable_forget _ c₁.three_le_card) =
        markedDomain c₁ ∧
      (C.forget (markLabelEmbedding e')).toModuli (C.isStable_forget _ c₂.three_le_card) =
        markedDomain c₂ := by
  -- The space of stable curves is compact and metrizable, so the marked domains have a
  -- convergent subsequence, and its limit is the point of a stable tree.
  obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq fun ν ↦ markedDomain (d ν)
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  exact ⟨ψ, C, hC, hψ, hw,
    toModuli_forget_eq_markedDomain (fun ν ↦ hd (ψ ν)) hC hw (h₁.comp hψ.tendsto_atTop),
    toModuli_forget_eq_markedDomain (fun ν ↦ hd' (ψ ν)) hC hw (h₂.comp hψ.tendsto_atTop)⟩

end markedModuli

namespace MarkedPreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {m k : ℕ} {e : Fin m ↪ Fin k}
  {ι : Type*} {l : Filter ι} {ys : ι → MarkedPreTrajectory σ γx γy β k}
  (hys : ∀ i, ((ys i).markedDomain.reindex (markLabelEmbedding e)).IsStable)
  {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable} {x : MarkedPreTrajectory σ γx γy β m}
  (f : (C.forget (markLabelEmbedding e)).Iso x.markedDomain) {z : NodalGluing.GluedCurve C.data}

/-- **Points of the domains that tend to a given point of the limit curve.** Let the marked
domains of a sequence of marked pre-trajectories `ys ν` tend to the point of a stable tree `C`,
and let `z` be a point of the glued curve of `C` that is neither a node nor one of the marks `x⁻`,
`x⁺`. Then there are points `zs ν` of the punctured domains of the `ys ν` whose images on the
universal curve tend to the point of `z` in the fibre over `C`. -/
theorem exists_tendsto_toCurve {ys : ℕ → MarkedPreTrajectory σ γx γy β k}
    (hd : Tendsto (fun ν ↦ (ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain) atTop
      (𝓝 (C.toModuli hC)))
    (hz : z ∉ NodalGluing.nodeSet C.data)
    (hzm : ∀ j : Fin 2, z ≠ Quotient.mk _ (C.marking.point (.inl j))) :
    ∃ zs : ∀ ν, (ys ν).domain.punctured,
      Tendsto (fun ν ↦ (ys ν).toCurve (zs ν)) atTop (𝓝 (TreeCurve.fiberHomeomorph hC z)) := by
  -- The closed set of the nodes and of the marks `x⁻` and `x⁺` in all fibres.
  set B : Set (Moduli (Option (Fin 2 ⊕ Fin k))) :=
    nodeLocus _ ∪ ⋃ j : Fin 2, Set.range (markSection (.inl j))
  have hBc : IsClosed B := isClosed_nodeLocus.union (isClosed_iUnion_of_finite fun _ ↦
    (isCompact_range (continuous_markSection _)).isClosed)
  have hwn : (TreeCurve.fiberHomeomorph hC z : Moduli (Option (Fin 2 ⊕ Fin k))) ∉
      nodeLocus _ := by
    rwa [TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff]
  have hwB : (TreeCurve.fiberHomeomorph hC z : Moduli (Option (Fin 2 ⊕ Fin k))) ∉ B := by
    rintro (h | h)
    · exact hwn h
    · obtain ⟨j, w', hw'⟩ := Set.mem_iUnion.1 h
      obtain rfl : w' = C.toModuli hC := by
        rw [← proj_markSection (C.three_le_card_of_isStable hC) (.inl j) w', hw',
          TreeCurve.proj_fiberHomeomorph]
      exact hzm j ((TreeCurve.coe_fiberHomeomorph_eq_markSection_iff hC z _).1 hw'.symm)
  -- The points of the fibre over the marked domain of `ys ν` off `B` come from its punctured
  -- domain.
  have hS : ∀ ν, proj (ys ν).three_le_card ⁻¹'
      {(ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain} \ B ⊆
        Set.range fun y : (ys ν).domain.punctured ↦ (ys ν).toCurve y := fun ν u ⟨hu, huB⟩ ↦
    (ys ν).exists_toCurve_eq_of_notMem_nodeLocus hu (fun h ↦ huB (.inl h))
      fun j h ↦ huB (.inr (Set.mem_iUnion.2 ⟨j, h ▸ Set.mem_range_self _⟩))
  -- Every neighbourhood of the point of `z` eventually meets these images.
  have hev : ∀ U ∈ 𝓝 (TreeCurve.fiberHomeomorph hC z : Moduli (Option (Fin 2 ⊕ Fin k))),
      ∀ᶠ ν in atTop,
        ((Set.range fun y : (ys ν).domain.punctured ↦ (ys ν).toCurve y) ∩ U).Nonempty := by
    intro U hU
    have h := image_proj_mem_nhds (C.three_le_card_of_isStable hC) hwn
      (inter_mem hU (hBc.isOpen_compl.mem_nhds hwB))
    rw [TreeCurve.proj_fiberHomeomorph] at h
    filter_upwards [hd h] with ν ⟨u, ⟨huU, huB⟩, hu⟩
    exact ⟨u, hS ν ⟨hu, huB⟩, huU⟩
  obtain ⟨u, hu, hut⟩ := exists_seq_of_mem_innerLimit
    (A := fun ν ↦ Set.range fun y : (ys ν).domain.punctured ↦ (ys ν).toCurve y)
    (fun ν ↦ ⟨_, (ys ν).markPoint ⟨0, (ys ν).one_le⟩, rfl⟩) (mem_innerLimit_iff.2 hev)
  choose zs hzs using hu
  exact ⟨zs, (tendsto_congr hzs).2 hut⟩


variable [CompactSpace M] [T2Space M]

/-- **The limit rule off the punctures, through the contraction.** Let `ys i` be marked
pre-trajectories with `k` extra marks whose kept marks along `e` are stable, and such that the
graphs of the marked pre-trajectories with only these marks kept tend to the graph of `x`. Let `f`
be an isomorphism from a stable tree `C`, with the marks outside the range of
`markLabelEmbedding e` forgotten, to the marked domain of `x`, and let the points `zs i` of the
punctured domains of `ys i` have images on the universal curve that tend to the point of `z` in
the fibre over `C`. If `C.contraction (markLabelEmbedding e)` followed by `f` sends `z` to a
point `z'` of the punctured domain of `x`, then `w` of `ys i` at `zs i` tends to `w` of `x` at
`z'`. -/
theorem tendsto_map_of_tendsto_toCurve_contraction
    (hx : Tendsto (fun i ↦ ((ys i).restrictMarks e (hys i)).graph) l (𝓝 x.graph))
    {zs : ∀ i, (ys i).domain.punctured}
    (hz : Tendsto (fun i ↦ (ys i).toCurve (zs i)) l (𝓝 (TreeCurve.fiberHomeomorph hC z)))
    {z' : x.domain.punctured}
    (hz' : (z' : NodalGluing.GluedCurve x.domain.data) =
      f.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e) z)) :
    Tendsto (fun i ↦ (ys i).map (zs i)) l (𝓝 (x.map z')) :=
  tendsto_map_of_tendsto_toCurve hx
    (.of_forall fun i ↦ (ys i).mk_toCurve_map_mem_graph_restrictMarks (hys i) (zs i))
    (hz' ▸ tendsto_toCurve_restrictMarks hys f hz)

/-- **The limit rule at a puncture, through the contraction.** Under the hypotheses of
`tendsto_map_of_tendsto_toCurve_contraction`, if `C.contraction (markLabelEmbedding e)` followed
by `f` sends `z` to the puncture `j` of `x`, then every cluster point of `w` of `ys i` at `zs i`
lies on the loop `PreTrajectory.punctureLoop j` of `x`. -/
theorem mem_range_punctureLoop_of_mapClusterPt_contraction
    (hx : Tendsto (fun i ↦ ((ys i).restrictMarks e (hys i)).graph) l (𝓝 x.graph))
    {zs : ∀ i, (ys i).domain.punctured}
    (hz : Tendsto (fun i ↦ (ys i).toCurve (zs i)) l (𝓝 (TreeCurve.fiberHomeomorph hC z)))
    {j : Fin (x.domain.length + 2)}
    (hj : x.domain.puncture j =
      f.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e) z))
    {y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)}
    (hy : MapClusterPt y₀ l fun i ↦ (ys i).map (zs i)) :
    y₀ ∈ Set.range (x.punctureLoop j) :=
  mem_range_punctureLoop_of_mapClusterPt hx
    (.of_forall fun i ↦ (ys i).mk_toCurve_map_mem_graph_restrictMarks (hys i) (zs i))
    (hj ▸ tendsto_toCurve_restrictMarks hys f hz) hy

include f in
/-- **The limits of `w` at the points collapsed to one point lie in a set determined by `t`.**
Under the hypotheses of `tendsto_map_of_tendsto_toCurve_contraction`, let `P` be a point of the
glued curve of `C` with the marks outside the range of `markLabelEmbedding e` forgotten. There is
a closed set `K`, on which the coordinate `t` of the circle is injective, that contains every limit
of `w` of `ys i` at points `zs i` whose images on the universal curve tend to the point of a `z'`
that `C.contraction (markLabelEmbedding e)` sends to `P`. It is the value of `w` of `x` at the
image of `P` if that is no puncture, and the loop over the puncture otherwise. -/
theorem exists_isClosed_injOn_of_contraction_eq [l.NeBot]
    (hx : Tendsto (fun i ↦ ((ys i).restrictMarks e (hys i)).graph) l (𝓝 x.graph))
    (P : NodalGluing.GluedCurve (C.forget (markLabelEmbedding e)).data) :
    ∃ K : Set (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)),
      IsClosed K ∧ K.InjOn (fun a ↦ a.2.1) ∧
      ∀ z', C.contraction (markLabelEmbedding e) z' = P →
        ∀ {zs : ∀ i, (ys i).domain.punctured},
          Tendsto (fun i ↦ (ys i).toCurve (zs i)) l (𝓝 (TreeCurve.fiberHomeomorph hC z')) →
          ∀ y₀, Tendsto (fun i ↦ (ys i).map (zs i)) l (𝓝 y₀) → y₀ ∈ K := by
  by_cases hP : f.toIso.gluedCurveHomeomorph P ∈ x.domain.punctured
  · refine ⟨{x.map ⟨_, hP⟩}, isClosed_singleton, Set.injOn_singleton _ _, ?_⟩
    intro z' hzP zs hzs y₀ hy
    exact tendsto_nhds_unique hy
      (tendsto_map_of_tendsto_toCurve_contraction hys f hx hzs (by rw [hzP]))
  · obtain ⟨j, hj⟩ : f.toIso.gluedCurveHomeomorph P ∈ Set.range x.domain.puncture := by
      rw [← TrajectoryDomain.compl_coe_punctured]
      exact hP
    refine ⟨Set.range (x.punctureLoop j),
      (isCompact_range (x.punctureLoop j).continuous).isClosed, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      exact x.punctureLoop_eq_of_fst_snd_eq j hab
    · intro z' hzP zs hzs y₀ hy
      exact mem_range_punctureLoop_of_mapClusterPt_contraction hys f hx hzs
        (by rw [hzP, hj]) hy.mapClusterPt


end MarkedPreTrajectory

namespace MarkedPreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {k r s : ℕ} {e : Fin r ↪ Fin k}
  {e' : Fin s ↪ Fin k} [CompactSpace M] [T2Space M]

/-- **A component collapsed by one contraction and kept by the other is trivial.** Let the marked
domains of marked pre-trajectories `ys ν` with `k` extra marks tend to the point of a stable tree
`C`, and let the graphs of the `ys ν` with only the marks along `e` (resp. `e'`) kept tend to the
graph of `x₁` (resp. `x₂`), with isomorphisms `f₁`, `f₂` from `C` with the other marks forgotten
to the marked domains of `x₁` and `x₂`. If the contraction along `e` sends the whole sphere of a
component `v` of `C` to one point, and the contraction along `e'` keeps `v` in coordinates as the
component `w`, then the component of the domain of `x₂` that `f₂` sends `w` to is trivial. -/
theorem isTrivialComponent_vertexEquiv_of_isContractedBy
    {ys : ℕ → MarkedPreTrajectory σ γx γy β k}
    (hys : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hys' : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e')).IsStable)
    {x₁ : MarkedPreTrajectory σ γx γy β r} {x₂ : MarkedPreTrajectory σ γx γy β s}
    (hx₁ : Tendsto (fun ν ↦ ((ys ν).restrictMarks e (hys ν)).graph) atTop (𝓝 x₁.graph))
    (hx₂ : Tendsto (fun ν ↦ ((ys ν).restrictMarks e' (hys' ν)).graph) atTop (𝓝 x₂.graph))
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable}
    (hd : Tendsto (fun ν ↦ (ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain) atTop
      (𝓝 (C.toModuli hC)))
    (f₁ : (C.forget (markLabelEmbedding e)).Iso x₁.markedDomain)
    (f₂ : (C.forget (markLabelEmbedding e')).Iso x₂.markedDomain)
    {v : C.V} (hv : C.IsContractedBy (markLabelEmbedding e) v)
    {w : (C.forget (markLabelEmbedding e')).V}
    (hw : ∀ z : OnePoint ℂ,
      C.contraction (markLabelEmbedding e') (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩) :
    x₂.IsTrivialComponent (f₂.toIso.vertexEquiv w) := by
  obtain ⟨P, hP⟩ := (TreeCurve.isContractedBy_iff _).1 hv
  obtain ⟨K, hKc, hKt, hK⟩ := exists_isClosed_injOn_of_contraction_eq hys f₁ hx₁ P
  -- The point `z` of the sphere of `w`, carried to the domain of `x₂`.
  set Φ : OnePoint ℂ → NodalGluing.GluedCurve x₂.domain.data :=
    fun z ↦ f₂.toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨w, z⟩)
  have hΦc : Continuous Φ :=
    f₂.toIso.gluedCurveHomeomorph.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)
  -- At the points `z` of `v` that are neither nodes nor `x⁻`, `x⁺`, the value of `w` of `x₂`
  -- lies in `K`, by the two limit rules along points of the domains of the `ys ν` that tend to
  -- the point `z`.
  set B : Set (OnePoint ℂ) := (fun z ↦ (Quotient.mk _ ⟨v, z⟩ : NodalGluing.GluedCurve C.data)) ⁻¹'
    (NodalGluing.nodeSet C.data ∪
      Set.range fun j : Fin 2 ↦ Quotient.mk _ (C.marking.point (.inl j)))
  have hgood (z : OnePoint ℂ) (hzB : z ∉ B) (hz : Φ z ∈ x₂.domain.punctured) :
      x₂.map ⟨Φ z, hz⟩ ∈ K := by
    simp only [B, Set.mem_preimage, Set.mem_union, Set.mem_range, not_or, not_exists] at hzB
    obtain ⟨zs, hzs⟩ := exists_tendsto_toCurve (ys := ys) hd hzB.1 fun j h ↦ hzB.2 j h.symm
    exact hK _ (hP z) hzs _
      (tendsto_map_of_tendsto_toCurve_contraction hys' f₂ hx₂ hzs (by rw [hw]))
  -- `B` is finite, so its complement is dense, and the points where the value of `w` of `x₂` lies
  -- in `K` form a closed set: this holds at every point of the sphere of `w` that is no puncture.
  have hB : B.Finite :=
    ((NodalGluing.nodeSet_finite (d := C.data)).union (Set.finite_range _)).preimage
      (C.isClosedEmbedding_mk_sigmaMk v).injective.injOn
  have hall (z : OnePoint ℂ) (hz : Φ z ∈ x₂.domain.punctured) : x₂.map ⟨Φ z, hz⟩ ∈ K := by
    let γ : Φ ⁻¹' x₂.domain.punctured → x₂.domain.punctured := fun z ↦ ⟨Φ z, z.property⟩
    have hγ : Continuous γ := (hΦc.comp continuous_subtypeVal).subtype_mk _
    have hcl : IsClosed (γ ⁻¹' (x₂.map ⁻¹' K)) := (hKc.preimage x₂.continuous_map).preimage hγ
    have hden : Dense (Subtype.val ⁻¹' Bᶜ : Set (Φ ⁻¹' x₂.domain.punctured)) :=
      hB.dense_compl.preimage (x₂.domain.punctured.isOpen.preimage hΦc).isOpenMap_subtypeVal
    have hsub : (Subtype.val ⁻¹' Bᶜ : Set (Φ ⁻¹' x₂.domain.punctured)) ⊆ γ ⁻¹' (x₂.map ⁻¹' K) :=
      fun z hzB ↦ hgood z.val hzB z.property
    exact closure_minimal hsub hcl
      (hden.closure_eq ▸ Set.mem_univ (⟨z, hz⟩ : Φ ⁻¹' x₂.domain.punctured))
  -- Every point of the sphere of the image of `w` is some `Φ z`.
  refine x₂.isTrivialComponent_of_injOn hKt ?_
  rintro ⟨y, hy⟩ ⟨ζ, rfl⟩
  have hz : Φ ((f₂.toIso.componentDiffeomorph w).symm ζ) =
      Quotient.mk _ ⟨f₂.toIso.vertexEquiv w, ζ⟩ := by
    simp only [Φ]
    rw [NodalGluing.Iso.gluedCurveHomeomorph_mk,
      ← NodalGluing.Iso.mk_componentDiffeomorph_apply, Diffeomorph.apply_symm_apply]
  convert hall _ (hz ▸ hy) using 2
  exact Subtype.ext hz.symm


omit [CompactSpace M] [T2Space M] in
/-- **Three special points of a component whose image carries three.** Let `f₂` be an isomorphism
from a tree curve `D` to the marked domain of `x₂`. If `f₂` sends a component `w` of `D` to a
component that carries more than two special points of the domain of `x₂` (nodes and the marks
`x⁻`, `x⁺`), then `w` has three pairwise distinct points, each a flag point of `w` toward another
component of `D`, or the projection onto `w` of the mark of a label `inl j`. -/
theorem exists_three_special_of_two_lt_encard {x₂ : MarkedPreTrajectory σ γx γy β s}
    {D : TreeCurve (Fin 2 ⊕ Fin s)} (f₂ : D.Iso x₂.markedDomain) {w : D.V}
    (h3 : 2 < (x₂.domain.toTreeCurve.markingSumEmpty.specialPoints
      (f₂.toIso.vertexEquiv w)).encard) :
    ∃ P : Fin 3 ↪ OnePoint ℂ, ∀ i,
      (∃ x, x ≠ w ∧ D.flagPointToward w x = P i) ∨ ∃ j, D.pointToward w (.inl j) = P i := by
  set φ := f₂.toIso.componentDiffeomorph w
  -- Each special point of the image of `w` is the image under `φ` of such a point of `w`.
  have key (z : OnePoint ℂ)
      (hz : z ∈ x₂.domain.toTreeCurve.marking.specialPoints (f₂.toIso.vertexEquiv w)) :
      (∃ x, x ≠ w ∧ D.flagPointToward w x = φ.symm z) ∨
        ∃ j, D.pointToward w (.inl j) = φ.symm z := by
    rcases TreeCurve.exists_flagPointToward_eq_or_exists_pointToward_eq hz with
      ⟨x, hx, hxz⟩ | ⟨j, hj⟩
    · obtain ⟨x, rfl⟩ := f₂.toIso.vertexEquiv.surjective x
      have hxw : x ≠ w := fun h ↦ hx (congrArg _ h)
      refine .inl ⟨x, hxw, ?_⟩
      rw [← hxz, ← TreeCurve.flagPointToward_withMarking _ x₂.marking,
        f₂.flagPointToward_vertexEquiv hxw.symm, Diffeomorph.symm_apply_apply]
    · refine .inr ⟨j, ?_⟩
      rw [← hj, ← TreeCurve.pointToward_withMarking_of_point_eq _ (x₂.marking_point_inl j),
        f₂.pointToward_vertexEquiv, Diffeomorph.symm_apply_apply]
  rw [TreeCurve.specialPoints_markingSumEmpty] at h3
  obtain ⟨P, hP, hPinj⟩ :=
    (Set.le_encard_iff_exists_fin_injective _ 3).1 (Order.add_one_le_of_lt h3)
  exact ⟨⟨φ.symm ∘ P, φ.symm.injective.comp hPinj⟩, fun i ↦ key _ (hP i)⟩

/-- **The two contractions of the common limit curve collapse the same components.** Let the
marked domains of marked pre-trajectories `ys ν` with `k` extra marks tend to the point of a stable
tree `C`, and let the graphs of the `ys ν` with only the marks along `e` (resp. `e'`) kept tend to
the graph of `x₁` (resp. `x₂`), with isomorphisms `f₁`, `f₂` from `C` with the other marks
forgotten to the marked domains of `x₁` and `x₂`. If every trivial component of the domains of
`x₁` and `x₂` carries more than two special points, then a component of `C` is collapsed by
forgetting the marks outside the range of `markLabelEmbedding e` exactly when it is collapsed by
forgetting those outside the range of `markLabelEmbedding e'`. -/
theorem isContractedBy_iff_isContractedBy {ys : ℕ → MarkedPreTrajectory σ γx γy β k}
    (hys : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hys' : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e')).IsStable)
    {x₁ : MarkedPreTrajectory σ γx γy β r} {x₂ : MarkedPreTrajectory σ γx γy β s}
    (hx₁ : Tendsto (fun ν ↦ ((ys ν).restrictMarks e (hys ν)).graph) atTop (𝓝 x₁.graph))
    (hx₂ : Tendsto (fun ν ↦ ((ys ν).restrictMarks e' (hys' ν)).graph) atTop (𝓝 x₂.graph))
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable}
    (hd : Tendsto (fun ν ↦ (ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain) atTop
      (𝓝 (C.toModuli hC)))
    (f₁ : (C.forget (markLabelEmbedding e)).Iso x₁.markedDomain)
    (f₂ : (C.forget (markLabelEmbedding e')).Iso x₂.markedDomain)
    (h₁ : ∀ v, x₁.IsTrivialComponent v →
      2 < (x₁.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard)
    (h₂ : ∀ v, x₂.IsTrivialComponent v →
      2 < (x₂.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard) (v : C.V) :
    C.IsContractedBy (markLabelEmbedding e) v ↔ C.IsContractedBy (markLabelEmbedding e') v :=
  ⟨TreeCurve.isContractedBy_of_isContractedBy_of_three_special x₁.three_le_card
      (fun _ _ hu huw ↦ (exists_three_special_of_two_lt_encard f₂ (h₂ _
        (isTrivialComponent_vertexEquiv_of_isContractedBy hys hys' hx₁ hx₂ hd f₁ f₂ hu huw))).imp
          fun _ h i ↦ (h i).imp_right fun ⟨j, hj⟩ ↦ ⟨.inl j, ⟨.inl j, rfl⟩, hj⟩),
    TreeCurve.isContractedBy_of_isContractedBy_of_three_special x₂.three_le_card
      (fun _ _ hu huw ↦ (exists_three_special_of_two_lt_encard f₁ (h₁ _
        (isTrivialComponent_vertexEquiv_of_isContractedBy hys' hys hx₂ hx₁ hd f₂ f₁ hu huw))).imp
          fun _ h i ↦ (h i).imp_right fun ⟨j, hj⟩ ↦ ⟨.inl j, ⟨.inl j, rfl⟩, hj⟩)⟩

/-- **The two marked limits have isomorphic pre-trajectories, by an isomorphism that keeps the
common marks.** Under the hypotheses of `isContractedBy_iff_isContractedBy`, including that every
trivial component of the domains of `x₁` and `x₂` carries more than two special points, there is
an arrow from the pre-trajectory underlying `x₁` to the one underlying `x₂` whose isomorphism of
domains carries the extra mark `inr j₁` of `x₁` to the extra mark `inr j₂` of `x₂` whenever
`e j₁ = e' j₂`, that is, whenever both marks come from the same mark of `C`. -/
theorem exists_hom_toPreTrajectory_apply_marking_point_inr
    {ys : ℕ → MarkedPreTrajectory σ γx γy β k}
    (hys : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hys' : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e')).IsStable)
    {x₁ : MarkedPreTrajectory σ γx γy β r} {x₂ : MarkedPreTrajectory σ γx γy β s}
    (hx₁ : Tendsto (fun ν ↦ ((ys ν).restrictMarks e (hys ν)).graph) atTop (𝓝 x₁.graph))
    (hx₂ : Tendsto (fun ν ↦ ((ys ν).restrictMarks e' (hys' ν)).graph) atTop (𝓝 x₂.graph))
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable}
    (hd : Tendsto (fun ν ↦ (ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain) atTop
      (𝓝 (C.toModuli hC)))
    (f₁ : (C.forget (markLabelEmbedding e)).Iso x₁.markedDomain)
    (f₂ : (C.forget (markLabelEmbedding e')).Iso x₂.markedDomain)
    (h₁ : ∀ v, x₁.IsTrivialComponent v →
      2 < (x₁.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard)
    (h₂ : ∀ v, x₂.IsTrivialComponent v →
      2 < (x₂.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard) :
    ∃ F : x₁.toPreTrajectory ⟶ x₂.toPreTrajectory, ∀ j₁ j₂, e j₁ = e' j₂ →
      PreTrajectory.Iso.domainIso F (x₁.marking.point (.inr j₁)) = x₂.marking.point (.inr j₂) := by
  -- The isomorphism of the two forgotten curves with only `x⁻` and `x⁺` kept, which commutes with
  -- the two contractions.
  obtain ⟨g, hg⟩ := TreeCurve.exists_iso_reindex_forget_of_isContractedBy_iff
    (isContractedBy_iff_isContractedBy hys hys' hx₁ hx₂ hd f₁ f₂ h₁ h₂) .inl .inl
    (Function.Embedding.ext fun _ ↦ rfl)
  -- Read through `f₁` and `f₂`, it is an isomorphism `ι` of the domains of `x₁` and `x₂`.
  set ι := x₁.domainIsoOfReindexIso (((f₁.reindex .inl).symm.trans g).trans (f₂.reindex .inl))
  refine ⟨⟨ι, fun z ↦ ?_⟩, fun j₁ j₂ hj ↦ ?_⟩
  swap
  -- The marks `inr j₁` of `x₁` and `inr j₂` of `x₂` are the images under `f₁` and `f₂` of the two
  -- contractions of the mark `inr (e j₁)` of `C`, and marks are not flag points.
  · have hmark {m : ℕ} {e₀ : Fin m ↪ Fin k} {x : MarkedPreTrajectory σ γx γy β m}
        (f : (C.forget (markLabelEmbedding e₀)).Iso x.markedDomain) (j : Fin m) :
        f.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e₀)
          (Quotient.mk _ (C.marking.point (.inr (e₀ j))))) =
          Quotient.mk _ (x.marking.point (.inr j)) := by
      have hl : markLabelEmbedding e₀ (.inr j) = .inr (e₀ j) := by
        rw [Function.Embedding.coe_sumMap, Sum.map_inr]
      rw [← hl, TreeCurve.contraction_mk_marking_point,
        TreeCurve.Iso.gluedCurveHomeomorph_mk_marking_point, marking_markedDomain]
    rw [← NodalGluing.Marking.mk_eq_mk_point_iff, ← hmark f₂, ← hj, ← hg,
      ← NodalGluing.AuxiliaryIso.coe_toIso,
      ← NodalGluing.Iso.gluedCurveHomeomorph_mk, ← hmark f₁,
      MarkedPreTrajectory.gluedCurveHomeomorph_domainIsoOfReindexIso_trans]
  -- The points of the punctured domain of `x₁` that are images of points of `C` neither nodes
  -- nor `x⁻`, `x⁺`: there `w` of `x₁` and `w` of `x₂` through `ι` are limits of `w` of the `ys ν`
  -- at the same points.
  set B : Set (NodalGluing.GluedCurve x₁.domain.data) :=
    (fun ζ ↦ f₁.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e) ζ)) ''
      (NodalGluing.nodeSet C.data ∪
        Set.range fun j : Fin 2 ↦ Quotient.mk _ (C.marking.point (.inl j)))
  have hgood (y : x₁.domain.punctured) (hyB : (y : NodalGluing.GluedCurve x₁.domain.data) ∉ B) :
      x₂.map (TrajectoryDomain.puncturedHomeomorph ι y) = x₁.map y := by
    obtain ⟨ζ, hζ⟩ := ((f₁.toIso.gluedCurveHomeomorph.surjective.comp
      (C.contraction_surjective _)) (y : NodalGluing.GluedCurve x₁.domain.data))
    have hζB : ζ ∉ NodalGluing.nodeSet C.data ∪
        Set.range fun j : Fin 2 ↦ Quotient.mk _ (C.marking.point (.inl j)) :=
      fun h ↦ hyB ⟨ζ, h, hζ⟩
    simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at hζB
    obtain ⟨zs, hzs⟩ := exists_tendsto_toCurve (ys := ys) hd hζB.1 fun j h ↦ hζB.2 j h.symm
    refine tendsto_nhds_unique
      (tendsto_map_of_tendsto_toCurve_contraction hys' f₂ hx₂ hzs ?_)
      (tendsto_map_of_tendsto_toCurve_contraction hys f₁ hx₁ hzs hζ.symm)
    rw [TrajectoryDomain.coe_puncturedHomeomorph_apply, ← hζ, Function.comp_apply,
      MarkedPreTrajectory.gluedCurveHomeomorph_domainIsoOfReindexIso_trans, hg]
  -- `B` is finite, so the points off `B` are dense in the punctured domain, and both sides are
  -- continuous.
  have hB : B.Finite :=
    ((NodalGluing.nodeSet_finite (d := C.data)).union (Set.finite_range _)).image _
  have hden : Dense (Subtype.val ⁻¹' Bᶜ : Set x₁.domain.punctured) :=
    hB.dense_compl.preimage x₁.domain.punctured.isOpen.isOpenMap_subtypeVal
  exact congrFun (Continuous.ext_on hden
    (x₂.continuous_map.comp (TrajectoryDomain.puncturedHomeomorph ι).continuous)
    x₁.continuous_map hgood) z

/-- **The two marked limits have isomorphic pre-trajectories.** Under the hypotheses of
`isContractedBy_iff_isContractedBy`, including that every trivial component of the domains of
`x₁` and `x₂` carries more than two special points, the pre-trajectories underlying `x₁` and `x₂`
are isomorphic (`exists_hom_toPreTrajectory_apply_marking_point_inr`). -/
theorem nonempty_hom_toPreTrajectory {ys : ℕ → MarkedPreTrajectory σ γx γy β k}
    (hys : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hys' : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e')).IsStable)
    {x₁ : MarkedPreTrajectory σ γx γy β r} {x₂ : MarkedPreTrajectory σ γx γy β s}
    (hx₁ : Tendsto (fun ν ↦ ((ys ν).restrictMarks e (hys ν)).graph) atTop (𝓝 x₁.graph))
    (hx₂ : Tendsto (fun ν ↦ ((ys ν).restrictMarks e' (hys' ν)).graph) atTop (𝓝 x₂.graph))
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable}
    (hd : Tendsto (fun ν ↦ (ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain) atTop
      (𝓝 (C.toModuli hC)))
    (f₁ : (C.forget (markLabelEmbedding e)).Iso x₁.markedDomain)
    (f₂ : (C.forget (markLabelEmbedding e')).Iso x₂.markedDomain)
    (h₁ : ∀ v, x₁.IsTrivialComponent v →
      2 < (x₁.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard)
    (h₂ : ∀ v, x₂.IsTrivialComponent v →
      2 < (x₂.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard) :
    Nonempty (x₁.toPreTrajectory ⟶ x₂.toPreTrajectory) :=
  let ⟨F, _⟩ := exists_hom_toPreTrajectory_apply_marking_point_inr hys hys' hx₁ hx₂ hd f₁ f₂ h₁ h₂
  ⟨F⟩

end MarkedPreTrajectory

namespace MarkedTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {k r s : ℕ} {e : Fin r ↪ Fin k}
  {e' : Fin s ↪ Fin k} [CompactSpace M]

/-- **Converging classes with fewer marks have converging graphs.** If the classes of the marked
trajectories `ys i` with only the marks along `e` kept tend to the class of `x` in
`markedModuli`, for compact `M`, then the graphs of the marked pre-trajectories of the `ys i` with
only these marks kept tend to the graph of `x`. -/
theorem tendsto_graph_restrictMarks_of_tendsto_mk {ι : Type*} {l : Filter ι}
    {ys : ι → MarkedTrajectory σ γx γy β k}
    {hys : ∀ i, ((ys i).markedDomain.reindex (markLabelEmbedding e)).IsStable}
    {x : MarkedTrajectory σ γx γy β r}
    (hx : Tendsto (fun i ↦ Groupoid.IsoClasses.mk ((ys i).restrictMarks e (hys i))) l
      (𝓝 (Groupoid.IsoClasses.mk x))) :
    Tendsto (fun i ↦ ((ys i).toMarkedPreTrajectory.restrictMarks e (hys i)).graph) l
      (𝓝 x.graph) := by
  simpa only [toMarkedPreTrajectory_restrictMarks] using tendsto_graph_of_tendsto_mk hx

variable [T2Space M]

/-- **The two contractions of the common limit curve collapse the same components.** Let the
marked domains of marked trajectories `ys ν` with `k` extra marks tend to the point of a stable
tree `C`, and let the classes of the `ys ν` with only the marks along `e` (resp. `e'`) kept tend
to the class of `x₁` (resp. `x₂`), with isomorphisms `f₁`, `f₂` from `C` with the other marks
forgotten to the marked domains of `x₁` and `x₂`. Then a component of `C` is collapsed by
forgetting the marks outside the range of `markLabelEmbedding e` exactly when it is collapsed by
forgetting those outside the range of `markLabelEmbedding e'`. This is
`MarkedPreTrajectory.isContractedBy_iff_isContractedBy`, with the special points on the trivial
components given by the stability of `x₁` and `x₂`. -/
theorem isContractedBy_iff_isContractedBy {ys : ℕ → MarkedTrajectory σ γx γy β k}
    (hys : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hys' : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e')).IsStable)
    {x₁ : MarkedTrajectory σ γx γy β r} {x₂ : MarkedTrajectory σ γx γy β s}
    (hx₁ : Tendsto (fun ν ↦ Groupoid.IsoClasses.mk ((ys ν).restrictMarks e (hys ν))) atTop
      (𝓝 (Groupoid.IsoClasses.mk x₁)))
    (hx₂ : Tendsto (fun ν ↦ Groupoid.IsoClasses.mk ((ys ν).restrictMarks e' (hys' ν))) atTop
      (𝓝 (Groupoid.IsoClasses.mk x₂)))
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable}
    (hd : Tendsto (fun ν ↦ (ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain) atTop
      (𝓝 (C.toModuli hC)))
    (f₁ : (C.forget (markLabelEmbedding e)).Iso x₁.markedDomain)
    (f₂ : (C.forget (markLabelEmbedding e')).Iso x₂.markedDomain) (v : C.V) :
    C.IsContractedBy (markLabelEmbedding e) v ↔ C.IsContractedBy (markLabelEmbedding e') v :=
  MarkedPreTrajectory.isContractedBy_iff_isContractedBy hys hys'
    (tendsto_graph_restrictMarks_of_tendsto_mk hx₁) (tendsto_graph_restrictMarks_of_tendsto_mk hx₂)
    hd f₁ f₂ (fun _ ↦ x₁.isStable.two_lt_encard_specialPoints)
    (fun _ ↦ x₂.isStable.two_lt_encard_specialPoints) v

/-- **The two marked limits have isomorphic trajectories.** Let the marked domains of marked
trajectories `ys ν` with `k` extra marks tend to the point of a stable tree `C`, and let the
classes of the `ys ν` with only the marks along `e` (resp. `e'`) kept tend to the class of `x₁`
(resp. `x₂`), with isomorphisms `f₁`, `f₂` from `C` with the other marks forgotten to the marked
domains of `x₁` and `x₂`. Then the trajectories underlying `x₁` and `x₂` are isomorphic. -/
theorem nonempty_hom_toTrajectory {ys : ℕ → MarkedTrajectory σ γx γy β k}
    (hys : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hys' : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e')).IsStable)
    {x₁ : MarkedTrajectory σ γx γy β r} {x₂ : MarkedTrajectory σ γx γy β s}
    (hx₁ : Tendsto (fun ν ↦ Groupoid.IsoClasses.mk ((ys ν).restrictMarks e (hys ν))) atTop
      (𝓝 (Groupoid.IsoClasses.mk x₁)))
    (hx₂ : Tendsto (fun ν ↦ Groupoid.IsoClasses.mk ((ys ν).restrictMarks e' (hys' ν))) atTop
      (𝓝 (Groupoid.IsoClasses.mk x₂)))
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable}
    (hd : Tendsto (fun ν ↦ (ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain) atTop
      (𝓝 (C.toModuli hC)))
    (f₁ : (C.forget (markLabelEmbedding e)).Iso x₁.markedDomain)
    (f₂ : (C.forget (markLabelEmbedding e')).Iso x₂.markedDomain) :
    Nonempty (x₁.toTrajectory ⟶ x₂.toTrajectory) :=
  (MarkedPreTrajectory.nonempty_hom_toPreTrajectory hys hys'
    (tendsto_graph_restrictMarks_of_tendsto_mk hx₁) (tendsto_graph_restrictMarks_of_tendsto_mk hx₂)
    hd f₁ f₂ (fun _ ↦ x₁.isStable.two_lt_encard_specialPoints)
    (fun _ ↦ x₂.isStable.two_lt_encard_specialPoints)).map InducedCategory.homMk

/-- **The two marked limits have the same trajectory class.** Under the hypotheses of
`nonempty_hom_toTrajectory`, forgetting the extra marks of the classes of `x₁` and `x₂` gives the
same point of `trajectoryModuli σ γx γy β`. -/
theorem forgetMarks_mk_eq_forgetMarks_mk {ys : ℕ → MarkedTrajectory σ γx γy β k}
    (hys : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hys' : ∀ ν, ((ys ν).markedDomain.reindex (markLabelEmbedding e')).IsStable)
    {x₁ : MarkedTrajectory σ γx γy β r} {x₂ : MarkedTrajectory σ γx γy β s}
    (hx₁ : Tendsto (fun ν ↦ Groupoid.IsoClasses.mk ((ys ν).restrictMarks e (hys ν))) atTop
      (𝓝 (Groupoid.IsoClasses.mk x₁)))
    (hx₂ : Tendsto (fun ν ↦ Groupoid.IsoClasses.mk ((ys ν).restrictMarks e' (hys' ν))) atTop
      (𝓝 (Groupoid.IsoClasses.mk x₂)))
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable}
    (hd : Tendsto (fun ν ↦ (ys ν).markedDomain.toModuli (ys ν).isStable_markedDomain) atTop
      (𝓝 (C.toModuli hC)))
    (f₁ : (C.forget (markLabelEmbedding e)).Iso x₁.markedDomain)
    (f₂ : (C.forget (markLabelEmbedding e')).Iso x₂.markedDomain) :
    forgetMarks r (Groupoid.IsoClasses.mk x₁) = forgetMarks s (Groupoid.IsoClasses.mk x₂) := by
  rw [forgetMarks_mk, forgetMarks_mk]
  exact ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _
    (nonempty_hom_toTrajectory hys hys' hx₁ hx₂ hd f₁ f₂).some

end MarkedTrajectory

end Floer

end SymplecticGeometry

end
