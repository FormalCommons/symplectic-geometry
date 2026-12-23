/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Data.Fintype.Option
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.GromovTopology
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ExtraMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Open
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.InjectiveContraction
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Topology.Maps.Open

/-!
# Forgetting the extra marks of marked Floer trajectories

For an embedding `e : Fin m ↪ Fin r`, a marked trajectory with `r` extra marks can keep only the
extra marks `e i`, as long as its domain with these marks is still a stable tree of spheres:
`SymplecticGeometry.Floer.MarkedTrajectory.restrictMarks`. This is compatible with isomorphisms,
so it gives a map `SymplecticGeometry.Floer.markedModuli.restrictMarks` from the set
`markedModuli.restrictMarksSet e` of classes whose kept marks are stable to the classes with `m`
extra marks. This file shows that this set is open and that the map is continuous for the Gromov
topologies, and that it commutes with forgetting all extra marks.

The labels of the marks are `Fin 2 ⊕ Fin r`, and `e` acts on them as
`markLabelEmbedding e = Function.Embedding.sumMap (.refl _) e`. On the universal curves, forgetting
the marks outside its range is `StableCurve.forget` along `(markLabelEmbedding e).optionMap`. On
the fibre over a stable tree, forgetting marks is the contraction read through `fiberHomeomorph`
(`StableCurve.TreeCurve.forget_fiberHomeomorph`), and the contraction is the identity when the
tree with the kept marks is already stable
(`StableCurve.TreeCurve.forget_fiberHomeomorph_of_isStable_reindex`). So the forgetful
map of universal curves, times the identity of the target, carries the graph of a marked
trajectory onto the graph of the one with fewer marks (`MarkedTrajectory.graph_restrictMarks`);
since graphs are compact, the image of the closure is the closure of the image. Images of compact
sets under a continuous map depend continuously on them for the Vietoris topology
(`Continuous.nonemptyCompacts_map`), which gives the continuity.

This description also follows a sequence of points through forgetting marks. Forgetting marks is
continuous on the universal curves and sends `toCurve` to `toCurve` of the marked trajectory with
fewer marks (`MarkedTrajectory.forget_toCurve`); on the fibre over a stable tree `C` it is the
contraction, and an isomorphism of trees does not move the points of the fibre
(`StableCurve.TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph`). So if the points of the
universal curve of points `zs i` of the domains of marked trajectories tend to the point of `z` in
the fibre over `C`, then with only the marks along `e` kept they tend to the point of the image of
`z` under the contraction and an isomorphism onto the marked domain of a limit
(`MarkedTrajectory.tendsto_toCurve_restrictMarks`).

The projection of the universal curve to the space of stable curves sends the graph of a class
to the single point of its marked domain, `SymplecticGeometry.Floer.markedModuli.markedDomain`
(`markedModuli.proj_fst_of_mem_graph`). So that point lies in an open set exactly when the graph
lies in its preimage, and the map is continuous (`markedModuli.continuous_markedDomain`). The
condition that the kept marks are stable depends only on this point
(`StableCurve.TreeCurve.isStable_reindex_iff_of_toModuli_eq`), and it is an open condition on it
(`StableCurve.isOpen_reindexStableLocus`), so it is open on classes.

Conversely, on `restrictMarksSet e` the Gromov topology is induced by the map that
sends a class to the class with fewer marks and to the point of its marked domain
(`markedModuli.isInducing_restrictMarks_markedDomain`). A limit point of the graphs lies over the
limit point of the marked domains, and forgetting marks sends it into the limit of the graphs
with fewer marks. Over a point where the kept marks are stable, forgetting the other marks is
injective on the fibre (`StableCurve.TreeCurve.injOn_forget_of_isStable_reindex`), so the limit
point lies in the graph of the limit; with the compactness of the universal curve, this gives
the convergence of the graphs
(`TopologicalSpace.NonemptyCompacts.tendsto_of_tendsto_map_of_injOn`).

Finally, keeping only some of the extra marks is an open map on `restrictMarksSet e`
(`markedModuli.isOpenMap_restrictMarks`): the extra marks that are forgotten can be followed into
every nearby marked trajectory. Near a class, the topology is that of the class with fewer marks
and of the point of the marked domain, and forgetting marks on the spaces of stable curves is open
where nothing is contracted (`StableCurve.image_forget_mem_nhds`). So a nearby class with fewer
marks has a marked domain isomorphic to a stable tree `C` near the marked domain with all the
marks, with the other marks forgotten, and the marks of `C` carried along this isomorphism give
the missing marks (`MarkedTrajectory.exists_restrictMarks_eq`).

Two classes with the same trajectory, with `r` and `s` extra marks, both come from one class by
keeping some of its extra marks, and each of its extra marks is kept in one of the two
(`markedModuli.exists_restrictMarks_eq_and_eq`). It is built on the domain of one representative,
with the extra marks of the other carried over by the isomorphism of trajectories
(`TauCeti.NodalGluing.Marking.map`) and the two sets of marks merged; since two such marks may
sit at the same point, it can have fewer than `r + s` extra marks. Both this proof and that of
`MarkedTrajectory.exists_restrictMarks_eq` add marks to a marked trajectory: a marking of its
domain that relabels to its marks, and with which the domain is stable, gives a marked trajectory
with more extra marks (`MarkedTrajectory.extendMarks`), from which keeping the old marks gives
back the first one (`MarkedTrajectory.restrictMarks_extendMarks`).

Every stable trajectory is the trajectory of a marked one
(`MarkedTrajectory.exists_toTrajectory_eq`): three new marks on every component of its domain,
away from the nodes and the marks `x⁻`, `x⁺`, make the domain stable
(`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_le_encard_specialPoints`). So every class of
stable trajectories is in the range of `forgetMarks r` for some `r` (`exists_forgetMarks_eq`),
without any compactness of `M`.

These give the openness of `forgetMarks r` (`isOpenMap_forgetMarks`). Let `U` be open and let a
class `c'` with `s` extra marks have the same trajectory as some `c ∈ U`. Merge `c` and `c'` into
one class `d`. The classes near `d` that give a class in `U` when their marks are kept as in `c`
form an open set, since keeping marks is continuous; keeping the marks of `c'` on it is open and
lands in the preimage of the image of `U`. Forgetting the marks on the disjoint union over `r` of
the spaces of marked trajectories is then continuous, open and onto, so the countable bases of
these spaces give one of the space of trajectories (`trajectoryModuli.secondCountableTopology`).

Since `forgetMarks r` is continuous and open, and `markedModuli` has a countable base, a sequence
of classes of trajectories that tends to `forgetMarks r c` lifts, for large `ν`, to a sequence of
marked classes that tends to `c` (`tendsto_nhds_iff_exists_marks`). This is the lifting of
convergent sequences along open maps, `IsOpenMap.tendsto_nhds_iff_exists_lift`.

## Main definitions

* `SymplecticGeometry.Floer.MarkedTrajectory.restrictMarks`: the marked trajectory with only the
  extra marks `e i` kept, when its domain with them is stable.
* `SymplecticGeometry.Floer.MarkedTrajectory.extendMarks`: the marked trajectory with the same
  trajectory and more extra marks, given by a marking of the domain.
* `SymplecticGeometry.Floer.markedModuli.restrictMarksSet`: the classes of marked trajectories
  whose kept marks are stable.
* `SymplecticGeometry.Floer.markedModuli.restrictMarks`: the class with only the kept marks.
* `SymplecticGeometry.Floer.markedModuli.markedDomain`: the point of the marked domain of a class
  in the space of stable curves.

## Main results

* `SymplecticGeometry.Floer.MarkedTrajectory.tendsto_toCurve_restrictMarks`: points of the
  universal curve that tend to a point of the fibre over a stable tree give, with fewer marks,
  points that tend to its image under the contraction and an isomorphism.
* `SymplecticGeometry.Floer.MarkedTrajectory.graph_restrictMarks`: forgetting marks on the
  universal curves, times the identity of the target, carries the graph onto the graph of the
  marked trajectory with fewer marks.
* `SymplecticGeometry.Floer.markedModuli.isOpen_restrictMarksSet`: the set of classes whose kept
  marks are stable is open.
* `SymplecticGeometry.Floer.markedModuli.continuous_restrictMarks`: keeping only some extra marks
  is continuous on it.
* `SymplecticGeometry.Floer.markedModuli.forgetMarks_restrictMarks`: it commutes with forgetting
  all extra marks.
* `SymplecticGeometry.Floer.markedModuli.proj_fst_of_mem_graph`: the graph of a class lies over
  the point of its marked domain.
* `SymplecticGeometry.Floer.markedModuli.continuous_markedDomain`: the point of the marked domain
  depends continuously on the class.
* `SymplecticGeometry.Floer.markedModuli.isInducing_restrictMarks_markedDomain`: on the classes
  whose kept marks are stable, the class with fewer marks and the point of the marked domain
  together induce the Gromov topology.
* `SymplecticGeometry.Floer.MarkedTrajectory.exists_restrictMarks_eq`: a marked trajectory whose
  marked domain is isomorphic to a stable tree with more marks, with those forgotten, is the
  marked trajectory with fewer marks of one whose marked domain has the point of that tree.
* `SymplecticGeometry.Floer.markedModuli.isOpenMap_restrictMarks`: keeping only some of the extra
  marks is an open map on the classes whose kept marks are stable.
* `SymplecticGeometry.Floer.markedModuli.exists_restrictMarks_eq_and_eq`: two classes with the
  same trajectory are both obtained from one class by keeping some of its extra marks.
* `SymplecticGeometry.Floer.MarkedTrajectory.exists_toTrajectory_eq`: every stable trajectory is
  the trajectory of a marked trajectory.
* `SymplecticGeometry.Floer.exists_forgetMarks_eq`: every class of stable trajectories is the
  image of a class of marked trajectories under forgetting the marks.
* `SymplecticGeometry.Floer.isOpenMap_forgetMarks`: forgetting the marks is an open map.
* `SymplecticGeometry.Floer.tendsto_nhds_iff_exists_marks`: a sequence of classes of trajectories
  tends to `forgetMarks r c` exactly when it comes, for large `ν`, from marked classes that tend
  to `c`.
* `SymplecticGeometry.Floer.trajectoryModuli.secondCountableTopology`: the moduli space of
  trajectories has a countable base.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the step
  of its proof where forgetting some of the added marks is continuous on the open set where the
  remaining ones keep the domain stable, the convergence of the domains that the proof starts
  from, the step where the graphs with all the added marks converge, and the conclusion that the
  added marks can be followed into nearby trajectories; and the idea of its proof of putting the
  added marks of two markings of one domain together, which gives here the openness of forgetting
  all the extra marks.
-/

public noncomputable section

open CategoryTheory Set Topology TauCeti NodalGluing

namespace SymplecticGeometry

namespace Floer

open StableCurve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- The embedding of the labels of the marks of a marked trajectory with `m` extra marks into
those of one with `r` extra marks given by `e : Fin m ↪ Fin r`: it keeps the marks `x⁻` and `x⁺`
and sends the `i`-th extra mark to the `e i`-th. -/
abbrev markLabelEmbedding {m r : ℕ} (e : Fin m ↪ Fin r) : Fin 2 ⊕ Fin m ↪ Fin 2 ⊕ Fin r :=
  Function.Embedding.sumMap (.refl _) e

namespace MarkedTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {m r : ℕ} (x : MarkedTrajectory σ γx γy β r)
  (e : Fin m ↪ Fin r)

/-- **Keeping only some of the extra marks.** For `e : Fin m ↪ Fin r` such that the domain with
only the marks `x⁻`, `x⁺` and the extra marks `e i` is stable, the marked trajectory with the
same trajectory and only these marks, the `i`-th extra mark being the `e i`-th of `x`. -/
@[expose] def restrictMarks (h : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    MarkedTrajectory σ γx γy β m where
  toTrajectory := x.toTrajectory
  isStable := x.isStable
  marking := x.marking.reindex (markLabelEmbedding e)
  marking_point_inl l := by
    rw [Marking.point_reindex]
    exact x.marking_point_inl l
  isStable_markedDomain := h

variable {x e} (h : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable)

/-- The marked trajectory with fewer marks has the trajectory of `x`. -/
@[simp]
theorem toTrajectory_restrictMarks : (x.restrictMarks e h).toTrajectory = x.toTrajectory :=
  (rfl)

/-- The marks of the marked trajectory with fewer marks are those of `x` with the labels in the
range of `markLabelEmbedding e`. -/
@[simp]
theorem marking_restrictMarks :
    (x.restrictMarks e h).marking = x.marking.reindex (markLabelEmbedding e) :=
  (rfl)

/-- The marked domain of the marked trajectory with fewer marks is the marked domain with the
other marks forgotten, without contracting. -/
theorem markedDomain_restrictMarks :
    (x.restrictMarks e h).markedDomain = x.markedDomain.reindex (markLabelEmbedding e) :=
  (rfl)

/-- **Forgetting marks on the universal curve sends `toCurve` to `toCurve`.** Forgetting along
`(markLabelEmbedding e).optionMap` sends the point of the universal curve of a point `z` of the
domain to the point of `z` for the marked trajectory with only the marks `e i` kept. -/
theorem forget_toCurve (z : GluedCurve x.domain.data) :
    StableCurve.forget (markLabelEmbedding e).optionMap
        (Fintype.three_le_card_option_fin_two_sum (Fin m)) (x.toCurve z) =
      (x.restrictMarks e h).toCurve z := by
  rw [MarkedPreTrajectory.toCurve_def, TreeCurve.forget_fiberHomeomorph_of_isStable_reindex _ _ h,
    (x.restrictMarks e h).toCurve_def z]
  -- The marked domain of `x.restrictMarks e h` is `x.markedDomain.reindex (markLabelEmbedding e)`
  -- by definition (`markedDomain_restrictMarks`), and the proofs of stability are equal.
  rfl

/-- **Points of the universal curve through the contraction.** Let `ys i` be marked trajectories
with `k` extra marks whose kept marks along `e` are stable, let `C` be a stable tree, and let `f`
be an isomorphism from `C` with the marks outside the range of `markLabelEmbedding e` forgotten
to the marked domain of `x`. If the points `zs i` of the domains of `ys i` have images on the
universal curve that tend to the point of `z` in the fibre over `C`, then their images for the
marked trajectories with only the marks along `e` kept tend to `x.toCurve` at the image of `z`
under the contraction `C.contraction (markLabelEmbedding e)` followed by `f`. -/
theorem tendsto_toCurve_restrictMarks {m k : ℕ} {e : Fin m ↪ Fin k} {ι : Type*}
    {l : Filter ι} {ys : ι → MarkedTrajectory σ γx γy β k}
    (hys : ∀ i, ((ys i).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable} {x : MarkedTrajectory σ γx γy β m}
    (f : (C.forget (markLabelEmbedding e)).Iso x.markedDomain) {z : GluedCurve C.data}
    {zs : ∀ i, GluedCurve (ys i).domain.data}
    (hz : Filter.Tendsto (fun i ↦ (ys i).toCurve (zs i)) l (𝓝 (TreeCurve.fiberHomeomorph hC z))) :
    Filter.Tendsto (fun i ↦ ((ys i).restrictMarks e (hys i)).toCurve (zs i)) l
      (𝓝 (x.toCurve (f.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e) z)))) := by
  have h' := Fintype.le_card_option_of_le_card x.three_le_card
  have h := ((continuous_forget (markLabelEmbedding e).optionMap h').tendsto _).comp hz
  rw [TreeCurve.forget_fiberHomeomorph _ hC x.three_le_card] at h
  rw [MarkedPreTrajectory.toCurve_def, TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph f
    (C.isStable_forget _ x.three_le_card)]
  exact h.congr fun i ↦ forget_toCurve (hys i) (zs i)

/-- **The points of the graph of the marked trajectory with fewer marks over the punctured
domain.** For a point `z` of the punctured domain of `x`, the point of `z` on the universal curve
of `x.restrictMarks e h`, paired with the value of `w` of `x` at `z`, lies in the graph of
`x.restrictMarks e h`. -/
theorem mk_toCurve_map_mem_graph_restrictMarks [CompactSpace M] (z : x.domain.punctured) :
    ((x.restrictMarks e h).toCurve (z : GluedCurve x.domain.data), x.map z) ∈
      (x.restrictMarks e h).graph :=
  -- `x.restrictMarks e h` has the trajectory of `x` by definition (`toTrajectory_restrictMarks`),
  -- so the same punctured domain and the same map `w`.
  (x.restrictMarks e h).mk_toCurve_map_mem_graph z

variable [CompactSpace M] [T2Space M]

/-- **The graph of the marked trajectory with fewer marks.** Forgetting marks on the universal
curves along `(markLabelEmbedding e).optionMap`, times the identity of `M × S¹ × Δⁿ`, carries
the graph of a marked trajectory onto the graph of the marked trajectory with only the extra
marks `e i` kept. -/
theorem graph_restrictMarks :
    (x.restrictMarks e h).graph = x.graph.map
      (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap
        (Fintype.three_le_card_option_fin_two_sum (Fin m))) id)
      ((continuous_forget _ (Fintype.three_le_card_option_fin_two_sum (Fin m))).prodMap
        continuous_id) := by
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [TopologicalSpace.NonemptyCompacts.coe_map, MarkedPreTrajectory.coe_graph,
    MarkedPreTrajectory.coe_graph,
    image_closure_of_isCompact x.isCompact_graph
      ((continuous_forget _ _).prodMap continuous_id).continuousOn, ← range_comp]
  congr 2
  funext z
  -- The second components agree since `x.restrictMarks e h` has the trajectory of `x`, so the
  -- same map `w`, by definition (`toTrajectory_restrictMarks`).
  exact Prod.ext (forget_toCurve h z.val).symm rfl

end MarkedTrajectory

namespace MarkedTrajectory.Iso

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {m r : ℕ} {x y : MarkedTrajectory σ γx γy β r}
  {e : Fin m ↪ Fin r}

/-- An isomorphism of marked trajectories is an isomorphism of the marked trajectories with only
the extra marks `e i` kept. -/
def restrictMarks (f : x ⟶ y) (hx : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hy : (y.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    x.restrictMarks e hx ⟶ y.restrictMarks e hy :=
  ⟨⟨(f : x.Iso y).val.hom⟩, mem_isoSubgroupoid_arrows_iff.2 ⟨fun i ↦ by
    -- `dsimp only` turns the marks of the marked pre-trajectories into those of the trajectories.
    dsimp only
    rw [marking_restrictMarks, marking_restrictMarks, Marking.point_reindex, Marking.point_reindex]
    exact (keepsExtraMarks f).apply_marking_point_inr (e i)⟩⟩

end MarkedTrajectory.Iso

namespace MarkedTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {m r : ℕ} {e : Fin m ↪ Fin r}

/-- **Adding extra marks.** The marked trajectory with the trajectory of `y` and the marks `P`, a
marking of the domain of `y` labelled by `Fin 2 ⊕ Fin r` whose relabelling along
`markLabelEmbedding e` is the marking of `y` and with which the domain is stable. -/
@[expose] def extendMarks (y : MarkedTrajectory σ γx γy β m)
    (P : Marking y.domain.data (Fin 2 ⊕ Fin r)) (hP : P.reindex (markLabelEmbedding e) = y.marking)
    (hst : (y.domain.toTreeCurve.withMarking P).IsStable) : MarkedTrajectory σ γx γy β r where
  toTrajectory := y.toTrajectory
  isStable := y.isStable
  marking := P
  marking_point_inl l := by
    rw [← y.marking_point_inl, ← hP, Marking.point_reindex, Function.Embedding.coe_sumMap,
      Sum.map_inl, Function.Embedding.refl_apply]
  isStable_markedDomain := hst

section extendMarks

variable {y : MarkedTrajectory σ γx γy β m} {P : Marking y.domain.data (Fin 2 ⊕ Fin r)}
  (hP : P.reindex (markLabelEmbedding e) = y.marking)
  (hst : (y.domain.toTreeCurve.withMarking P).IsStable)

/-- The marked trajectory with added marks has the trajectory of `y`. -/
@[simp]
theorem toTrajectory_extendMarks : (y.extendMarks P hP hst).toTrajectory = y.toTrajectory :=
  (rfl)

/-- The marks of the marked trajectory with added marks are `P`. -/
@[simp]
theorem marking_extendMarks : (y.extendMarks P hP hst).marking = P :=
  (rfl)

/-- The marked domain of the marked trajectory with added marks is the domain of `y` with the
marks `P`. -/
theorem markedDomain_extendMarks :
    (y.extendMarks P hP hst).markedDomain = y.domain.toTreeCurve.withMarking P :=
  (rfl)

/-- Forgetting the added marks of the marked domain gives back the marked domain of `y`. -/
theorem reindex_markedDomain_extendMarks :
    (y.extendMarks P hP hst).markedDomain.reindex (markLabelEmbedding e) = y.markedDomain := by
  rw [markedDomain_extendMarks, TreeCurve.reindex_withMarking, hP]

/-- The marked domain of the marked trajectory with added marks stays stable when the added marks
are forgotten. -/
theorem isStable_reindex_markedDomain_extendMarks :
    ((y.extendMarks P hP hst).markedDomain.reindex (markLabelEmbedding e)).IsStable :=
  (reindex_markedDomain_extendMarks hP hst) ▸ y.isStable_markedDomain

/-- Keeping only the extra marks `e i` of the marked trajectory with added marks gives `y`. -/
@[simp]
theorem restrictMarks_extendMarks
    (h : ((y.extendMarks P hP hst).markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    (y.extendMarks P hP hst).restrictMarks e h = y :=
  ext (toTrajectory_restrictMarks h) <| by
    rw [marking_restrictMarks, marking_extendMarks]
    exact heq_of_eq hP

end extendMarks

/-- **Extra marks can be added along an isomorphism of domains.** Let `y` be a marked trajectory
with `m` extra marks and `C` a stable tree of spheres with marks labelled by `Fin 2 ⊕ Fin r` that
stays stable with only the marks of the range of `markLabelEmbedding e`, and that then has the
point of the marked domain of `y`. Then `y` is the marked trajectory with only the extra marks
`e i` kept of a marked trajectory `x` with `r` extra marks whose marked domain has the point
of `C`. The marks of `x` are those of `C`, carried to the domain of `y` by the isomorphism of
`C.reindex (markLabelEmbedding e)` with the marked domain of `y`
(`StableCurve.TreeCurve.nonempty_iso_iff_toModuli_eq`,
`StableCurve.TreeCurve.exists_withMarking_iso_of_iso_reindex`). -/
theorem exists_restrictMarks_eq (y : MarkedTrajectory σ γx γy β m) {C : TreeCurve (Fin 2 ⊕ Fin r)}
    (hC : C.IsStable) (h : (C.reindex (markLabelEmbedding e)).IsStable)
    (hCy : (C.reindex (markLabelEmbedding e)).toModuli h =
      y.markedDomain.toModuli y.isStable_markedDomain) :
    ∃ (x : MarkedTrajectory σ γx γy β r)
      (hx : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable),
      x.restrictMarks e hx = y ∧
        x.markedDomain.toModuli x.isStable_markedDomain = C.toModuli hC := by
  obtain ⟨f⟩ := (TreeCurve.nonempty_iso_iff_toModuli_eq h y.isStable_markedDomain).2 hCy
  -- The marks of `C`, carried to the domain of `y`.
  obtain ⟨P, hPy, ⟨g⟩⟩ := TreeCurve.exists_withMarking_iso_of_iso_reindex _ f
  rw [TreeCurve.marking_withMarking] at hPy
  have hPC : (y.domain.toTreeCurve.withMarking P).IsStable := g.isStable_iff.1 hC
  refine ⟨y.extendMarks P hPy hPC, isStable_reindex_markedDomain_extendMarks hPy hPC,
    restrictMarks_extendMarks hPy hPC _, ?_⟩
  simp only [markedDomain_extendMarks]
  exact ((TreeCurve.nonempty_iso_iff_toModuli_eq hC hPC).1 ⟨g⟩).symm

end MarkedTrajectory

/-! ### The point of the marked domain -/

namespace markedModuli

open Groupoid.IsoClasses

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {r : ℕ}

/-- **The point of the marked domain** of a class of marked trajectories with `r` extra marks: the
point in the space of stable curves of the marked domain of any of its marked trajectories
(`markedDomain_mk`), which does not depend on the choice
(`MarkedPreTrajectory.KeepsExtraMarks.toModuli_markedDomain_eq`). -/
def markedDomain : markedModuli σ γx γy β r → Moduli (Fin 2 ⊕ Fin r) :=
  lift (fun x ↦ x.markedDomain.toModuli x.isStable_markedDomain) fun _ _ f ↦
    (MarkedTrajectory.Iso.keepsExtraMarks f).toModuli_markedDomain_eq

/-- The point of the marked domain of the class of a marked trajectory is the point of its
marked domain in the space of stable curves. -/
@[simp]
theorem markedDomain_mk (x : MarkedTrajectory σ γx γy β r) :
    markedDomain (mk x) = x.markedDomain.toModuli x.isStable_markedDomain :=
  lift_mk ..

variable [CompactSpace M] [T2Space M]

/-- **The graph of a class lies over the point of its marked domain**: the projection of the
universal curve to the space of stable curves sends the first component of every point of the
graph to it (`MarkedPreTrajectory.image_fst_graph`, `MarkedPreTrajectory.proj_toCurve`). -/
theorem proj_fst_of_mem_graph {c : markedModuli σ γx γy β r}
    {y : Moduli (Option (Fin 2 ⊕ Fin r)) × (M × AddCircle (1 : ℝ) × orderPolytope (Fin n))}
    (hy : y ∈ graph c) : proj c.three_le_card y.1 = markedDomain c := by
  induction c using ind with | h x => ?_
  rw [graph_mk] at hy
  obtain ⟨z, hz⟩ : y.1 ∈ range x.toCurve := x.image_fst_graph ▸ mem_image_of_mem _ hy
  rw [← hz, markedDomain_mk]
  exact x.proj_toCurve z

/-- **The point of the marked domain is continuous** for the Gromov topology, for compact
Hausdorff `M`. The graph of a class lies over the point of its marked domain
(`proj_fst_of_mem_graph`), so this point lies in an open set `U` exactly when the graph lies in
the preimage of `U`, an open condition for the Vietoris topology. -/
@[fun_prop]
theorem continuous_markedDomain :
    Continuous (markedDomain : markedModuli σ γx γy β r → Moduli (Fin 2 ⊕ Fin r)) := by
  rcases isEmpty_or_nonempty (markedModuli σ γx γy β r) with _ | ⟨⟨c₀⟩⟩
  · exact continuous_of_discreteTopology
  refine continuous_def.2 fun U hU ↦ ?_
  have h₃ := c₀.three_le_card
  have hV : IsOpen (Prod.fst ⁻¹' (proj h₃ ⁻¹' U) :
      Set (Moduli (Option (Fin 2 ⊕ Fin r)) × (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)))) :=
    (hU.preimage (continuous_proj h₃)).preimage continuous_fst
  convert (TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen hV).preimage
    continuous_graph using 1
  ext c
  refine ⟨fun hc y hy ↦ ?_, fun hc ↦ ?_⟩
  · simpa [proj_fst_of_mem_graph hy] using hc
  · obtain ⟨y, hy⟩ := (graph c).nonempty
    simpa [proj_fst_of_mem_graph hy] using hc hy

end markedModuli

namespace markedModuli

open Groupoid.IsoClasses

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {m r : ℕ} (e : Fin m ↪ Fin r)

/-- **The classes whose kept marks are stable**: the classes of marked trajectories with `r`
extra marks that have a representative whose domain, with only the marks `x⁻`, `x⁺` and the
extra marks `e i`, is stable. -/
def restrictMarksSet : Set (markedModuli σ γx γy β r) :=
  {c | ∃ x : MarkedTrajectory σ γx γy β r, mk x = c ∧
    (x.markedDomain.reindex (markLabelEmbedding e)).IsStable}

variable {e}

theorem mk_mem_restrictMarksSet {x : MarkedTrajectory σ γx γy β r}
    (hx : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    mk x ∈ restrictMarksSet e :=
  ⟨x, rfl, hx⟩

/-- A class lies in `restrictMarksSet e` exactly when the domain of each of its marked
trajectories, with only the marks `x⁻`, `x⁺` and the extra marks `e i`, is stable. -/
theorem mk_mem_restrictMarksSet_iff {x : MarkedTrajectory σ γx γy β r} :
    mk x ∈ restrictMarksSet e ↔ (x.markedDomain.reindex (markLabelEmbedding e)).IsStable := by
  refine ⟨fun ⟨y, hyx, hy⟩ ↦ ?_, mk_mem_restrictMarksSet⟩
  obtain ⟨f⟩ := mk_eq_mk_iff.1 hyx
  exact ((MarkedTrajectory.Iso.keepsExtraMarks f).markedDomainIso.reindex _).isStable_iff.1 hy

/-- **Keeping only some of the extra marks on classes**: on the classes whose kept marks are
stable, the class of the marked trajectory with only the extra marks `e i` kept, for any
representative (`restrictMarks_mk`). -/
def restrictMarks (c : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e) : markedModuli σ
    γx γy β m :=
  mk (c.property.choose.restrictMarks e c.property.choose_spec.2)

/-- Keeping only some extra marks of a class is keeping them on any of its marked trajectories. -/
@[simp]
theorem restrictMarks_mk {x : MarkedTrajectory σ γx γy β r} (hc : mk x ∈ restrictMarksSet e) :
    restrictMarks ⟨mk x, hc⟩ = mk (x.restrictMarks e (mk_mem_restrictMarksSet_iff.1 hc)) := by
  obtain ⟨f⟩ := mk_eq_mk_iff.1 hc.choose_spec.1
  exact mk_eq_mk_of_hom (MarkedTrajectory.Iso.restrictMarks f _ _)

/-- **Keeping some extra marks commutes with forgetting all of them.** -/
@[simp]
theorem forgetMarks_restrictMarks (c : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e) :
    forgetMarks m (restrictMarks c) = forgetMarks r c := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  simp

/-- **The point of the marked domain of the class with fewer marks** is the point of the marked
domain of the class with the other marks forgotten (`StableCurve.TreeCurve.toModuli_reindex`). -/
theorem markedDomain_restrictMarks (c : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e)
    :
    markedDomain (restrictMarks c) = StableCurve.forget (markLabelEmbedding e)
      (restrictMarks c).three_le_card (markedDomain (c : markedModuli σ γx γy β r)) := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  rw [restrictMarks_mk, markedDomain_mk, markedDomain_mk]
  -- The marked domain of `x.restrictMarks e _` is `x.markedDomain.reindex (markLabelEmbedding e)`
  -- by definition (`MarkedTrajectory.markedDomain_restrictMarks`).
  exact (x.markedDomain.toModuli_reindex _ x.isStable_markedDomain _).symm

variable [CompactSpace M] [T2Space M]

/-- **The graph of a class with fewer marks.** On the classes whose kept marks are stable,
forgetting marks on the universal curves along `(markLabelEmbedding e).optionMap`, times the
identity of `M × S¹ × Δⁿ`, carries the graph of a class onto the graph of the class with only the
extra marks `e i` kept. -/
theorem graph_restrictMarks (c : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e) :
    graph (restrictMarks c) = (graph (c : markedModuli σ γx γy β r)).map
      (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap
        (Fintype.three_le_card_option_fin_two_sum (Fin m))) id)
      ((continuous_forget _ (Fintype.three_le_card_option_fin_two_sum (Fin m))).prodMap
        continuous_id) := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  rw [restrictMarks_mk, graph_mk, graph_mk, MarkedTrajectory.graph_restrictMarks]

/-- **The classes whose kept marks are stable form an open set.** Whether the kept marks are
stable depends only on the point of the marked domain
(`StableCurve.TreeCurve.isStable_reindex_iff_of_toModuli_eq`), so the set is the preimage under
the continuous map `markedDomain` (`continuous_markedDomain`) of the open set
`StableCurve.reindexStableLocus`
(`StableCurve.isOpen_reindexStableLocus`). -/
theorem isOpen_restrictMarksSet :
    IsOpen (restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e) := by
  convert (isOpen_reindexStableLocus (markLabelEmbedding e)).preimage
    (continuous_markedDomain (σ := σ) (γx := γx) (γy := γy) (β := β) (r := r)) using 1
  ext c
  induction c using ind with | h x => ?_
  rw [mk_mem_restrictMarksSet_iff, mem_preimage, markedDomain_mk,
    TreeCurve.toModuli_mem_reindexStableLocus_iff]

/-- **Keeping only some of the extra marks is continuous** on the open set of classes whose kept
marks are stable, for the Gromov topologies: on graphs, it is the image under a continuous map
(`graph_restrictMarks`), which is continuous for the Vietoris topology. -/
theorem continuous_restrictMarks :
    Continuous (restrictMarks : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e → _) :=
        by
  have h' := Fintype.three_le_card_option_fin_two_sum (Fin m)
  rw [isInducing_graph.continuous_iff]
  have : (graph ∘ restrictMarks : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e → _) =
      (TopologicalSpace.NonemptyCompacts.map
        (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap h') id)
        ((continuous_forget _ h').prodMap continuous_id)) ∘ graph ∘ Subtype.val :=
    funext fun c ↦ graph_restrictMarks c
  rw [this]
  exact ((continuous_forget _ h').prodMap continuous_id).nonemptyCompacts_map.comp
    (continuous_graph.comp continuous_subtypeVal)

/-- **The kept marks and the domain determine the topology** near a class whose kept marks are
stable: on the open set `restrictMarksSet e`, the Gromov topology is induced by the map that
sends a class to the class with only the extra marks `e i` kept and to the point of its marked
domain. So a family of classes converges as soon as the classes with fewer marks and the points
of the marked domains converge.

The map is continuous (`continuous_restrictMarks`, `continuous_markedDomain`). Conversely, the
graphs lie in the fibres of the projection of the universal curve over the points of the marked
domains (`proj_fst_of_mem_graph`), and forgetting marks, times the identity, carries them onto
the graphs with fewer marks (`graph_restrictMarks`). Over a point where the kept marks are
stable this map is injective (`StableCurve.TreeCurve.injOn_forget_of_isStable_reindex`), and the
universal curve is compact, so the graphs converge
(`TopologicalSpace.NonemptyCompacts.tendsto_of_tendsto_map_of_injOn`). -/
theorem isInducing_restrictMarks_markedDomain :
    IsInducing fun c : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e ↦
      (restrictMarks c, markedDomain (c : markedModuli σ γx γy β r)) := by
  have hcont : Continuous fun c : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e ↦
      (restrictMarks c, markedDomain (c : markedModuli σ γx γy β r)) :=
    continuous_restrictMarks.prodMk (continuous_markedDomain.comp continuous_subtypeVal)
  refine isInducing_iff_nhds.2 fun c ↦ le_antisymm (hcont.tendsto c).le_comap ?_
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  have h₃ := x.three_le_card
  have hl := Filter.tendsto_comap (f := fun c : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β
      := β) e ↦
      (restrictMarks c, markedDomain (c : markedModuli σ γx γy β r)))
    (x := 𝓝 (restrictMarks ⟨mk x, hc⟩, markedDomain (mk x)))
  have hgraph := (continuous_graph.tendsto _).comp ((continuous_fst.tendsto _).comp hl)
  simp only [Function.comp_def, graph_restrictMarks] at hgraph
  rw [← Filter.tendsto_id', (isInducing_graph.comp IsInducing.subtypeVal).tendsto_nhds_iff]
  refine TopologicalSpace.NonemptyCompacts.tendsto_of_tendsto_map_of_injOn _
    ((continuous_proj h₃).comp continuous_fst) (b := fun c ↦ markedDomain c.val)
    (Filter.Eventually.of_forall fun c y hy ↦ proj_fst_of_mem_graph hy)
    (fun y hy ↦ proj_fst_of_mem_graph hy)
    ((continuous_snd.tendsto _).comp hl) hgraph ?_
  rintro ⟨w, y⟩ hw ⟨w', y'⟩ hw' hww'
  simp only [Prod.map, Prod.mk.injEq, id] at hww'
  simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, markedDomain_mk] at hw hw'
  rw [TreeCurve.injOn_forget_of_isStable_reindex _ x.isStable_markedDomain
    (mk_mem_restrictMarksSet_iff.1 hc) hw hw' hww'.1, hww'.2]

/-- **Extra marks can be followed: keeping only some of the extra marks is an open map** on the
open set of classes whose kept marks are stable, for compact Hausdorff `M`. In other words, if
`(x, P ⊔ Q)` is a marked trajectory whose domain stays stable with only the marks `P`, then every
class near that of `(x, P)` is the class of some `(y, P')` that carries marks `Q'` such that the
class of `(y, P' ⊔ Q')` is near that of `(x, P ⊔ Q)`.

Near the class of `(x, P ⊔ Q)`, the topology is that of the class with fewer marks and the point
of the marked domain (`isInducing_restrictMarks_markedDomain`). Forgetting marks on the spaces of
stable curves sends neighbourhoods of the point of the marked domain to neighbourhoods
(`StableCurve.image_forget_mem_nhds`). So the point of the marked domain of a nearby `(y, P')` is
obtained by forgetting marks from the point of a stable tree `C` near that of `(x, P ⊔ Q)`, and
the marks of `C` carried to the domain of `y` give `Q'`
(`MarkedTrajectory.exists_restrictMarks_eq`). -/
theorem isOpenMap_restrictMarks :
    IsOpenMap (restrictMarks : restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e → _) := by
  refine IsOpenMap.of_nhds_le fun c ↦ Filter.le_map fun U hU ↦ ?_
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  have h' := (restrictMarks ⟨mk x, hc⟩).three_le_card
  -- A neighbourhood `V × W` of the class with fewer marks and of the point of the marked domain
  -- whose preimage lies in `U`.
  rw [isInducing_restrictMarks_markedDomain.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 ht
  -- The point of the marked domain lies in the open set where the kept marks stay stable.
  have hxS : markedDomain (mk x) ∈ reindexStableLocus (markLabelEmbedding e) := by
    rw [markedDomain_mk, TreeCurve.toModuli_mem_reindexStableLocus_iff]
    exact mk_mem_restrictMarksSet_iff.1 hc
  have hWS := image_forget_mem_nhds (markLabelEmbedding e) h' hxS
    (Filter.inter_mem hW ((isOpen_reindexStableLocus _).mem_nhds hxS))
  rw [← markedDomain_restrictMarks ⟨mk x, hc⟩] at hWS
  refine Filter.mem_of_superset (Filter.inter_mem hV (continuous_markedDomain.continuousAt hWS)) ?_
  rintro d ⟨hdV, w, ⟨hwW, hwS⟩, hwd⟩
  induction d using ind with | h y => ?_
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  have h := (TreeCurve.toModuli_mem_reindexStableLocus_iff hC).1 hwS
  rw [TreeCurve.toModuli_reindex _ _ hC h, markedDomain_mk] at hwd
  obtain ⟨z, hz, hzy, hzC⟩ := MarkedTrajectory.exists_restrictMarks_eq y hC h hwd
  refine ⟨⟨mk z, mk_mem_restrictMarksSet hz⟩, htU (hVW ⟨?_, ?_⟩), ?_⟩
  · simpa only [restrictMarks_mk, hzy] using hdV
  · simpa only [markedDomain_mk, hzC] using hwW
  · simp only [restrictMarks_mk, hzy]

end markedModuli

/-! ### Merging two markings of one trajectory -/

namespace MarkedTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {r s : ℕ}

/-- **Two markings of one trajectory merge into one.** Let `x` and `x'` be marked trajectories
with `r` and `s` extra marks and isomorphic trajectories. Then there are a marked trajectory `z`
with some number `k` of extra marks and embeddings `e : Fin r ↪ Fin k`, `e' : Fin s ↪ Fin k`,
whose ranges cover `Fin k`, such that keeping only the extra marks `e i` of `z` gives `x`, and
keeping only the extra marks `e' j` gives a marked trajectory isomorphic to `x'`. -/
theorem exists_restrictMarks_eq_and_nonempty_iso (x : MarkedTrajectory σ γx γy β r)
    (x' : MarkedTrajectory σ γx γy β s) (f : x'.toTrajectory ⟶ x.toTrajectory) :
    ∃ (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k) (z : MarkedTrajectory σ γx γy β k)
      (hz : (z.markedDomain.reindex (markLabelEmbedding e)).IsStable)
      (hz' : (z.markedDomain.reindex (markLabelEmbedding e')).IsStable),
      z.restrictMarks e hz = x ∧ Nonempty (x' ⟶ z.restrictMarks e' hz') ∧
        ∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t := by
  -- `z` has the trajectory of `x`. Its extra marks are the points of the domain of `x` that carry
  -- an extra mark of `x` or an extra mark of `x'` carried over by the isomorphism of domains `F`;
  -- an extra mark of `x` and one of `x'` may sit at the same point, so `k` can be less than
  -- `r + s`.
  set F := PreTrajectory.Iso.domainIso f.hom
  have hP (l : Fin 2) :
      x.marking.point (.inl l) = (x'.marking.map F.toIso).point (.inl l) := by
    rw [Marking.point_map, AuxiliaryIso.coe_toIso, x'.marking_point_inl, x.marking_point_inl]
    exact (TreeCurve.Iso.apply_point _ l).symm
  obtain ⟨k, e, e', R, hRe, hRe', he⟩ := x.marking.exists_reindex_sumMap_eq_and_eq _ hP
  replace hRe : R.reindex (markLabelEmbedding e) = x.marking := hRe
  have hRe'' (l) : F (x'.marking.point l) = (R.reindex (markLabelEmbedding e')).point l := by
    rw [markLabelEmbedding, hRe', Marking.point_map, AuxiliaryIso.coe_toIso]
  -- The domain with all these marks is stable, since it is with fewer of them.
  have hst : (x.domain.toTreeCurve.withMarking R).IsStable := by
    refine TreeCurve.IsStable.of_reindex (e := markLabelEmbedding e) ?_
    rw [TreeCurve.reindex_withMarking, hRe]
    exact x.isStable_markedDomain
  -- The domain with the marks `e' j` is isomorphic to the marked domain of `x'`.
  have hz' : ((x.extendMarks R hRe hst).markedDomain.reindex (markLabelEmbedding e')).IsStable := by
    rw [markedDomain_extendMarks, TreeCurve.reindex_withMarking]
    exact (TreeCurve.Iso.mk' (C := x'.markedDomain)
      (C' := x.domain.toTreeCurve.withMarking (R.reindex (markLabelEmbedding e'))) F.toIso
      fun l ↦ by rw [AuxiliaryIso.coe_toIso]; exact hRe'' l).isStable_iff.1 x'.isStable_markedDomain
  refine ⟨_, e, e', x.extendMarks R hRe hst, isStable_reindex_markedDomain_extendMarks hRe hst, hz',
    restrictMarks_extendMarks hRe hst _,
    ⟨⟨⟨f⟩, mem_isoSubgroupoid_arrows_iff.2 ⟨fun j ↦ ?_⟩⟩⟩, he⟩
  -- `dsimp only` turns the marks of the marked pre-trajectories into those of the trajectories.
  dsimp only
  rw [marking_restrictMarks, marking_extendMarks]
  exact hRe'' (.inr j)

end MarkedTrajectory

namespace markedModuli

open Groupoid.IsoClasses

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {r s : ℕ}

/-- **Two markings of one trajectory merge into one.** Two classes `c` and `c'` of marked
trajectories with `r` and `s` extra marks and the same trajectory are the classes with fewer
marks of one class `d` with some number `k` of extra marks, kept along embeddings
`e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover `Fin k`. -/
theorem exists_restrictMarks_eq_and_eq (c : markedModuli σ γx γy β r) (c' : markedModuli σ γx γy β
    s)
    (h : forgetMarks r c = forgetMarks s c') :
    ∃ (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k) (d : markedModuli σ γx γy β k)
      (hd : d ∈ restrictMarksSet e) (hd' : d ∈ restrictMarksSet e'),
      restrictMarks ⟨d, hd⟩ = c ∧ restrictMarks ⟨d, hd'⟩ = c' ∧
        ∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t := by
  induction c using ind with | h x => ?_
  induction c' using ind with | h x' => ?_
  rw [forgetMarks_mk, forgetMarks_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff] at h
  obtain ⟨f⟩ := h
  obtain ⟨k, e, e', z, hz, hz', hzx, ⟨g⟩, he⟩ :=
    MarkedTrajectory.exists_restrictMarks_eq_and_nonempty_iso x x' (inv f)
  refine ⟨k, e, e', mk z, mk_mem_restrictMarksSet hz, mk_mem_restrictMarksSet hz', ?_, ?_, he⟩
  · rw [restrictMarks_mk, hzx]
  · rw [restrictMarks_mk]
    exact (mk_eq_mk_of_hom g).symm

end markedModuli

/-! ### Every stable trajectory can be marked -/

namespace MarkedTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **Every stable trajectory can be marked.** A stable trajectory is the trajectory of a marked
trajectory with some number `r` of extra marks: three new marks on every component of the domain,
away from its special points, make the domain stable. -/
theorem exists_toTrajectory_eq {x : Trajectory σ γx γy β} (hx : x.IsStable) :
    ∃ (r : ℕ) (y : MarkedTrajectory σ γx γy β r), y.toTrajectory = x := by
  obtain ⟨r, m, hm, h3⟩ := x.domain.marking.exists_reindex_inl_eq_le_encard_specialPoints 3
  refine ⟨r, ⟨x, m, fun l ↦ ?_, (TreeCurve.isStable_iff_forall_two_lt_encard _).2 fun v ↦
    lt_of_lt_of_le (by norm_num) (h3 v), hx⟩, rfl⟩
  rw [← hm, Marking.point_reindex, Function.Embedding.inl_apply]

end MarkedTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **Every class of stable trajectories is in the range of forgetting the marks** of the classes
of marked trajectories with some number `r` of extra marks. -/
theorem exists_forgetMarks_eq (c : trajectoryModuli σ γx γy β) :
    ∃ (r : ℕ) (d : markedModuli σ γx γy β r), forgetMarks r d = c := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  obtain ⟨r, y, rfl⟩ := MarkedTrajectory.exists_toTrajectory_eq hx
  exact ⟨r, Groupoid.IsoClasses.mk y, forgetMarks_mk y⟩

/-! ### Forgetting the marks is open, and a countable base -/

variable [CompactSpace M] [T2Space M]

/-- **Forgetting the marks is an open map** from the moduli space of marked trajectories with `r`
extra marks to the moduli space of trajectories, for compact Hausdorff `M`. If `c'` with `s`
extra marks has the same trajectory as `c ∈ U`, both come from one class `d` by keeping some of
its marks (`markedModuli.exists_restrictMarks_eq_and_eq`); keeping the marks of `c` is continuous
near `d` and keeping those of `c'` is open (`markedModuli.continuous_restrictMarks`,
`markedModuli.isOpenMap_restrictMarks`), so the image of `U` contains a neighbourhood of `c'`.

Milestone: *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`), the clause that
the maps forgetting the marks are open. -/
theorem isOpenMap_forgetMarks (r : ℕ) :
    IsOpenMap (forgetMarks r : markedModuli σ γx γy β r → trajectoryModuli σ γx γy β) := by
  intro U hU
  refine isOpen_trajectoryModuli_iff.2 fun s ↦ isOpen_iff_mem_nhds.2 ?_
  rintro c' ⟨c, hcU, hcc'⟩
  obtain ⟨k, e, e', d, hd, hd', hdc, hdc', -⟩ :=
    markedModuli.exists_restrictMarks_eq_and_eq c c' hcc'
  -- The classes with `k` extra marks whose kept marks along `e` are stable and give a class in
  -- `U` form an open set, since `restrictMarksSet e` is open.
  have hT : IsOpen (Subtype.val '' (markedModuli.restrictMarks ⁻¹' U :
      Set (markedModuli.restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e))) :=
    markedModuli.isOpen_restrictMarksSet.isOpenMap_subtypeVal _
      (markedModuli.continuous_restrictMarks.isOpen_preimage U hU)
  have hdT : (⟨d, hd'⟩ : markedModuli.restrictMarksSet e') ∈ Subtype.val ⁻¹'
      (Subtype.val '' (markedModuli.restrictMarks ⁻¹' U :
        Set (markedModuli.restrictMarksSet (σ := σ) (γx := γx) (γy := γy) (β := β) e))) :=
    ⟨⟨d, hd⟩, by rwa [mem_preimage, hdc], rfl⟩
  have h := markedModuli.isOpenMap_restrictMarks.image_mem_nhds
    ((hT.preimage continuous_subtypeVal).mem_nhds hdT)
  rw [hdc'] at h
  refine Filter.mem_of_superset h ?_
  rintro _ ⟨d', ⟨d'', hd''U, hd''⟩, rfl⟩
  refine ⟨_, hd''U, ?_⟩
  rw [markedModuli.forgetMarks_restrictMarks, markedModuli.forgetMarks_restrictMarks, hd'']

open Filter in
/-- **The sequential criterion for convergence of trajectories**, for compact Hausdorff `M`. Let
`c` be a class of marked trajectories with `r` extra marks. A sequence `x ν` of classes of
trajectories tends to the class `forgetMarks r c` exactly when there are classes `d ν` of marked
trajectories with `r` extra marks, with `forgetMarks r (d ν) = x ν` for large `ν`, that tend to
`c`.

Milestone: *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`), the clause that
characterizes the convergent sequences. -/
theorem tendsto_nhds_iff_exists_marks {r : ℕ} {c : markedModuli σ γx γy β r}
    {x : ℕ → trajectoryModuli σ γx γy β} :
    Tendsto x atTop (𝓝 (forgetMarks r c)) ↔ ∃ d : ℕ → markedModuli σ γx γy β r,
      (∀ᶠ ν in atTop, forgetMarks r (d ν) = x ν) ∧ Tendsto d atTop (𝓝 c) :=
  (isOpenMap_forgetMarks r).tendsto_nhds_iff_exists_lift (continuous_forgetMarks r).continuousAt

/-- **The moduli space of trajectories has a countable base**, for compact Hausdorff `M`. Forgetting
the marks, on the disjoint union over `r` of the moduli spaces of marked trajectories, is
continuous (`continuous_forgetMarks`), open (`isOpenMap_forgetMarks`) and onto
(`exists_forgetMarks_eq`), and this disjoint union has a countable base
(`markedModuli.instSecondCountableTopology`).

Milestone: *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`), the clause that
the topology has a countable base. -/
instance trajectoryModuli.secondCountableTopology :
    SecondCountableTopology (trajectoryModuli σ γx γy β) :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    (π := fun c : Σ r, markedModuli σ γx γy β r ↦ forgetMarks c.1 c.2)
    ⟨fun c ↦ by obtain ⟨r, d, h⟩ := exists_forgetMarks_eq c; exact ⟨⟨r, d⟩, h⟩,
      continuous_sigma fun r ↦ continuous_forgetMarks r,
      isOpenMap_sigma.2 fun r ↦ isOpenMap_forgetMarks r⟩

end Floer

end SymplecticGeometry

end
