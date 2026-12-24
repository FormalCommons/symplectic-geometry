/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.GromovTopology
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Open
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.InjectiveContraction
import SymplecticGeometry.Topology.Maps.Open
import SymplecticGeometry.Topology.Sets.VietorisTopology

/-!
# Keeping and adding extra marks on marked thickened trajectories

A marked thickened trajectory `x` with `r'` extra marks
(`SymplecticGeometry.Floer.MarkedThickenedTrajectory`) is in particular a marked pre-trajectory,
so the operations on marks of `Floer.MarkedPreTrajectory` apply to it. For `e : Fin m ↪ Fin r'`
whose range contains the labels `pos` of the extra marks of the data, and such that the domain
with only the marks `x⁻`, `x⁺` and the extra marks `e i` is stable, keeping only these marks gives
a marked thickened trajectory with the same thickened trajectory
(`MarkedThickenedTrajectory.restrictMarks`): its marked pre-trajectory is
`MarkedPreTrajectory.restrictMarks`, and its labels `pos` are those of `x` read through `e`. Its
graph is the image of that of `x` under forgetting marks on the universal curves
(`MarkedThickenedTrajectory.graph_restrictMarks`, from `MarkedPreTrajectory.graph_restrictMarks`),
and an isomorphism of marked thickened trajectories is one of the marked thickened trajectories
with fewer marks (`MarkedThickenedTrajectory.Iso.restrictMarks`).

Conversely, a marking of the domain whose relabelling along `e` is the marking of `y` adds marks
to `y` (`MarkedThickenedTrajectory.extendMarks`, built on `MarkedPreTrajectory.extendMarks`),
keeping the labels `pos` composed with `e`, and keeping the old marks gives back `y`
(`MarkedThickenedTrajectory.restrictMarks_extendMarks`). Marks can so be added along an
isomorphism of the marked domain with a stable tree of spheres that has more marks
(`MarkedThickenedTrajectory.exists_restrictMarks_eq`, from
`MarkedPreTrajectory.exists_restrictMarks_eq`).

These definitions and statements follow `Floer.MarkedTrajectory.restrictMarks`,
`Floer.MarkedTrajectory.Iso.restrictMarks`, `Floer.MarkedTrajectory.extendMarks`,
`Floer.MarkedTrajectory.restrictMarks_extendMarks` and
`Floer.MarkedTrajectory.exists_restrictMarks_eq` in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Hausdorff`, with the labels `pos` added.

On classes, the point of the marked domain of any representative gives a map
`SymplecticGeometry.Floer.markedThickenedModuli.markedDomain` to the space of stable curves. The
compact set of the graph of a class lies over it (`markedThickenedModuli.proj_fst_of_mem_graph`),
so it is continuous (`markedThickenedModuli.continuous_markedDomain`, by
`TopologicalSpace.NonemptyCompacts.continuous_of_forall_mem_eq`). Keeping the
extra marks `e i` is well defined on the classes of `markedThickenedModuli.restrictMarksSet e`,
those whose labels `pos` lie in the range of `e` and whose kept marks are stable, and gives
`markedThickenedModuli.restrictMarks`. That set is open
(`markedThickenedModuli.isOpen_restrictMarksSet`): the stability is read off the point of the
marked domain, and the condition on `pos` is open since `pos` is locally constant
(`markedThickenedModuli.isLocallyConstant_graph_fst`). The map is continuous
(`markedThickenedModuli.continuous_restrictMarks`): its labels are determined by those of the class
through the injective map of composing with `e`, and its compact set is the image of that of the
class under forgetting marks.

These follow `Floer.markedModuli.markedDomain`, `Floer.markedModuli.proj_fst_of_mem_graph`,
`Floer.markedModuli.continuous_markedDomain`, `Floer.markedModuli.restrictMarksSet`,
`Floer.markedModuli.restrictMarks`, `Floer.markedModuli.markedDomain_restrictMarks`,
`Floer.markedModuli.graph_restrictMarks`, `Floer.markedModuli.isOpen_restrictMarksSet` and
`Floer.markedModuli.continuous_restrictMarks`, also in that file, with the labels `pos` added to the
set and to the graph.

On `restrictMarksSet e`, the topology is induced by the class with fewer marks together with the
point of the marked domain (`markedThickenedModuli.isInducing_restrictMarks_markedDomain`). The
labels `pos` of a class are `e` composed with those of the class with fewer marks, and the point
`x.e` of the obstruction spaces of a representative `x` is that of the class with fewer marks, so
both follow it. What is
left is the compact set of the marked pre-trajectory, which lies in the compact product of the
universal curve and `M × S¹ × Δⁿ`; there forgetting marks is injective over the point of the
marked domain, which is what `TopologicalSpace.NonemptyCompacts.tendsto_of_tendsto_map_of_injOn`
asks for. That lemma needs a compact space, which the factor of the obstruction spaces is not, so
that point is taken off before it is applied and put back after
(`Continuous.nonemptyCompacts_map'`). Keeping only the extra marks `e i` is then an open map on
`restrictMarksSet e` (`markedThickenedModuli.isOpenMap_restrictMarks`): a nearby class with
fewer marks gets back the forgotten marks from a stable tree near the marked domain
(`MarkedThickenedTrajectory.exists_restrictMarks_eq`). As for
`Floer.markedModuli.isOpenMap_restrictMarks`, these steps are the hypotheses of the criterion
`IsOpenMap.of_isInducing_prodMk_of_exists_lift`.

The inducing property follows the proof of
`Floer.markedModuli.isInducing_restrictMarks_markedDomain`, in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Hausdorff`, with the labels `pos` and the
point `x.e` of the obstruction spaces added.

Two classes with the same image in `thickenedModuli` merge: both are obtained, by keeping marks,
from one class with more marks (`markedThickenedModuli.exists_restrictMarks_eq_and_eq`, from
`MarkedThickenedTrajectory.exists_restrictMarks_eq_and_nonempty_iso`). The merged marked
thickened trajectory is built on the domain of one representative, with the marks of the other
carried over by the isomorphism of domains and the two families merged
(`TauCeti.NodalGluing.Marking.exists_reindex_sumMap_eq_and_eq`). Its labels `pos` lie in the
ranges of both embeddings: the isomorphism carries the mark of each extra mark of a datum in one
representative to that of the other, and the merged marks are pairwise distinct. These proofs
adapt `Floer.MarkedTrajectory.exists_restrictMarks_eq_and_nonempty_iso` and
`Floer.markedModuli.exists_restrictMarks_eq_and_eq`, also in that file.

## Main definitions

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.restrictMarks`: the marked thickened
  trajectory with only the extra marks `e i` kept.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso.restrictMarks`: the isomorphism of the
  marked thickened trajectories with fewer marks given by an isomorphism.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.extendMarks`: the marked thickened
  trajectory with the same thickened trajectory and more extra marks.
* `SymplecticGeometry.Floer.markedThickenedModuli.markedDomain`: the point of the marked domain of
  a class.
* `SymplecticGeometry.Floer.markedThickenedModuli.restrictMarksSet`: the classes whose labels `pos`
  lie in the range of `e` and whose kept marks are stable.
* `SymplecticGeometry.Floer.markedThickenedModuli.restrictMarks`: the class with only the kept
  marks.

## Main results

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.graph_restrictMarks`: the graph of the
  marked thickened trajectory with fewer marks is the image of the graph under forgetting marks.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.restrictMarks_extendMarks`: keeping the old
  marks of the marked thickened trajectory with added marks gives it back.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.exists_restrictMarks_eq`: a marked
  thickened trajectory whose marked domain is a stable tree with some marks forgotten is the
  marked thickened trajectory with fewer marks of one whose marked domain is that tree.
* `SymplecticGeometry.Floer.markedThickenedModuli.continuous_markedDomain`: the point of the
  marked domain is continuous.
* `SymplecticGeometry.Floer.markedThickenedModuli.isOpen_restrictMarksSet`: the classes on which
  the marks can be kept form an open set.
* `SymplecticGeometry.Floer.markedThickenedModuli.continuous_restrictMarks`: keeping only some
  extra marks is continuous there.
* `SymplecticGeometry.Floer.thickenedModuli.forgetMarks_restrictMarks`: it commutes with
  forgetting all extra marks.
* `SymplecticGeometry.Floer.markedThickenedModuli.isInducing_restrictMarks_markedDomain`: there
  the topology is induced by the class with fewer marks and the point of the marked domain.
* `SymplecticGeometry.Floer.markedThickenedModuli.isOpenMap_restrictMarks`: keeping only some
  extra marks is an open map there.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.exists_restrictMarks_eq_and_nonempty_iso`:
  two marked thickened trajectories with isomorphic thickened trajectories are both obtained, up
  to isomorphism, from one with more marks by keeping some of its extra marks.
* `SymplecticGeometry.Floer.markedThickenedModuli.exists_restrictMarks_eq_and_eq`: two classes with
  the same image in the thickened space are both obtained from one class by keeping some of its
  extra marks.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the
  forgetting of some of the added marks where the remaining ones keep the domain stable, which
  this file gives for one marked thickened trajectory, and the step of its proof where this
  forgetting is continuous on the open set where it is defined, which this file gives for classes
  of marked thickened trajectories; the steps of its proof where the graphs with all the
  added marks converge and where the added marks are followed into nearby trajectories, which
  this file gives as the openness of keeping some of the extra marks; and the idea of its proof
  of putting the added marks of two markings of one domain together, which this file gives for
  classes of marked thickened trajectories.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set

namespace SymplecticGeometry.Floer

open StableCurve SemiSSet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace MarkedThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {m r' : ℕ}

/-! ### Keeping only some of the extra marks -/

section restrictMarks

variable (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') (e : Fin m ↪ Fin r')

/-- **Keeping only some of the extra marks.** For `e : Fin m ↪ Fin r'` whose range contains the
labels `pos` of the extra marks of the data, and such that the domain with only the marks `x⁻`,
`x⁺` and the extra marks `e i` is stable, the marked thickened trajectory with the thickened
trajectory of `x` and only these marks, the `i`-th extra mark being the `e i`-th of `x`: its
marked pre-trajectory is `MarkedPreTrajectory.restrictMarks`, and the label of an extra mark of a
datum is the `i` with `e i` its label for `x`. -/
@[expose] def restrictMarks (hpos : range x.pos ⊆ range e)
    (hst : (x.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    MarkedThickenedTrajectory σ p q β h 𝔰 A m where
  toThickenedTrajectory := x.toThickenedTrajectory
  isStable := x.isStable
  marks := x.marks.reindex (markLabelEmbedding e)
  marks_point_inl := (x.toMarkedPreTrajectory.restrictMarks e hst).marking_point_inl
  isStable_markedDomain := hst
  pos k := e.invOfMemRange ⟨x.pos k, hpos (mem_range_self k)⟩
  marks_point_inr_pos α k := by
    rw [Marking.point_reindex, Function.Embedding.coe_sumMap, Sum.map_inr,
      Function.Embedding.left_inv_of_invOfMemRange]
    exact x.marks_point_inr_pos α k

variable {x e} (hpos : range x.pos ⊆ range e)
  (hst : (x.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable)

/-- The marked thickened trajectory with fewer marks has the thickened trajectory of `x`. -/
@[simp]
theorem toThickenedTrajectory_restrictMarks :
    (x.restrictMarks e hpos hst).toThickenedTrajectory = x.toThickenedTrajectory :=
  (rfl)

/-- The marks of the marked thickened trajectory with fewer marks are those of `x` with the labels
in the range of `markLabelEmbedding e`. -/
@[simp]
theorem marks_restrictMarks :
    (x.restrictMarks e hpos hst).marks = x.marks.reindex (markLabelEmbedding e) :=
  (rfl)

/-- The marked thickened trajectory with fewer marks has, as a marked pre-trajectory, the marked
pre-trajectory with fewer marks. -/
@[simp]
theorem toMarkedPreTrajectory_restrictMarks :
    (x.restrictMarks e hpos hst).toMarkedPreTrajectory =
      x.toMarkedPreTrajectory.restrictMarks e hst :=
  (rfl)

/-- The label of an extra mark of a datum for the marked thickened trajectory with fewer marks is
the preimage under `e` of its label for `x`. -/
theorem pos_restrictMarks (k : Σ α : A, Fin α.val.2.r) :
    (x.restrictMarks e hpos hst).pos k = e.invOfMemRange ⟨x.pos k, hpos (mem_range_self k)⟩ :=
  (rfl)

/-- The label of an extra mark of a datum for the marked thickened trajectory with fewer marks,
sent by `e`, is its label for `x`. -/
@[simp]
theorem apply_pos_restrictMarks (k : Σ α : A, Fin α.val.2.r) :
    e ((x.restrictMarks e hpos hst).pos k) = x.pos k := by
  rw [pos_restrictMarks, Function.Embedding.left_inv_of_invOfMemRange]

/-- The labels `pos` of the marked thickened trajectory with fewer marks, composed with `e`, are
those of `x`. -/
theorem comp_pos_restrictMarks : e ∘ (x.restrictMarks e hpos hst).pos = x.pos :=
  funext (apply_pos_restrictMarks hpos hst)

/-- **The graph of the marked thickened trajectory with fewer marks.** Forgetting marks on the
universal curves along `(markLabelEmbedding e).optionMap`, times the identity of the other
factors, carries the graph of a marked thickened trajectory onto the graph of the marked
thickened trajectory with only the extra marks `e i` kept
(`MarkedPreTrajectory.graph_restrictMarks`). -/
theorem graph_restrictMarks :
    (x.restrictMarks e hpos hst).graph = x.graph.map
      (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap
        (Fintype.three_le_card_option_fin_two_sum (Fin m))) id)
      ((continuous_forget _ (Fintype.three_le_card_option_fin_two_sum (Fin m))).prodMap
        continuous_id) := by
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_graph, coe_graph,
    toMarkedPreTrajectory_restrictMarks, MarkedPreTrajectory.graph_restrictMarks,
    TopologicalSpace.NonemptyCompacts.coe_map, image_image, image_image]
  simp only [toThickenedTrajectory_restrictMarks, Prod.map_fst, Prod.map_snd, Prod.map_apply, id]

end restrictMarks

namespace Iso

variable {x y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'} {e : Fin m ↪ Fin r'}

/-- An isomorphism of marked thickened trajectories is an isomorphism of the marked thickened
trajectories with only the extra marks `e i` kept. -/
def restrictMarks (f : x ⟶ y) (hposx : range x.pos ⊆ range e)
    (hx : (x.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hposy : range y.pos ⊆ range e)
    (hy : (y.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    x.restrictMarks e hposx hx ⟶ y.restrictMarks e hposy hy :=
  ⟨⟨(f : x.Iso y).val.hom⟩,
    mem_isoSubgroupoid_arrows_iff.2 ((keepsExtraMarks f).restrictMarks hx hy)⟩

end Iso

/-! ### Adding extra marks -/

section extendMarks

variable {e : Fin m ↪ Fin r'}

/-- **Adding extra marks.** The marked thickened trajectory with the thickened trajectory of `y`
and the marks `P`, a marking of the domain of `y` labelled by `Fin 2 ⊕ Fin r'` whose relabelling
along `markLabelEmbedding e` is the marking of `y` and with which the domain is stable: its marked
pre-trajectory is `MarkedPreTrajectory.extendMarks`, and the label of an extra mark of a datum is
the image under `e` of its label for `y`. -/
@[expose] def extendMarks (y : MarkedThickenedTrajectory σ p q β h 𝔰 A m)
    (P : Marking y.domain.data (Fin 2 ⊕ Fin r')) (hP : P.reindex (markLabelEmbedding e) = y.marks)
    (hst : (y.domain.toTreeCurve.withMarking P).IsStable) :
    MarkedThickenedTrajectory σ p q β h 𝔰 A r' where
  toThickenedTrajectory := y.toThickenedTrajectory
  isStable := y.isStable
  marks := P
  marks_point_inl := (y.toMarkedPreTrajectory.extendMarks P hP hst).marking_point_inl
  isStable_markedDomain := hst
  pos := e ∘ y.pos
  marks_point_inr_pos α k := by
    rw [← y.marks_point_inr_pos, ← hP, Marking.point_reindex, Function.Embedding.coe_sumMap,
      Sum.map_inr, Function.comp_apply]

variable {y : MarkedThickenedTrajectory σ p q β h 𝔰 A m}
  {P : Marking y.domain.data (Fin 2 ⊕ Fin r')}
  (hP : P.reindex (markLabelEmbedding e) = y.marks)
  (hst : (y.domain.toTreeCurve.withMarking P).IsStable)

/-- The marked thickened trajectory with added marks has the thickened trajectory of `y`. -/
@[simp]
theorem toThickenedTrajectory_extendMarks :
    (y.extendMarks P hP hst).toThickenedTrajectory = y.toThickenedTrajectory :=
  (rfl)

/-- The marks of the marked thickened trajectory with added marks are `P`. -/
@[simp]
theorem marks_extendMarks : (y.extendMarks P hP hst).marks = P :=
  (rfl)

/-- The labels `pos` of the marked thickened trajectory with added marks are those of `y`
composed with `e`. -/
@[simp]
theorem pos_extendMarks : (y.extendMarks P hP hst).pos = e ∘ y.pos :=
  (rfl)

/-- The marked thickened trajectory with added marks has, as a marked pre-trajectory, the marked
pre-trajectory with added marks. -/
@[simp]
theorem toMarkedPreTrajectory_extendMarks :
    (y.extendMarks P hP hst).toMarkedPreTrajectory =
      y.toMarkedPreTrajectory.extendMarks P hP hst :=
  (rfl)

/-- The labels `pos` of the marked thickened trajectory with added marks lie in the range of
`e`. -/
theorem range_pos_extendMarks_subset : range (y.extendMarks P hP hst).pos ⊆ range e := by
  rw [pos_extendMarks]
  exact range_comp_subset_range _ _

/-- Keeping only the extra marks `e i` of the marked thickened trajectory with added marks gives
`y`. -/
@[simp]
theorem restrictMarks_extendMarks (hpos : range (y.extendMarks P hP hst).pos ⊆ range e)
    (h' : ((y.extendMarks P hP hst).toMarkedPreTrajectory.markedDomain.reindex
      (markLabelEmbedding e)).IsStable) :
    (y.extendMarks P hP hst).restrictMarks e hpos h' = y :=
  ext (toThickenedTrajectory_restrictMarks hpos h') <| by
    rw [marks_restrictMarks, marks_extendMarks]
    exact heq_of_eq hP

end extendMarks

/-- **Extra marks can be added along an isomorphism of domains.** Let `y` be a marked thickened
trajectory with `m` extra marks and `C` a stable tree of spheres with marks labelled by
`Fin 2 ⊕ Fin r'` that stays stable with only the marks of the range of `markLabelEmbedding e`, and
that then has the point of the marked domain of `y`. Then `y` is the marked thickened trajectory
with only the extra marks `e i` kept of a marked thickened trajectory `x` with `r'` extra marks
whose marked domain has the point of `C` (`MarkedPreTrajectory.exists_restrictMarks_eq`). -/
theorem exists_restrictMarks_eq {e : Fin m ↪ Fin r'} (y : MarkedThickenedTrajectory σ p q β h 𝔰 A m)
    {C : TreeCurve (Fin 2 ⊕ Fin r')} (hC : C.IsStable)
    (hCe : (C.reindex (markLabelEmbedding e)).IsStable)
    (hCy : (C.reindex (markLabelEmbedding e)).toModuli hCe =
      y.toMarkedPreTrajectory.markedDomain.toModuli y.isStable_markedDomain) :
    ∃ (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') (hpos : range x.pos ⊆ range e)
      (hx : (x.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable),
      x.restrictMarks e hpos hx = y ∧
        x.toMarkedPreTrajectory.markedDomain.toModuli x.isStable_markedDomain = C.toModuli hC := by
  obtain ⟨⟨p', P, hP, hst⟩, hx, hxy, hxC⟩ :=
    y.toMarkedPreTrajectory.exists_restrictMarks_eq hC hCe hCy
  -- The marked pre-trajectory found has the pre-trajectory of `y`, and its marks relabel to
  -- those of `y`, so it is the marked pre-trajectory of `y` with the marks `P` added.
  have hp : p' = y.toPreTrajectory := congrArg MarkedPreTrajectory.toPreTrajectory hxy
  subst hp
  have hm := congr_arg_heq MarkedPreTrajectory.marking hxy
  rw [MarkedPreTrajectory.marking_restrictMarks] at hm
  have hPy : P.reindex (markLabelEmbedding e) = y.marks := eq_of_heq hm
  have hext : (⟨y.toPreTrajectory, P, hP, hst⟩ : MarkedPreTrajectory σ p.solution q.solution β r') =
      (y.extendMarks P hPy hst).toMarkedPreTrajectory := by
    rw [toMarkedPreTrajectory_extendMarks]
    refine MarkedPreTrajectory.ext ?_ ?_
    · rw [MarkedPreTrajectory.toPreTrajectory_extendMarks]
    · rw [MarkedPreTrajectory.marking_extendMarks]
      exact .rfl
  rw [hext] at hx hxC
  exact ⟨y.extendMarks P hPy hst, range_pos_extendMarks_subset hPy hst, hx,
    restrictMarks_extendMarks hPy hst _ _, hxC⟩

/-- **Two markings of one thickened trajectory merge into one.** For marked thickened
trajectories `x` and `x'` with `r'` and `s` extra marks and an isomorphism `f` of their thickened
trajectories, there are embeddings `e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges
cover `Fin k`, and a marked thickened trajectory `z` with `k` extra marks whose labels `pos` lie
in both ranges, such that keeping the extra marks `e i` of `z` gives `x` and keeping the extra
marks `e' j` gives a marked thickened trajectory isomorphic to `x'`. -/
theorem exists_restrictMarks_eq_and_nonempty_iso {s : ℕ}
    (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r')
    (x' : MarkedThickenedTrajectory σ p q β h 𝔰 A s)
    (f : x'.toThickenedTrajectory ⟶ x.toThickenedTrajectory) :
    ∃ (k : ℕ) (e : Fin r' ↪ Fin k) (e' : Fin s ↪ Fin k)
      (z : MarkedThickenedTrajectory σ p q β h 𝔰 A k) (hpos : range z.pos ⊆ range e)
      (hz : (z.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable)
      (hpos' : range z.pos ⊆ range e')
      (hz' : (z.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e')).IsStable),
      z.restrictMarks e hpos hz = x ∧ Nonempty (x' ⟶ z.restrictMarks e' hpos' hz') ∧
        ∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t := by
  -- `z` has the thickened trajectory of `x`. Its extra marks are the points of the domain of `x`
  -- that carry an extra mark of `x` or an extra mark of `x'` carried over by the isomorphism of
  -- domains `F`.
  set F := PreTrajectory.Iso.domainIso f.val.hom
  have hP (l : Fin 2) :
      x.marks.point (.inl l) = (x'.marks.map F.toIso).point (.inl l) := by
    rw [Marking.point_map, AuxiliaryIso.coe_toIso, x'.marks_point_inl, x.marks_point_inl]
    exact (TreeCurve.Iso.apply_point _ l).symm
  obtain ⟨k, e, e', R, hRe, hRe', he⟩ := x.marks.exists_reindex_sumMap_eq_and_eq _ hP
  replace hRe : R.reindex (markLabelEmbedding e) = x.marks := hRe
  have hRe'' (l) : F (x'.marks.point l) = (R.reindex (markLabelEmbedding e')).point l := by
    rw [markLabelEmbedding, hRe', Marking.point_map, AuxiliaryIso.coe_toIso]
  -- The domain with all these marks is stable, since it is with fewer of them.
  have hst : (x.domain.toTreeCurve.withMarking R).IsStable := by
    refine TreeCurve.IsStable.of_reindex (e := markLabelEmbedding e) ?_
    rw [TreeCurve.reindex_withMarking, hRe]
    exact x.isStable_markedDomain
  -- The domain with the marks `e' j` is isomorphic to the marked domain of `x'`.
  have hz' : ((x.extendMarks R hRe hst).toMarkedPreTrajectory.markedDomain.reindex
      (markLabelEmbedding e')).IsStable := by
    rw [toMarkedPreTrajectory_extendMarks, MarkedPreTrajectory.markedDomain_extendMarks,
      TreeCurve.reindex_withMarking]
    exact (TreeCurve.Iso.mk' (C := x'.toMarkedPreTrajectory.markedDomain)
      (C' := x.domain.toTreeCurve.withMarking (R.reindex (markLabelEmbedding e'))) F.toIso
      fun l ↦ by rw [AuxiliaryIso.coe_toIso]; exact hRe'' l).isStable_iff.1 x'.isStable_markedDomain
  have hz : ((x.extendMarks R hRe hst).toMarkedPreTrajectory.markedDomain.reindex
      (markLabelEmbedding e)).IsStable := by
    rw [toMarkedPreTrajectory_extendMarks]
    exact MarkedPreTrajectory.isStable_reindex_markedDomain_extendMarks hRe hst
  -- The mark of `x` of the label `pos ⟨α, i⟩` and the mark of `x'` of the same datum carried over
  -- by `F` are the same point of the domain, so they have the same label in `R`.
  have hpos (a : Σ α : A, Fin α.val.2.r) : e (x.pos a) = e' (x'.pos a) := by
    obtain ⟨α, i⟩ := a
    refine Sum.inr_injective (R.point_injective ?_)
    have h₁ := Marking.point_reindex R (markLabelEmbedding e) (.inr (x.pos ⟨α, i⟩))
    have h₂ := Marking.point_reindex R (markLabelEmbedding e') (.inr (x'.pos ⟨α, i⟩))
    simp only [markLabelEmbedding, Function.Embedding.coe_sumMap, Sum.map_inr] at h₁ h₂
    rw [← h₁, ← h₂, hRe, ← hRe'', x.marks_point_inr_pos, x'.marks_point_inr_pos,
      (ThickenedTrajectory.Iso.keepsThickening f).domainIso_segmentIncl_marking_point_inr]
  have hpos' : range (x.extendMarks R hRe hst).pos ⊆ range e' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨x'.pos a, (hpos a).symm⟩
  refine ⟨_, e, e', x.extendMarks R hRe hst, range_pos_extendMarks_subset hRe hst, hz, hpos', hz',
    restrictMarks_extendMarks hRe hst _ _,
    ⟨⟨⟨f⟩, mem_isoSubgroupoid_arrows_iff.2 ⟨fun j ↦ ?_⟩⟩⟩, he⟩
  exact hRe'' (.inr j)

end MarkedThickenedTrajectory

/-! ### The point of the marked domain of a class -/

namespace markedThickenedModuli

open Groupoid.IsoClasses

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {m r' : ℕ}

/-- **The point of the marked domain** of a class of marked thickened trajectories with `r'` extra
marks: the point in the space of stable curves of the marked domain of any of its marked
thickened trajectories (`markedDomain_mk`), which does not depend on the choice
(`MarkedPreTrajectory.KeepsExtraMarks.toModuli_markedDomain_eq`). -/
def markedDomain : markedThickenedModuli σ p q β h 𝔰 A r' → Moduli (Fin 2 ⊕ Fin r') :=
  lift (fun x ↦ x.toMarkedPreTrajectory.markedDomain.toModuli x.isStable_markedDomain)
    fun _ _ f ↦ (MarkedThickenedTrajectory.Iso.keepsExtraMarks f).toModuli_markedDomain_eq

/-- The point of the marked domain of the class of a marked thickened trajectory is the point of
its marked domain in the space of stable curves. -/
@[simp]
theorem markedDomain_mk (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') :
    markedDomain (mk x) = x.toMarkedPreTrajectory.markedDomain.toModuli x.isStable_markedDomain :=
  lift_mk ..

/-- **The graph of a class lies over the point of its marked domain**: the projection of the
universal curve to the space of stable curves sends the first component of every point of the
compact set of the graph to it (`MarkedPreTrajectory.image_fst_graph`,
`MarkedPreTrajectory.proj_toCurve`). -/
theorem proj_fst_of_mem_graph {c : markedThickenedModuli σ p q β h 𝔰 A r'}
    {y : Moduli (Option (Fin 2 ⊕ Fin r')) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E)}
    (hy : y ∈ (graph c).2) : proj c.three_le_card y.1 = markedDomain c := by
  induction c using ind with | h x => ?_
  rw [graph_mk, ← SetLike.mem_coe, MarkedThickenedTrajectory.coe_graph] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨z, hz⟩ : y'.1 ∈ range x.toMarkedPreTrajectory.toCurve :=
    x.toMarkedPreTrajectory.image_fst_graph ▸ mem_image_of_mem _ hy'
  rw [← hz, markedDomain_mk]
  exact x.toMarkedPreTrajectory.proj_toCurve z

/-- **The point of the marked domain is continuous** for the Gromov topology. The compact set of
the graph of a class lies over the point of its marked domain (`proj_fst_of_mem_graph`), so this
point lies in an open set `U` exactly when that compact set lies in the preimage of `U`, an open
condition for the Vietoris topology. -/
@[fun_prop]
theorem continuous_markedDomain :
    Continuous
      (markedDomain : markedThickenedModuli σ p q β h 𝔰 A r' → Moduli (Fin 2 ⊕ Fin r')) := by
  rcases isEmpty_or_nonempty (markedThickenedModuli σ p q β h 𝔰 A r') with _ | ⟨⟨c₀⟩⟩
  · exact continuous_of_discreteTopology
  exact TopologicalSpace.NonemptyCompacts.continuous_of_forall_mem_eq
    (continuous_snd.comp continuous_graph) ((continuous_proj c₀.three_le_card).comp continuous_fst)
    fun _ _ hy ↦ proj_fst_of_mem_graph hy

/-! ### Keeping only some of the extra marks on classes -/

variable (e : Fin m ↪ Fin r')

/-- **The classes whose kept marks are stable and contain the marks of the data**: the classes
of marked thickened trajectories with `r'` extra marks that have a representative whose labels
`pos` lie in the range of `e` and whose domain, with only the marks `x⁻`, `x⁺` and the extra marks
`e i`, is stable. -/
def restrictMarksSet : Set (markedThickenedModuli σ p q β h 𝔰 A r') :=
  {c | ∃ x : MarkedThickenedTrajectory σ p q β h 𝔰 A r', mk x = c ∧ range x.pos ⊆ range e ∧
    (x.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable}

variable {e}

/-- The class of a marked thickened trajectory whose labels `pos` lie in the range of `e` and
whose kept marks are stable lies in `restrictMarksSet e`. -/
theorem mk_mem_restrictMarksSet {x : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    (hpos : range x.pos ⊆ range e)
    (hx : (x.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    mk x ∈ restrictMarksSet e :=
  ⟨x, rfl, hpos, hx⟩

/-- The class of a marked thickened trajectory lies in `restrictMarksSet e` exactly when its
labels `pos` lie in the range of `e` and its domain, with only the marks `x⁻`, `x⁺` and the extra
marks `e i`, is stable. -/
theorem mk_mem_restrictMarksSet_iff {x : MarkedThickenedTrajectory σ p q β h 𝔰 A r'} :
    mk x ∈ restrictMarksSet e ↔ range x.pos ⊆ range e ∧
      (x.toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e)).IsStable := by
  refine ⟨fun ⟨y, hyx, hpos, hy⟩ ↦ ?_, fun h ↦ mk_mem_restrictMarksSet h.1 h.2⟩
  obtain ⟨f⟩ := mk_eq_mk_iff.1 hyx
  exact ⟨MarkedThickenedTrajectory.Iso.pos_eq f ▸ hpos,
    ((MarkedThickenedTrajectory.Iso.keepsExtraMarks f).markedDomainIso.reindex _).isStable_iff.1
      hy⟩

/-- **Keeping only some of the extra marks on classes**: on the classes whose kept marks are
stable and contain the marks of the data, the class of the marked thickened trajectory with only
the extra marks `e i` kept, for any representative (`restrictMarks_mk`). -/
def restrictMarks (c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰)
    (A := A) e) : markedThickenedModuli σ p q β h 𝔰 A m :=
  mk (c.property.choose.restrictMarks e c.property.choose_spec.2.1 c.property.choose_spec.2.2)

/-- Keeping only some extra marks of a class is keeping them on any of its marked thickened
trajectories. -/
@[simp]
theorem restrictMarks_mk {x : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    (hc : mk x ∈ restrictMarksSet e) :
    restrictMarks ⟨mk x, hc⟩ = mk (x.restrictMarks e (mk_mem_restrictMarksSet_iff.1 hc).1
      (mk_mem_restrictMarksSet_iff.1 hc).2) := by
  obtain ⟨f⟩ := mk_eq_mk_iff.1 hc.choose_spec.1
  exact mk_eq_mk_of_hom (MarkedThickenedTrajectory.Iso.restrictMarks f _ _ _ _)

/-- **Keeping some extra marks commutes with forgetting all of them.** -/
@[simp]
theorem _root_.SymplecticGeometry.Floer.thickenedModuli.forgetMarks_restrictMarks
    (c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰) (A := A) e) :
    thickenedModuli.forgetMarks m (restrictMarks c) = thickenedModuli.forgetMarks r' c := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  simp

/-- **The point of the marked domain of the class with fewer marks** is the point of the marked
domain of the class with the other marks forgotten (`StableCurve.TreeCurve.toModuli_reindex`). -/
theorem markedDomain_restrictMarks
    (c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰) (A := A) e) :
    markedDomain (restrictMarks c) = StableCurve.forget (markLabelEmbedding e)
      (restrictMarks c).three_le_card
        (markedDomain (c : markedThickenedModuli σ p q β h 𝔰 A r')) := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  rw [restrictMarks_mk, markedDomain_mk, markedDomain_mk]
  -- The marked domain of `x.restrictMarks e _ _` is that of `x` reindexed along
  -- `markLabelEmbedding e` by definition (`MarkedPreTrajectory.markedDomain_restrictMarks`); a
  -- rewrite cannot change it, since the stability proof depends on it.
  exact (TreeCurve.toModuli_reindex _ _ x.isStable_markedDomain _).symm

/-- **The labels of the class with fewer marks**, sent by `e`, are the labels of the class
(`MarkedThickenedTrajectory.comp_pos_restrictMarks`). -/
theorem comp_graph_fst_restrictMarks
    (c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰) (A := A) e) :
    e ∘ (graph (restrictMarks c)).1 = (graph (c : markedThickenedModuli σ p q β h 𝔰 A r')).1 := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  rw [restrictMarks_mk, graph_mk, graph_mk]
  exact MarkedThickenedTrajectory.comp_pos_restrictMarks (mk_mem_restrictMarksSet_iff.1 hc).1
    (mk_mem_restrictMarksSet_iff.1 hc).2

/-- **The compact set of the graph of a class with fewer marks.** On `restrictMarksSet e`,
forgetting marks on the universal curves along `(markLabelEmbedding e).optionMap`, times the
identity of the other factors, carries the compact set of the graph of a class onto that of the
class with only the extra marks `e i` kept (`MarkedThickenedTrajectory.graph_restrictMarks`). -/
theorem graph_snd_restrictMarks
    (c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰) (A := A) e) :
    (graph (restrictMarks c)).2 = (graph (c : markedThickenedModuli σ p q β h 𝔰 A r')).2.map
      (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap
        (Fintype.three_le_card_option_fin_two_sum (Fin m))) id)
      ((continuous_forget _ (Fintype.three_le_card_option_fin_two_sum (Fin m))).prodMap
        continuous_id) := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  rw [restrictMarks_mk, graph_mk, graph_mk]
  exact MarkedThickenedTrajectory.graph_restrictMarks (mk_mem_restrictMarksSet_iff.1 hc).1
    (mk_mem_restrictMarksSet_iff.1 hc).2

/-- **The classes whose kept marks are stable and contain the marks of the data form an open
set.** Whether the kept marks are stable depends only on the point of the marked domain
(`StableCurve.TreeCurve.toModuli_mem_reindexStableLocus_iff`), so this condition is the preimage
under the continuous map `markedDomain` of the open set `StableCurve.reindexStableLocus`
(`StableCurve.isOpen_reindexStableLocus`); and the condition on the labels `pos` is open since
they are locally constant (`isLocallyConstant_graph_fst`). -/
theorem isOpen_restrictMarksSet :
    IsOpen (restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰) (A := A) e) := by
  convert ((isLocallyConstant_graph_fst (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰)
    (A := A) (r' := r')) {f | range f ⊆ range e}).inter
    ((isOpen_reindexStableLocus (markLabelEmbedding e)).preimage continuous_markedDomain) using 1
  ext c
  induction c using ind with | h x => ?_
  rw [mk_mem_restrictMarksSet_iff, mem_inter_iff, mem_preimage, mem_preimage, graph_mk,
    markedDomain_mk, TreeCurve.toModuli_mem_reindexStableLocus_iff, mem_ofPred_eq]

/-- **Keeping only some of the extra marks is continuous** on the open set `restrictMarksSet e`,
for the Gromov topologies. Its labels are determined by those of the class, through the injective
map of composing with `e` (`comp_graph_fst_restrictMarks`), so they are locally constant; and on
the compact sets of the graphs it is the image under a continuous map (`graph_snd_restrictMarks`),
which is continuous for the Vietoris topology. -/
theorem continuous_restrictMarks :
    Continuous (restrictMarks : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h)
      (𝔰 := 𝔰) (A := A) e → _) := by
  have h' := Fintype.three_le_card_option_fin_two_sum (Fin m)
  rw [isInducing_graph.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · refine (IsLocallyConstant.desc _ (e ∘ ·) ?_ e.injective.comp_left).continuous
    have : ((e ∘ ·) ∘ fun c ↦ (graph (restrictMarks c)).1) =
        (fun c : markedThickenedModuli σ p q β h 𝔰 A r' ↦ (graph c).1) ∘
          (Subtype.val : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰)
            (A := A) e → _) :=
      funext fun c ↦ comp_graph_fst_restrictMarks c
    rw [this]
    exact isLocallyConstant_graph_fst.comp_continuous continuous_subtypeVal
  · have : (fun c ↦ (graph (restrictMarks c)).2 : restrictMarksSet (σ := σ) (p := p) (q := q)
        (β := β) (h := h) (𝔰 := 𝔰) (A := A) e → _) =
        (TopologicalSpace.NonemptyCompacts.map
          (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap h') id)
          ((continuous_forget _ h').prodMap continuous_id)) ∘ (fun c ↦ (graph c).2) ∘
            Subtype.val :=
      funext fun c ↦ graph_snd_restrictMarks c
    rw [this]
    exact ((continuous_forget _ h').prodMap continuous_id).nonemptyCompacts_map.comp
      ((continuous_snd.comp continuous_graph).comp continuous_subtypeVal)

/-! ### Keeping only some of the extra marks is an open map -/

open Topology

/-- All points of the compact set of the graph of a class have the same last component, the point
`x.e` of the obstruction spaces of any representative `x`
(`MarkedThickenedTrajectory.coe_graph`). -/
private theorem snd_snd_eq_of_mem_graph {c : markedThickenedModuli σ p q β h 𝔰 A r'}
    {y y' : Moduli (Option (Fin 2 ⊕ Fin r')) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E)}
    (hy : y ∈ (graph c).2) (hy' : y' ∈ (graph c).2) : y.2.2 = y'.2.2 := by
  induction c using ind with | h x => ?_
  rw [graph_mk, ← SetLike.mem_coe, MarkedThickenedTrajectory.coe_graph] at hy hy'
  obtain ⟨_, -, rfl⟩ := hy
  obtain ⟨_, -, rfl⟩ := hy'
  rfl

/-- The compact set of the graph of a class is the set of its points without their last
component, each completed by the last component `y₀.2.2` of any one of its points `y₀`
(`snd_snd_eq_of_mem_graph`). -/
private theorem coe_graph_snd_eq_image {c : markedThickenedModuli σ p q β h 𝔰 A r'}
    {y₀ : Moduli (Option (Fin 2 ⊕ Fin r')) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E)}
    (hy₀ : y₀ ∈ (graph c).2) :
    ((graph c).2 : Set _) = (fun z : Moduli (Option (Fin 2 ⊕ Fin r')) ×
        (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) ↦ (z.1, z.2, y₀.2.2)) ''
      ((fun y : Moduli (Option (Fin 2 ⊕ Fin r')) ×
        (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E) ↦
          (y.1, y.2.1)) '' (graph c).2) := by
  rw [image_image]
  refine ((image_congr fun y hy ↦ ?_).trans (image_id _)).symm
  have := snd_snd_eq_of_mem_graph hy₀ hy
  exact Prod.ext rfl (Prod.ext rfl this)

/-- **The kept marks and the domain determine the topology** near a class whose kept marks are
stable and contain the marks of the data: on the open set `restrictMarksSet e`, the Gromov
topology is induced by the map that sends a class to the class with only the extra marks `e i`
kept and to the point of its marked domain.

The map is continuous (`continuous_restrictMarks`, `continuous_markedDomain`). Conversely, the
labels `pos` of a class are `e` composed with those of the class with fewer marks
(`comp_graph_fst_restrictMarks`), so they converge with it. The compact set of the graph of a
class is that of its marked pre-trajectory times the point `x.e` of the obstruction spaces of a
representative `x`, which is that of the class with fewer marks. The compact sets of the marked
pre-trajectories lie in the compact space of the product of the universal curve and
`M × S¹ × Δⁿ`, over the points of the marked domains (`proj_fst_of_mem_graph`), and forgetting
marks, times the identity, carries them onto those with fewer marks (`graph_snd_restrictMarks`);
this map is injective over a point where the kept marks are stable
(`StableCurve.TreeCurve.injOn_forget_of_isStable_reindex`), so they converge
(`TopologicalSpace.NonemptyCompacts.tendsto_of_tendsto_map_of_injOn`), and so do the compact sets
of the graphs with the points of the obstruction spaces added. -/
theorem isInducing_restrictMarks_markedDomain :
    IsInducing fun c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰)
        (A := A) e ↦
      (restrictMarks c, markedDomain (c : markedThickenedModuli σ p q β h 𝔰 A r')) := by
  set F := fun c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰)
      (A := A) e ↦ (restrictMarks c, markedDomain (c : markedThickenedModuli σ p q β h 𝔰 A r'))
  have hcont : Continuous F :=
    continuous_restrictMarks.prodMk (continuous_markedDomain.comp continuous_subtypeVal)
  refine isInducing_iff_nhds.2 fun c ↦ le_antisymm (hcont.tendsto c).le_comap ?_
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  have h₃ := three_le_card (mk x)
  have h' := Fintype.three_le_card_option_fin_two_sum (Fin m)
  have hl := Filter.tendsto_comap (f := F) (x := 𝓝 (F ⟨mk x, hc⟩))
  have hR := (continuous_fst.tendsto _).comp hl
  rw [← Filter.tendsto_id', (isInducing_graph.comp IsInducing.subtypeVal).tendsto_nhds_iff,
    Prod.tendsto_iff]
  constructor
  · -- The labels are `e` composed with those of the class with fewer marks.
    have := ((continuous_of_discreteTopology
      (f := ((e ∘ ·) : ((Σ α : A, Fin α.val.2.r) → Fin m) → _))).tendsto _).comp
        (((continuous_fst.comp continuous_graph).tendsto _).comp hR)
    convert this using 1
    · exact funext fun c ↦ (comp_graph_fst_restrictMarks c).symm
    · exact congrArg 𝓝 (comp_graph_fst_restrictMarks _).symm
  -- The projection forgetting the vectors of the obstruction spaces, the vectors, and the compact
  -- sets without the vectors, for the classes with `r'` and with `m` extra marks.
  let π (k : ℕ) := fun y : Moduli (Option (Fin 2 ⊕ Fin k)) ×
    (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E) ↦ (y.1, y.2.1)
  have hπ (k : ℕ) : Continuous (π k) := by fun_prop
  let K (k : ℕ) (c : markedThickenedModuli σ p q β h 𝔰 A k) := (graph c).2.map (π k) (hπ k)
  have hKc (k : ℕ) : Continuous (K k) := (hπ k).nonemptyCompacts_map.comp
    (continuous_snd.comp continuous_graph)
  let v (c : markedThickenedModuli σ p q β h 𝔰 A m) : (α : A) → α.val.2.E :=
    (graph c).2.nonempty.some.2.2
  have hv : Continuous v := TopologicalSpace.NonemptyCompacts.continuous_of_forall_mem_eq
    (continuous_snd.comp continuous_graph) (continuous_snd.comp continuous_snd)
    fun c _ hy ↦ snd_snd_eq_of_mem_graph hy (graph c).2.nonempty.some_mem
  -- The compact set of the graph of a class is the one without the vectors, with the vector of
  -- the class with fewer marks added.
  have hG (c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰)
      (A := A) e) : (graph (c : markedThickenedModuli σ p q β h 𝔰 A r')).2 =
        (K r' c).map (fun z ↦ (z.1, z.2, v (restrictMarks c))) (by fun_prop) := by
    obtain ⟨y₀, hy₀⟩ := (graph (c : markedThickenedModuli σ p q β h 𝔰 A r')).2.nonempty
    have hy₁ : Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap h') id y₀ ∈
        (graph (restrictMarks c)).2 := by
      rw [graph_snd_restrictMarks, ← SetLike.mem_coe, TopologicalSpace.NonemptyCompacts.coe_map]
      exact mem_image_of_mem _ hy₀
    refine TopologicalSpace.NonemptyCompacts.ext ?_
    have hv₀ : y₀.2.2 = v (restrictMarks c) :=
      snd_snd_eq_of_mem_graph hy₁ (graph (restrictMarks c)).2.nonempty.some_mem
    rw [TopologicalSpace.NonemptyCompacts.coe_map, TopologicalSpace.NonemptyCompacts.coe_map]
    conv_lhs => rw [coe_graph_snd_eq_image hy₀]
    simp only [π, hv₀]
  -- The compact sets without the vectors converge, since their images under forgetting marks do.
  have hKl : Filter.Tendsto (fun c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h)
      (𝔰 := 𝔰) (A := A) e ↦ K r' (c : markedThickenedModuli σ p q β h 𝔰 A r'))
      (Filter.comap F (𝓝 (F ⟨mk x, hc⟩))) (𝓝 (K r' (mk x))) := by
    refine TopologicalSpace.NonemptyCompacts.tendsto_of_tendsto_map_of_injOn
      ((continuous_forget (markLabelEmbedding e).optionMap h').prodMap continuous_id)
      ((continuous_proj h₃).comp continuous_fst)
      (b := fun c ↦ markedDomain c.val) (Filter.Eventually.of_forall fun c y hy ↦ ?_)
      (fun y hy ↦ ?_) ((continuous_snd.tendsto _).comp hl) ?_ ?_
    · obtain ⟨y', hy', rfl⟩ := hy
      exact proj_fst_of_mem_graph hy'
    · obtain ⟨y', hy', rfl⟩ := hy
      exact proj_fst_of_mem_graph hy'
    · have hK (c : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰)
          (A := A) e) : (K r' c).map (Prod.map (StableCurve.forget
            (markLabelEmbedding e).optionMap h') id) ((continuous_forget _ h').prodMap
              continuous_id) = K m (restrictMarks c) := by
        simp only [K, graph_snd_restrictMarks, ← TopologicalSpace.NonemptyCompacts.map_comp]
        -- Both maps send `(w, z, u)` to `(forget w, z)`, by the definitions of `π` and `Prod.map`.
        rfl
      simp only [hK]
      rw [show (K r' (mk x)).map _ _ = _ from hK ⟨mk x, hc⟩]
      exact ((hKc m).tendsto _).comp hR
    · rintro ⟨w, y⟩ hw ⟨w', y'⟩ hw' hww'
      simp only [Prod.map, Prod.mk.injEq, id] at hww'
      simp only [F, mem_preimage, Function.comp_apply, mem_singleton_iff, markedDomain_mk] at hw hw'
      rw [TreeCurve.injOn_forget_of_isStable_reindex _ x.isStable_markedDomain
        (mk_mem_restrictMarksSet_iff.1 hc).2 hw hw' hww'.1, hww'.2]
  simp only [Function.comp_apply, id, hG]
  rw [show (graph (mk x)).2 = _ from hG ⟨mk x, hc⟩]
  exact ((Continuous.nonemptyCompacts_map' (f := Prod.fst)
    (g := fun (q : _ × ((α : A) → α.val.2.E)) z ↦ (z.1, z.2, q.2)) continuous_fst
      (by fun_prop)).tendsto (K r' (mk x), v (restrictMarks ⟨mk x, hc⟩))).comp
        (hKl.prodMk_nhds ((hv.tendsto _).comp hR))

/-- **Extra marks can be followed: keeping only some of the extra marks is an open map** on the
open set of classes whose kept marks are stable and contain the marks of the data. In other words,
if `(x, P ⊔ Q)` is a marked thickened trajectory whose domain stays stable with only the marks
`P`, which contain the marks of the data, then every class near that of `(x, P)` is the class of
some `(y, P')` that carries marks `Q'` such that the class of `(y, P' ⊔ Q')` is near that of
`(x, P ⊔ Q)`.

Near the class of `(x, P ⊔ Q)`, the topology is that of the class with fewer marks and the point
of the marked domain (`isInducing_restrictMarks_markedDomain`). Forgetting marks on the spaces of
stable curves sends neighbourhoods of the point of the marked domain to neighbourhoods
(`StableCurve.image_forget_mem_nhds`). So the point of the marked domain of a nearby `(y, P')` is
obtained by forgetting marks from the point of a stable tree `C` near that of `(x, P ⊔ Q)`, and
the marks of `C` carried to the domain of `y` give `Q'`
(`MarkedThickenedTrajectory.exists_restrictMarks_eq`). These three steps are the hypotheses of
the criterion `IsOpenMap.of_isInducing_prodMk_of_exists_lift`. -/
theorem isOpenMap_restrictMarks :
    IsOpenMap (restrictMarks : restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h)
      (𝔰 := 𝔰) (A := A) e → _) := by
  -- Without three labels there is no class with fewer marks, and nothing to show.
  obtain h' | h' := le_or_gt 3 (Fintype.card (Fin 2 ⊕ Fin m))
  swap
  · intro U _
    convert isOpen_empty
    exact eq_empty_of_forall_notMem fun d _ ↦ absurd d.three_le_card (by omega)
  refine .of_isInducing_prodMk_of_exists_lift (p := StableCurve.forget (markLabelEmbedding e) h')
    (T := reindexStableLocus (markLabelEmbedding e)) isInducing_restrictMarks_markedDomain
    continuous_markedDomain (fun c s hs ↦ ?_) fun d w hwS hwd ↦ ?_
  · -- The point of the marked domain lies in the open set where the kept marks stay stable.
    obtain ⟨c, hc⟩ := c
    induction c using ind with | h x => ?_
    have hxS : markedDomain (mk x) ∈ reindexStableLocus (markLabelEmbedding e) := by
      rw [markedDomain_mk, TreeCurve.toModuli_mem_reindexStableLocus_iff]
      exact (mk_mem_restrictMarksSet_iff.1 hc).2
    rw [markedDomain_restrictMarks]
    exact image_forget_mem_nhds _ _ hxS (Filter.inter_mem hs
      ((isOpen_reindexStableLocus _).mem_nhds hxS))
  · -- The marks of a stable tree over the marked domain of `d` give back the forgotten marks.
    induction d using ind with | h y => ?_
    obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
    have h := (TreeCurve.toModuli_mem_reindexStableLocus_iff hC).1 hwS
    rw [TreeCurve.toModuli_reindex _ _ hC h, markedDomain_mk] at hwd
    obtain ⟨z, hpos, hz, hzy, hzC⟩ := MarkedThickenedTrajectory.exists_restrictMarks_eq y hC h hwd
    exact ⟨⟨mk z, mk_mem_restrictMarksSet hpos hz⟩, by simp only [restrictMarks_mk, hzy],
      by simp only [markedDomain_mk, hzC]⟩

/-! ### Merging two markings of one thickened trajectory -/

/-- **Two markings of one thickened trajectory merge into one.** Two classes `c` and `c'` of
marked thickened trajectories with `r'` and `s` extra marks and the same image in
`thickenedModuli` are the classes with fewer marks of one class `d` with some number `k` of extra
marks, kept along embeddings `e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover
`Fin k` (`MarkedThickenedTrajectory.exists_restrictMarks_eq_and_nonempty_iso`). -/
theorem exists_restrictMarks_eq_and_eq {s : ℕ} (c : markedThickenedModuli σ p q β h 𝔰 A r')
    (c' : markedThickenedModuli σ p q β h 𝔰 A s)
    (hc : thickenedModuli.forgetMarks r' c = thickenedModuli.forgetMarks s c') :
    ∃ (k : ℕ) (e : Fin r' ↪ Fin k) (e' : Fin s ↪ Fin k)
      (d : markedThickenedModuli σ p q β h 𝔰 A k)
      (hd : d ∈ restrictMarksSet e) (hd' : d ∈ restrictMarksSet e'),
      restrictMarks ⟨d, hd⟩ = c ∧ restrictMarks ⟨d, hd'⟩ = c' ∧
        ∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t := by
  induction c using ind with | h x => ?_
  induction c' using ind with | h x' => ?_
  rw [thickenedModuli.forgetMarks_mk, thickenedModuli.forgetMarks_mk,
    ObjectProperty.IsoClasses.mk_eq_mk_iff] at hc
  obtain ⟨f⟩ := hc
  obtain ⟨k, e, e', z, hpos, hz, hpos', hz', hzx, ⟨g⟩, he⟩ :=
    MarkedThickenedTrajectory.exists_restrictMarks_eq_and_nonempty_iso x x' (inv f)
  refine ⟨k, e, e', mk z, mk_mem_restrictMarksSet hpos hz, mk_mem_restrictMarksSet hpos' hz', ?_,
    ?_, he⟩
  · rw [restrictMarks_mk, hzx]
  · rw [restrictMarks_mk]
    exact (mk_eq_mk_of_hom g).symm

end markedThickenedModuli

end SymplecticGeometry.Floer

end
