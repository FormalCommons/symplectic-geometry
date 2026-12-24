/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.GromovTopology

/-!
# Keeping and adding extra marks on a marked thickened trajectory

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

## Main definitions

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.restrictMarks`: the marked thickened
  trajectory with only the extra marks `e i` kept.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso.restrictMarks`: the isomorphism of the
  marked thickened trajectories with fewer marks given by an isomorphism.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.extendMarks`: the marked thickened
  trajectory with the same thickened trajectory and more extra marks.

## Main results

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.graph_restrictMarks`: the graph of the
  marked thickened trajectory with fewer marks is the image of the graph under forgetting marks.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.restrictMarks_extendMarks`: keeping the old
  marks of the marked thickened trajectory with added marks gives it back.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.exists_restrictMarks_eq`: a marked
  thickened trajectory whose marked domain is a stable tree with some marks forgotten is the
  marked thickened trajectory with fewer marks of one whose marked domain is that tree.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the
  forgetting of some of the added marks where the remaining ones keep the domain stable, which
  this file gives for one marked thickened trajectory.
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
  ⟨⟨(f : x.Iso y).val.hom⟩, mem_isoSubgroupoid_arrows_iff.2 ⟨fun i ↦ by
    -- `dsimp only` turns the marks of the marked pre-trajectories into those of the marked
    -- thickened trajectories.
    dsimp only
    rw [marks_restrictMarks, marks_restrictMarks, Marking.point_reindex, Marking.point_reindex]
    exact (keepsExtraMarks f).apply_marking_point_inr (e i)⟩⟩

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

end MarkedThickenedTrajectory

end SymplecticGeometry.Floer

end
