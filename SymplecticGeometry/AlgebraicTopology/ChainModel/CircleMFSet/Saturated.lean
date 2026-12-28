/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Attach
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Representative
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.ChangeSpace
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.FilteredColimit
import SymplecticGeometry.Topology.Algebra.MulAction
import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.TotalSpaceOrbit
import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitSum
import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Contractible

/-!
# Saturated circle MF-sets

A circle MF-set `Y` (`SymplecticGeometry.CircleMFSet`) is **saturated**,
`SymplecticGeometry.CircleMFSet.IsSaturated Y`, when

* its space `Y.space`, Pardon's $(ES^1)_\mathcal Y$, is contractible;
* the cells of its MF-set of bases `Y.base` are collared
  (`SymplecticGeometry.MFSet.HasCollaredCells`);
* for every circle cell `X : CircleCell Y.space` whose base is collared, every morphism
  `b : boundary _ X ⟶ Y` from the circle MF-set of its proper faces
  (`SymplecticGeometry.CircleMFSet.boundary`) whose map of spaces is the identity extends over the
  circle MF-set of all its faces (`SymplecticGeometry.CircleMFSet.faces`): there is
  `f : faces _ X ⟶ Y` with `boundaryι _ X ≫ f = b`.

The last condition says that a circle cell over a collared base, into `Y.space`, whose proper faces
are circle cells of `Y` compatibly with the face identifications and shifts, is itself, up to a
shift, the circle cell of an index of `Y`. This is the form of the saturation of
`SymplecticGeometry.MFSet.IsSaturated` (`ChainModel/MFSet/Saturated.lean`), and of Pardon's
saturated $S^1$-MF-sets [Pardon2016, §8.7.1], with two differences from Pardon that `ERRATA.md`
records: the bases are the collared cells `PLCell` of this library, and the circle cells are
trivial circle bundles, the product of the base with the model circle `PLCell.circle`.

The total cells of a saturated circle MF-set, the cells of its MF-set `Y.toMFSet`, are then
collared (`SymplecticGeometry.CircleMFSet.IsSaturated.hasCollaredCells_toMFSet`): each is the
product of a collared base with the model circle, which is collared since it has a single stratum
(`SymplecticGeometry.PLCell.isCollared_circle`), and products of collared cells are collared
(`SymplecticGeometry.PLCell.IsCollared.prod`).

The extension property for a circle cell depends on it only up to isomorphism of circle cells,
through `SymplecticGeometry.CircleMFSet.facesMap` and `SymplecticGeometry.CircleMFSet.boundaryMap`,
so saturation can be tested on any family of circle cells that contains every circle cell with
collared base up to isomorphism. These two statements, and their proofs, follow
`SymplecticGeometry.MFSet.exists_extension_of_iso` and
`SymplecticGeometry.MFSet.isSaturated_iff_of_forall_nonempty_iso`.

Every circle MF-set `Y` in `CircleMFSet.{0}` whose bases are collared embeds, injectively on
indices, into a saturated one (`SymplecticGeometry.CircleMFSet.exists_saturated_embedding`). The
proof first changes the space of `Y` (`SymplecticGeometry.CircleMFSet.changeSpace`) along the map
`y ↦ vertex 0 (Sum.inl y)` into Tau Ceti's Milnor total space `TauCeti.MilnorTotalSpace` of
`Y.space ⊕ Circle`. That space is contractible since `Y.space ⊕ Circle` is nonempty
(`TauCeti.MilnorTotalSpace.instContractibleSpace`), and its orbit projection is a principal bundle
(`SymplecticGeometry.HasPrincipalOrbitBundle.sum_self`,
`SymplecticGeometry.exists_principalBundle_milnorTotalSpace`). Over this fixed space it then
attaches, stage after stage, a circle cell along every morphism into the current stage from the
boundary of a circle cell over a collared member of `SymplecticGeometry.PLCell.representative`
(`SymplecticGeometry.CircleMFSet.attachCells`), and takes the colimit of the stages
(`SymplecticGeometry.CircleMFSet.filteredColimit`). A morphism from the boundary of a cell into the
colimit factors through a stage (`SymplecticGeometry.CircleMFSet.exists_comp_ofSequenceι_eq`) and
extends over the faces in the next one, so the colimit is saturated by the criterion above, applied
to the circle cells over the members of `PLCell.representative`, which represent every circle cell
up to isomorphism (`SymplecticGeometry.CircleCell.exists_nonempty_iso_representative`). This
proof adapts that of `SymplecticGeometry.MFSet.exists_saturated_embedding` to circle MF-sets; the
change of space is the step of Pardon's construction [Pardon2016, §8.7] that the MF-sets do not
need. Each stage is carried with a homeomorphism of its space onto the Milnor total space, which is
the identity in fact, so that the cells attached at each stage are circle cells into that one
space.

## Main definitions

* `SymplecticGeometry.CircleMFSet.IsSaturated`: a circle MF-set is saturated.

## Main results

* `SymplecticGeometry.CircleMFSet.IsSaturated.contractibleSpace`,
  `SymplecticGeometry.CircleMFSet.IsSaturated.hasCollaredCells`,
  `SymplecticGeometry.CircleMFSet.IsSaturated.exists_extension`: the three conditions of
  saturation.
* `SymplecticGeometry.CircleCell.isCollared_total`,
  `SymplecticGeometry.CircleMFSet.hasCollaredCells_toMFSet`,
  `SymplecticGeometry.CircleMFSet.IsSaturated.hasCollaredCells_toMFSet`: the total cell of a circle
  cell with collared base is collared, so the total cells of a saturated circle MF-set are.
* `SymplecticGeometry.CircleMFSet.exists_extension_of_iso`,
  `SymplecticGeometry.CircleMFSet.isSaturated_iff_of_forall_nonempty_iso`: the extension property
  is invariant under isomorphism of circle cells, and saturation is tested on a family of circle
  cells that represents every circle cell with collared base up to isomorphism.
* `SymplecticGeometry.CircleCell.exists_nonempty_iso_representative`: every circle cell is
  isomorphic to one over a member of `PLCell.representative`.
* `SymplecticGeometry.CircleMFSet.exists_saturated_embedding`: every circle MF-set with collared
  bases embeds into a saturated one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1 (numbered as
  in arXiv:1309.2370v6) and the construction of §8.7
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

open OrderedTriangulation

universe v

/-! ### Collared total cells -/

namespace CircleCell

variable {E : Type v} [TopologicalSpace E]

/-- The total cell of a circle cell whose base is collared is collared: it is the product of the
base with the model circle, which is collared. -/
theorem isCollared_total {X : CircleCell E} (h : X.base.IsCollared) : X.total.IsCollared := by
  rw [total_def]
  exact h.prod PLCell.isCollared_circle

section Representative

variable {E : Type} [TopologicalSpace E] [MulAction Circle E]

/-- Every circle cell is isomorphic to a circle cell over a member of the family
`PLCell.representative`. -/
theorem exists_nonempty_iso_representative (X : CircleCell E) :
    ∃ (s : PLCell.Representative.{0}) (m : C(PLCell.representative s, E)),
      Nonempty (X ≅ ⟨PLCell.representative s, m⟩) := by
  obtain ⟨s, ⟨e⟩⟩ := PLCell.exists_nonempty_iso_representative X.base
  refine ⟨s, X.map.comp ⟨inv e.hom, map_continuous (ConcreteCategory.hom (inv e.hom))⟩,
    ⟨(Groupoid.isoEquivHom _ _).symm
      { baseIso := e.hom
        shift := fun _ => 0
        isPLMap_shift := isPLMap_const _ _ 0
        smul_map_baseIso := fun n => ?_ }⟩⟩
  rw [AddCircle.toCircle_zero, one_smul, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ]
  exact congrArg X.map (IsIso.hom_inv_id_apply e.hom n)

end Representative

end CircleCell

namespace CircleMFSet

variable {Y : CircleMFSet.{v}}

/-- If the cells of the MF-set of bases of a circle MF-set are collared, so are its total cells,
the cells of its MF-set `Y.toMFSet`. -/
theorem hasCollaredCells_toMFSet (h : Y.base.HasCollaredCells) : Y.toMFSet.HasCollaredCells :=
  MFSet.hasCollaredCells_iff.mpr fun i => by
    rw [toMFSet_cell]
    exact CircleCell.isCollared_total (h.isCollared_cell i)

/-! ### Saturation -/

/-- A circle MF-set `Y` is **saturated** when its space is contractible, the cells of its MF-set
of bases are collared, and for every circle cell `X` into `Y.space` with collared base, every
morphism `b` from the circle MF-set of the boundary of `X` to `Y` whose map of spaces is the
identity extends over the circle MF-set of the faces of `X`: there is a morphism `f` from the faces
whose restriction `boundaryι _ X ≫ f` to the boundary is `b`. -/
def IsSaturated (Y : CircleMFSet.{v}) : Prop :=
  ContractibleSpace Y.space ∧ Y.base.HasCollaredCells ∧
    ∀ X : CircleCell Y.space, X.base.IsCollared →
      ∀ b : boundary Y.exists_principalBundle X ⟶ Y,
        Hom.spaceMap b = ContinuousMap.id Y.space →
          ∃ f : faces Y.exists_principalBundle X ⟶ Y, boundaryι _ X ≫ f = b

theorem isSaturated_iff :
    Y.IsSaturated ↔ ContractibleSpace Y.space ∧ Y.base.HasCollaredCells ∧
      ∀ X : CircleCell Y.space, X.base.IsCollared →
        ∀ b : boundary Y.exists_principalBundle X ⟶ Y,
          Hom.spaceMap b = ContinuousMap.id Y.space →
            ∃ f : faces Y.exists_principalBundle X ⟶ Y, boundaryι _ X ≫ f = b :=
  Iff.rfl

/-- The space of a saturated circle MF-set is contractible. -/
theorem IsSaturated.contractibleSpace (hY : Y.IsSaturated) : ContractibleSpace Y.space :=
  hY.1

/-- The cells of the MF-set of bases of a saturated circle MF-set are collared. -/
theorem IsSaturated.hasCollaredCells (hY : Y.IsSaturated) : Y.base.HasCollaredCells :=
  hY.2.1

/-- In a saturated circle MF-set `Y`, a morphism to `Y` from the boundary of a circle cell with
collared base, whose map of spaces is the identity, extends over the faces of the circle cell. -/
theorem IsSaturated.exists_extension (hY : Y.IsSaturated) {X : CircleCell Y.space}
    (hX : X.base.IsCollared) (b : boundary Y.exists_principalBundle X ⟶ Y)
    (hb : Hom.spaceMap b = ContinuousMap.id Y.space) :
    ∃ f : faces Y.exists_principalBundle X ⟶ Y, boundaryι _ X ≫ f = b :=
  hY.2.2 X hX b hb

/-- The total cells of a saturated circle MF-set, the cells of its MF-set `Y.toMFSet`, are
collared. -/
theorem IsSaturated.hasCollaredCells_toMFSet (hY : Y.IsSaturated) : Y.toMFSet.HasCollaredCells :=
  CircleMFSet.hasCollaredCells_toMFSet hY.hasCollaredCells

/-- Extending morphisms from the boundary over the faces is invariant under isomorphism of circle
cells: if every morphism `boundary _ X' ⟶ Y` whose map of spaces is the identity extends over
`faces _ X'`, and `f : X ⟶ X'` is a morphism of circle cells, then every morphism
`boundary _ X ⟶ Y` whose map of spaces is the identity extends over `faces _ X`. The extension of
`b` is that of `boundaryMap _ (inv f) ≫ b`, composed with `facesMap _ f`. -/
theorem exists_extension_of_iso {X X' : CircleCell Y.space} (f : X ⟶ X')
    (h : ∀ b : boundary Y.exists_principalBundle X' ⟶ Y,
      Hom.spaceMap b = ContinuousMap.id Y.space →
        ∃ g : faces Y.exists_principalBundle X' ⟶ Y, boundaryι _ X' ≫ g = b)
    (b : boundary Y.exists_principalBundle X ⟶ Y)
    (hb : Hom.spaceMap b = ContinuousMap.id Y.space) :
    ∃ g : faces Y.exists_principalBundle X ⟶ Y, boundaryι _ X ≫ g = b := by
  obtain ⟨g, hg⟩ := h (boundaryMap _ (inv f) ≫ b) (by
    rw [comp_spaceMap, boundaryMap_spaceMap, hb]
    exact ContinuousMap.id_comp _)
  refine ⟨facesMap _ f ≫ g, ?_⟩
  simp [← boundaryMap_comp_boundaryι_assoc, hg]

/-- Saturation can be tested on a family of circle cells `R` that contains every circle cell with
collared base up to isomorphism: `Y` is saturated if and only if its space is contractible, the
cells of its MF-set of bases are collared, and every morphism `boundary _ (R s) ⟶ Y` whose map of
spaces is the identity extends over `faces _ (R s)` whenever the base of `R s` is collared. -/
theorem isSaturated_iff_of_forall_nonempty_iso {σ : Sort*} (R : σ → CircleCell Y.space)
    (hR : ∀ X : CircleCell Y.space, X.base.IsCollared → ∃ s, Nonempty (X ≅ R s)) :
    Y.IsSaturated ↔ ContractibleSpace Y.space ∧ Y.base.HasCollaredCells ∧
      ∀ s, (R s).base.IsCollared →
        ∀ b : boundary Y.exists_principalBundle (R s) ⟶ Y,
          Hom.spaceMap b = ContinuousMap.id Y.space →
            ∃ g : faces Y.exists_principalBundle (R s) ⟶ Y, boundaryι _ (R s) ≫ g = b := by
  refine ⟨fun hY => ⟨hY.1, hY.2.1, fun s hs b hb => hY.exists_extension hs b hb⟩,
    fun h => ⟨h.1, h.2.1, fun X hX b hb => ?_⟩⟩
  obtain ⟨s, ⟨e⟩⟩ := hR X hX
  exact exists_extension_of_iso e.hom
    (h.2.2 s (hX.of_iso (CircleCell.Hom.baseIso e.hom))) b hb

section Embedding

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  (hE : HasPrincipalOrbitBundle Circle E)

variable (E) in
/-- A stage of the construction: a circle MF-set with an equivariant homeomorphism of its space
onto `E`. -/
private abbrev Stage : Type 1 :=
  Σ W : CircleMFSet.{0}, {e : W.space ≃ₜ E //
    ∀ (g : Circle) (x : W.space), e.toContinuousMap (g • x) = g • e.toContinuousMap x}

/-- The members of the family `PLCell.representative` that are collared. -/
private abbrev CollaredRepresentative : Type :=
  {s : PLCell.Representative.{0} // (PLCell.representative s).IsCollared}

/-- The circle MF-set of a stage, with its space changed to `E`. -/
private abbrev Stage.toE (W : Stage E) : CircleMFSet.{0} :=
  W.fst.changeSpace W.snd.val.toContinuousMap W.snd.property hE

/-- The attaching data of a stage: a collared member of the representing family, a map from it
to `E`, and a morphism from the boundary of the circle cell they form to the stage, whose map of
spaces is the identity. -/
private abbrev Stage.Attaching (W : Stage E) : Type :=
  Σ s : CollaredRepresentative, Σ m : C(PLCell.representative s.val, E),
    {b : boundary hE ⟨PLCell.representative s.val, m⟩ ⟶ W.toE hE //
      Hom.spaceMap b = ContinuousMap.id E}

/-- The circle cell of an attaching datum. -/
private abbrev Stage.cell {W : Stage E} (a : W.Attaching hE) : CircleCell E :=
  ⟨PLCell.representative a.fst.val, a.snd.fst⟩

/-- The next stage: a circle cell attached along each attaching datum. -/
private abbrev Stage.next (W : Stage E) : Stage E :=
  ⟨attachCells (Y := W.toE hE) (X := Stage.cell hE) (fun a => a.snd.snd.val)
    (fun a => a.snd.snd.property), Homeomorph.refl E, fun _ _ => rfl⟩

/-- The morphism from a stage to the next. -/
private def Stage.toNext (W : Stage E) : W.fst ⟶ (W.next hE).fst :=
  W.fst.toChangeSpace W.snd.val.toContinuousMap W.snd.property hE ≫
    toAttachCells (Y := W.toE hE) (X := Stage.cell hE) (fun a => a.snd.snd.val)
      (fun a => a.snd.snd.property)

private theorem Stage.toNext_spaceMap (W : Stage E) :
    Hom.spaceMap (W.toNext hE) = W.snd.val.toContinuousMap := by
  rw [Stage.toNext, comp_spaceMap, toAttachCells_spaceMap, toChangeSpace_spaceMap]
  exact ContinuousMap.id_comp _

private theorem Stage.toNext_injective (W : Stage E) :
    Function.Injective (Hom.base (W.toNext hE)).map := by
  -- The morphism of bases of a composite is the composite of the morphisms of bases.
  exact (toAttachCells_injective _ _).comp (toChangeSpace_injective _ _ _ _)

/-- The stages are collared when the first one is: only collared cells are attached. -/
private theorem Stage.hasCollaredCells_next {W : Stage E} (hW : W.fst.base.HasCollaredCells) :
    (W.next hE).fst.base.HasCollaredCells :=
  hasCollaredCells_attachCells (Y := W.toE hE) (X := Stage.cell hE) (fun a => a.snd.snd.val)
    (fun a => a.snd.snd.property) hW fun a => a.fst.property

variable {Y : CircleMFSet.{0}} (v : C(Y.space, E))
  (hv : ∀ (g : Circle) (x : Y.space), v (g • x) = g • v x)

/-- The sequence of stages, starting at `Y` with its space changed along `v`. -/
private def stage : ℕ → Stage E
  | 0 => ⟨Y.changeSpace v hv hE, Homeomorph.refl E, fun _ _ => rfl⟩
  | n + 1 => (stage n).next hE

/-- The morphism from a stage to the next, with target `stage (n + 1)`. -/
private def stageMap (n : ℕ) : (stage hE v hv n).fst ⟶ (stage hE v hv (n + 1)).fst :=
  (stage hE v hv n).toNext hE

private theorem stageMap_injective (n : ℕ) :
    Function.Injective (Hom.base (stageMap hE v hv n)).map :=
  (stage hE v hv n).toNext_injective hE

private theorem hasCollaredCells_stage (hY : Y.base.HasCollaredCells) :
    ∀ n, (stage hE v hv n).fst.base.HasCollaredCells
  | 0 => hY
  | n + 1 => Stage.hasCollaredCells_next hE (hasCollaredCells_stage hY n)

/-- The cocone of spaces given by the homeomorphisms of the stages onto `E`. -/
private def stageCocone : SpaceCocone (Functor.ofSequence (stageMap hE v hv)) E :=
  SpaceCocone.ofSequence _ (fun n => (stage hE v hv n).snd.val.toContinuousMap)
    (fun n => (stage hE v hv n).snd.property) fun n x => by
      rw [stageMap, Stage.toNext_spaceMap]
      -- The homeomorphism of the stage `n + 1` is `Homeomorph.refl E`, by `Stage.next`.
      rfl

/-- The colimit of the stages. -/
private abbrev stageColimit : CircleMFSet.{0} :=
  filteredColimit (Functor.ofSequence (stageMap hE v hv)) (stageCocone hE v hv) hE

private theorem isSaturated_stageColimit [ContractibleSpace E] (hY : Y.base.HasCollaredCells) :
    (stageColimit hE v hv).IsSaturated := by
  refine (isSaturated_iff_of_forall_nonempty_iso
    (fun p : Σ s : PLCell.Representative.{0}, C(PLCell.representative s, E) =>
      (⟨PLCell.representative p.fst, p.snd⟩ : CircleCell E)) fun X _ => ?_).mpr
    ⟨‹ContractibleSpace E›, hasCollaredCells_filteredColimit_base _ _
      (hasCollaredCells_stage hE v hv hY), fun p hp b hb => ?_⟩
  · obtain ⟨s, m, h⟩ := X.exists_nonempty_iso_representative
    exact ⟨⟨s, m⟩, h⟩
  have : Finite (boundary hE (⟨PLCell.representative p.fst, p.snd⟩ : CircleCell E)).base.ι :=
    inferInstanceAs (Finite {s : (PLCell.representative p.fst).Idx // s ≠ ⊤})
  obtain ⟨n, g, hg, rfl⟩ := exists_comp_ofSequenceι_eq (stageMap hE v hv) (stageCocone hE v hv) hE
    (stageMap_injective hE v hv) (fun n => by
      rw [stageCocone, SpaceCocone.ofSequence_app]
      exact (stage hE v hv n).snd.val.injective) b
    (fun n => (stage hE v hv n).snd.val.symm.toContinuousMap) fun n x => by
      rw [hb, stageCocone, SpaceCocone.ofSequence_app]
      exact (stage hE v hv n).snd.val.apply_symm_apply x
  let W := stage hE v hv n
  let a : W.Attaching hE := ⟨⟨p.fst, hp⟩, p.snd,
    g ≫ W.fst.toChangeSpace W.snd.val.toContinuousMap W.snd.property hE,
    by
      rw [comp_spaceMap, hg, toChangeSpace_spaceMap]
      ext x
      exact W.snd.val.apply_symm_apply x⟩
  refine ⟨facesToAttachCells (Y := W.toE hE) (X := Stage.cell hE) (fun a => a.snd.snd.val)
    (fun a => a.snd.snd.property) a ≫
      ofSequenceι (stageMap hE v hv) (stageCocone hE v hv) hE (n + 1),
    ?_⟩
  -- The morphism from the stage `n` to the next is `toChangeSpace` followed by `toAttachCells`,
  -- by the definitions of `stageMap` and `Stage.toNext`.
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ofSequenceι (stageMap hE v hv)
    (stageCocone hE v hv) hE (n + 1)) (boundaryι_facesToAttachCells (Y := W.toE hE)
      (X := Stage.cell hE) (fun a => a.snd.snd.val) (fun a => a.snd.snd.property) a)).trans
    ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
      ((Category.assoc _ _ _).symm.trans
        (comp_ofSequenceι_succ (stageMap hE v hv) (stageCocone hE v hv) hE n))))))

include hE v hv in
/-- A circle MF-set whose bases have collared cells embeds into a saturated circle MF-set with
space `E`, given a continuous equivariant map `v` from its space to a contractible space `E`
with a principal orbit bundle. -/
private theorem exists_saturated_embedding_of_contractible [ContractibleSpace E]
    (hY : Y.base.HasCollaredCells) :
    ∃ (Z : CircleMFSet.{0}) (f : Y ⟶ Z), Function.Injective (Hom.base f).map ∧ Z.IsSaturated :=
  ⟨stageColimit hE v hv,
    Y.toChangeSpace v hv hE ≫ ofSequenceι (stageMap hE v hv) (stageCocone hE v hv) hE 0,
    (ofSequenceι_map_injective _ _ hE (stageMap_injective hE v hv) 0).comp
      (Y.toChangeSpace_injective v hv hE),
    isSaturated_stageColimit hE v hv hY⟩

end Embedding

/-- Every circle MF-set `Y` whose bases have collared cells embeds into a saturated circle MF-set:
there is a morphism `Y ⟶ Z`, injective on indices, into a saturated circle MF-set `Z`. The space of
`Z` is the Milnor total space of `Y.space ⊕ Circle`, and the map of spaces of the morphism is
`y ↦ vertex 0 (Sum.inl y)`. This is the embedding of Pardon's construction [Pardon2016, §8.7], for
the circle cells and the saturation `SymplecticGeometry.CircleMFSet.IsSaturated` of this library,
which are not Pardon's (`ERRATA.md`). It is stated for circle MF-sets whose spaces are in `Type`,
where the Milnor total space of `Y.space ⊕ Circle` lies with the cells attached to it. The
hypothesis on the bases is needed, since the bases
of a saturated circle MF-set are collared. -/
theorem exists_saturated_embedding (Y : CircleMFSet.{0}) (hY : Y.base.HasCollaredCells) :
    ∃ (Z : CircleMFSet.{0}) (f : Y ⟶ Z), Function.Injective (Hom.base f).map ∧ Z.IsSaturated :=
  exists_saturated_embedding_of_contractible
    (E := MilnorTotalSpace (Y.space ⊕ Circle))
    (hasPrincipalOrbitBundle_def.mpr (exists_principalBundle_milnorTotalSpace
      (hasPrincipalOrbitBundle_def.mp Y.exists_principalBundle.sum_self)))
    ⟨fun y => MilnorTotalSpace.vertex 0 (Sum.inl y),
      (MilnorTotalSpace.continuous_vertex 0).comp continuous_inl⟩
    (fun g y => by
      simp only [ContinuousMap.coe_mk, MilnorTotalSpace.smul_vertex_eq_vertex_smul, Sum.smul_inl])
    hY

end CircleMFSet

end SymplecticGeometry

end
