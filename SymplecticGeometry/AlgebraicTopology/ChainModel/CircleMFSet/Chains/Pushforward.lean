/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Pushforward
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward

/-!
# Equivariant chains of a circle MF-set: functoriality in morphisms of circle MF-sets

This file continues `SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic`,
where the equivariant chains of a circle MF-set `Y` on a space `X` with an action of `Circle` are
defined as the chains of the family of equivariant maps
`SymplecticGeometry.CircleMFSet.equivariantFamily` over the MF-set of bases.

The equivariant chains are functorial in morphisms of circle MF-sets [Pardon2016, §8.7]. A
morphism `f : Y ⟶ Z` sends an equivariant map `σ` over an index `i` to the equivariant map over
`(Hom.base f).map i` that is `σ` read on the total cell of that index through the inverse of the
isomorphism of total cells `CircleCell.Hom.totalIso (Hom.cellHom f i)`, followed by the map of
spaces of `f` on the second component
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward`). That isomorphism commutes with
the translations of the circle factor, and with the equivariant maps after the map of spaces
(`CircleCell.Hom.totalMap_totalIso_apply`), so this is again an equivariant map.

Since the morphism of MF-sets of total cells `SymplecticGeometry.CircleMFSet.Hom.toMFSet f` is
compatible with the face identifications, this image commutes with the restrictions to the faces
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.cast_pushforward_faceAt`). So it is a
morphism of families over the morphism of MF-sets of bases `Hom.base f`
(`SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver`), and the maps of equivariant chains
induced by `f`, over `ℤ` and over a commutative ring `R`, are the maps of chains of this
morphism of families
(`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Pushforward`). Their
commutation with the differential and their functoriality are the generic statements of that file:
the morphisms of families over `𝟙 Y` and over `f ≫ f'` are the identity and the composite
(`SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver_id`,
`SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver_comp`).

This follows the construction of the pushforward of chains of MF-sets in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward`, from the morphism of
families `SymplecticGeometry.MFSet.cellMapFamilyHomOver`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward`: the image of an equivariant
  map under a morphism of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver`: the morphism of families of
  equivariant maps over the morphism of bases of a morphism of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward`: the image of a generator of the
  family of equivariant maps under a morphism of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.intChainsPushforward`,
  `SymplecticGeometry.CircleMFSet.intChainComplexPushforward`,
  `SymplecticGeometry.CircleMFSet.chainsPushforward`: the maps of equivariant chains over `ℤ` and
  over `R` induced by a morphism of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.chainsPushforwardFunctor`: the equivariant chains over `R` as a
  functor of the circle MF-set.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.cast_pushforward_faceAt`: the image of an
  equivariant map commutes with the restrictions to the faces.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver_id`,
  `SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver_comp`: the morphisms of families over
  the identity and over a composite.
* `SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_pushforward_idxIso`,
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.face_pushforward_idxIso`: the faces of the
  image of a generator are the images of its faces.
* `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsPushforward`: the maps of
  equivariant chains induced by a morphism of circle MF-sets commute with the differential.
* `SymplecticGeometry.CircleMFSet.chainsPushforward_f_chainsLof`,
  `SymplecticGeometry.CircleMFSet.baseChange_intChainsPushforward_chainsLof`,
  `SymplecticGeometry.CircleMFSet.chainsPushforward_id`,
  `SymplecticGeometry.CircleMFSet.chainsPushforward_comp`: the map of equivariant chains over `R`
  on the summand of a generator, and its functoriality.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe v w

namespace CircleMFSet

variable {Y Z W : CircleMFSet.{v}} {X : Type w} [TopologicalSpace X] [MulAction Circle X]

namespace EquivariantCellMap

/-- The **image of an equivariant map** `σ` over the index `i` under a morphism of circle MF-sets
`f : Y ⟶ Z`: the equivariant map over `(Hom.base f).map i` that is `σ`, read on the total cell of
that index through the inverse of the isomorphism of total cells
`CircleCell.Hom.totalIso (Hom.cellHom f i)`, followed by the map of spaces of `f` on the second
component. -/
def pushforward (f : Y ⟶ Z) {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) :
    Z.EquivariantCellMap X ((Hom.base f).map i) where
  map := ((ContinuousMap.id X).prodMap (Hom.spaceMap f)).comp (σ.map.comp
    (ContinuousMap.ofClass (ConcreteCategory.hom
      (inv (CircleCell.Hom.totalIso (Hom.cellHom f i))))))
  map_add p a b := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
      CircleCell.Hom.inv_totalIso, CircleCell.Hom.totalIso_apply]
    rw [← add_assoc, σ.map_add]
    exact Prod.ext rfl (Hom.spaceMap_smul f _ _)
  snd_map p := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
      ContinuousMap.prodMap_apply, Prod.map_snd]
    rw [σ.snd_map, ← CircleCell.totalMap_postcomp_apply _ (Hom.spaceMap_smul f),
      ← CircleCell.Hom.totalMap_totalIso_apply (Hom.cellHom f i), IsIso.inv_hom_id_apply]

/-- The map of the image of an equivariant map `σ` under `f` is the map of `σ` after the inverse
of the isomorphism of total cells of `f` at its index, followed by the map of spaces of `f` on the
second component. -/
@[simp]
theorem pushforward_map_apply (f : Y ⟶ Z) {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (p : (Z.circleCell ((Hom.base f).map i)).total) :
    (σ.pushforward f).map p =
      Prod.map id (Hom.spaceMap f) (σ.map (inv (CircleCell.Hom.totalIso (Hom.cellHom f i)) p)) :=
  (rfl)

/-- The map of the image of an equivariant map `σ` under `f` at a point `(n, u)`: with `m` the
image of `n` under the inverse of the isomorphism of base cells of `f`, it is the map of `σ` at
`(m, 0)`, moved by `u` minus the shift of `f` at `m`, followed by the map of spaces of `f` on the
second component. -/
theorem pushforward_map_mk (f : Y ⟶ Z) {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (n : Z.base.cell ((Hom.base f).map i)) (u : AddCircle (1 : ℝ)) :
    (σ.pushforward f).map ((n, u) : (Z.circleCell ((Hom.base f).map i)).total) =
      Prod.map id (Hom.spaceMap f)
        ((u - Hom.shift f i (inv ((Hom.base f).iso i) n)).toCircle •
          σ.map ((inv ((Hom.base f).iso i) n, (0 : AddCircle (1 : ℝ))) :
            (Y.circleCell i).total)) := by
  rw [pushforward_map_apply, CircleCell.Hom.inv_totalIso, CircleCell.Hom.totalIso_apply,
    CircleCell.inv_baseIso, CircleCell.inv_shift_apply, Hom.cellHom_baseIso, Hom.cellHom_shift,
    ← σ.map_add, zero_add, sub_eq_neg_add]

/-- The image of an equivariant map under the identity of a circle MF-set is the map. -/
@[simp]
theorem pushforward_id {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) :
    σ.pushforward (𝟙 Y) = σ := by
  -- The isomorphism of total cells of `𝟙 Y` at `i` is the identity on points.
  have hT (q : ((Y.circleCell i).postcomp (Hom.spaceMap (𝟙 Y))).total) :
      CircleCell.Hom.totalIso (Hom.cellHom (𝟙 Y) i) q = q := by
    rw [Hom.totalIso_cellHom_apply, id_shift_apply, zero_add]
    exact Prod.ext (CategoryTheory.id_apply q.1) rfl
  refine EquivariantCellMap.ext fun p => ?_
  rw [pushforward_map_apply, ← hT (inv (CircleCell.Hom.totalIso (Hom.cellHom (𝟙 Y) i)) p),
    IsIso.inv_hom_id_apply, id_spaceMap, ContinuousMap.coe_id, Prod.map_id, id_eq]
  -- The index `(Hom.base (𝟙 Y)).map i` of `p` is `i` by definition.
  rfl

/-- The image under `f'` of the image under `f` of an equivariant map is its image under the
composite `f ≫ f'`. -/
@[simp]
theorem pushforward_pushforward (f : Y ⟶ Z) (f' : Z ⟶ W) {i : Y.base.ι}
    (σ : Y.EquivariantCellMap X i) :
    (σ.pushforward f).pushforward f' = σ.pushforward (f ≫ f') := by
  -- The isomorphism of total cells of `f ≫ f'` at `i` is the composite of those of `f` and `f'`,
  -- on points.
  have hT (q : (Y.circleCell i).total) :
      CircleCell.Hom.totalIso (Hom.cellHom f' ((Hom.base f).map i))
          (CircleCell.Hom.totalIso (Hom.cellHom f i) q) =
        CircleCell.Hom.totalIso (Hom.cellHom (f ≫ f') i) q := by
    rw [Hom.totalIso_cellHom_apply, Hom.totalIso_cellHom_apply, Hom.totalIso_cellHom_apply,
      comp_shift_apply]
    exact Prod.ext (MFSet.comp_iso_apply (Hom.base f) (Hom.base f') i q.1).symm
      (by dsimp only; abel)
  have hinv (q : (W.circleCell ((Hom.base f').map ((Hom.base f).map i))).total) :
      inv (CircleCell.Hom.totalIso (Hom.cellHom (f ≫ f') i)) q =
        inv (CircleCell.Hom.totalIso (Hom.cellHom f i))
          (inv (CircleCell.Hom.totalIso (Hom.cellHom f' ((Hom.base f).map i))) q) := by
    refine Eq.trans ?_
      (IsIso.hom_inv_id_apply (CircleCell.Hom.totalIso (Hom.cellHom (f ≫ f') i)) _)
    rw [← hT, IsIso.inv_hom_id_apply, IsIso.inv_hom_id_apply]
  refine EquivariantCellMap.ext fun p => ?_
  rw [pushforward_map_apply, pushforward_map_apply]
  -- Both sides are the map of `σ` after the inverses of the isomorphisms of total cells, by
  -- definition of `EquivariantCellMap.pushforward`; the index of the right side is
  -- `(Hom.base (f ≫ f')).map i`, which `rw` does not match with that of `p`.
  exact congrArg (fun q => Prod.map id (Hom.spaceMap (f ≫ f')) (σ.map q)) (hinv p).symm

/-- The image under `f` of the restriction of an equivariant map `σ` to the face at `s`, and the
restriction of the image of `σ` to the face at the image of `s` under the isomorphism of base
cells of `f`, have the same map, through the cast of base cells along `MFSet.Hom.map_faceIdx`. -/
theorem pushforward_faceAt_map_apply (f : Y ⟶ Z) {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (s : (Y.base.cell i).Idx)
    (p : (Z.circleCell ((Hom.base f).map (Y.base.faceIdx i s))).total) :
    ((σ.faceAt s).pushforward f).map p =
      ((σ.pushforward f).faceAt (((Hom.base f).iso i).idxIso s)).map
        ((ConcreteCategory.hom (eqToHom (congrArg Z.base.cell ((Hom.base f).map_faceIdx i s)))
          p.1, p.2) : (Z.circleCell _).total) := by
  -- The face of a cell at a stratum, read through a cast of cells, depends only on the stratum.
  have hface {M : MFSet} {j k : M.ι} {t t' : (M.cell j).Idx} (ht : t = t')
      (hk : k = M.faceIdx j t) (hk' : k = M.faceIdx j t') (x : M.cell k) :
      (inv (M.faceIso j t) (eqToHom (congrArg M.cell hk) x)).val =
        (inv (M.faceIso j t') (eqToHom (congrArg M.cell hk') x)).val := by
    subst ht; rfl
  -- The stratum `(s, ⊤)` of the total cell of `i`, and its image under `Hom.toMFSet f`.
  let S : (Y.circleCell i).total.Idx := ((s, ⊤) : _ × PLCell.circle.Idx)
  have hS : ((Hom.toMFSet f).iso i).idxIso S =
      ((((Hom.base f).iso i).idxIso s, ⊤) : _ × PLCell.circle.Idx) :=
    Prod.ext (Hom.totalIso_cellHom_idxIso_apply_fst f i S) (Subsingleton.elim _ _)
  -- The compatibility with the face at `S` of the morphism of families of maps on the cells over
  -- `Hom.toMFSet f`.
  have h := (MFSet.cast_continuousMap_eq_iff ((Hom.toMFSet f).map_faceIdx i S) _ _).mp
    ((MFSet.cellMapFamilyHomOver (X × Y.space) (Hom.toMFSet f)).app_res i S σ.map) p
  rw [MFSet.cellMapFamilyHomOver_app_apply, MFSet.cellMapFamily_res_apply] at h
  rw [pushforward_map_apply, faceAt_map_apply, faceAt_map_apply, pushforward_map_apply]
  refine congrArg (Prod.map id (Hom.spaceMap f)) (h.trans ?_)
  rw [MFSet.cellMapFamily_res_apply, MFSet.cellMapFamilyHomOver_app_apply,
    hface hS ((Hom.toMFSet f).map_faceIdx i S) ((Hom.base f).map_faceIdx i s),
    ← Z.base.eqToHom_cell_prod_circle_apply ((Hom.base f).map_faceIdx i s)]
  -- Both sides are the map of `σ` at the same point: the cells, isomorphisms and faces of
  -- `Hom.toMFSet f` are those of the total cells of `f` by definition.
  rfl

/-- The image of an equivariant map under a morphism of circle MF-sets `f` commutes with the
restrictions to the faces: the image of the restriction of `σ` to the face at `s`, cast along
`MFSet.Hom.map_faceIdx`, is the restriction of the image of `σ` to the face at the image of `s`
under the isomorphism of base cells of `f`. -/
theorem cast_pushforward_faceAt (f : Y ⟶ Z) {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (s : (Y.base.cell i).Idx) :
    cast (congrArg (Z.EquivariantCellMap X) ((Hom.base f).map_faceIdx i s))
        ((σ.faceAt s).pushforward f) =
      (σ.pushforward f).faceAt (((Hom.base f).iso i).idxIso s) :=
  (cast_eq_iff ((Hom.base f).map_faceIdx i s) _ _).mpr (pushforward_faceAt_map_apply f σ s)

end EquivariantCellMap

variable (X) in
/-- The **morphism of families of equivariant maps over a morphism of circle MF-sets**
`f : Y ⟶ Z`, over the morphism of MF-sets of bases `Hom.base f`: at an index, the image of an
equivariant map under `f` (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward`). It
commutes with the restrictions to the faces by
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.cast_pushforward_faceAt`. -/
@[expose]
def equivariantFamilyHomOver (f : Y ⟶ Z) :
    (Y.equivariantFamily X).HomOver (Hom.base f) (Z.equivariantFamily X) where
  app _ σ := EquivariantCellMap.pushforward f σ
  app_res _ t σ := EquivariantCellMap.cast_pushforward_faceAt f σ t

/-- The morphism of families of equivariant maps over `f` sends an equivariant map to its image
under `f`. -/
@[simp]
theorem equivariantFamilyHomOver_app (f : Y ⟶ Z) (i : Y.base.ι)
    (σ : (Y.equivariantFamily X).obj i) :
    (equivariantFamilyHomOver X f).app i σ = EquivariantCellMap.pushforward (X := X) f σ :=
  (rfl)

variable (Y X) in
/-- The morphism of families of equivariant maps over the identity of a circle MF-set is the
identity over `𝟙 Y.base`. -/
@[simp]
theorem equivariantFamilyHomOver_id :
    equivariantFamilyHomOver X (𝟙 Y) = MFSet.Family.HomOver.id (Y.equivariantFamily X) :=
  MFSet.Family.HomOver.ext fun i σ => by
    rw [equivariantFamilyHomOver_app, MFSet.Family.HomOver.id_app]
    exact EquivariantCellMap.pushforward_id (X := X) σ

variable (X) in
/-- The morphism of families of equivariant maps over a composite `f ≫ f'` is the composite of
those over `f` and over `f'`. -/
@[simp]
theorem equivariantFamilyHomOver_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    equivariantFamilyHomOver X (f ≫ f') =
      (equivariantFamilyHomOver X f).comp (equivariantFamilyHomOver X f') :=
  MFSet.Family.HomOver.ext fun i σ =>
    (EquivariantCellMap.pushforward_pushforward (X := X) f f' σ).symm.trans
      (MFSet.Family.HomOver.comp_app (equivariantFamilyHomOver X f)
        (equivariantFamilyHomOver X f') i σ).symm

namespace EquivariantFamily

/-- The **image of a generator** of the family of equivariant maps under a morphism of circle
MF-sets `f : Y ⟶ Z`: the generator of the same degree with index `(Hom.base f).map g.idx` and the
image of its element under `f`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward`). It is the image of the
generator under the morphism of families
`SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver` over `Hom.base f`.

It is `implicit_reducible`, as `SymplecticGeometry.MFSet.CellMapFamily.pushforward`, so that the
summand of the image is seen as the orientation module of the base cell of `(Hom.base f).map g.idx`.
-/
@[expose, implicit_reducible]
def pushforward {n : ℕ} (f : Y ⟶ Z) (g : (Y.equivariantFamily X).Generator n) :
    (Z.equivariantFamily X).Generator n :=
  g.pushforward (equivariantFamilyHomOver X f)

/-- `SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward` unfolded: the image of a
generator under the morphism of families over `Hom.base f`. -/
theorem pushforward_def {n : ℕ} (f : Y ⟶ Z) (g : (Y.equivariantFamily X).Generator n) :
    pushforward f g = g.pushforward (equivariantFamilyHomOver X f) :=
  (rfl)

/-- The image of a generator under the morphism of families of equivariant maps over `Hom.base f`
is `SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward f`, the form that `simp`
keeps. -/
@[simp]
theorem _root_.SymplecticGeometry.MFSet.Family.Generator.pushforward_equivariantFamilyHomOver
    {n : ℕ} (f : Y ⟶ Z) (g : (Y.equivariantFamily X).Generator n) :
    g.pushforward (equivariantFamilyHomOver X f) = pushforward f g :=
  (rfl)

/-- The index of the image of a generator under `f` is the image of its index. -/
@[simp]
theorem pushforward_idx {n : ℕ} (f : Y ⟶ Z) (g : (Y.equivariantFamily X).Generator n) :
    (pushforward f g).idx = (Hom.base f).map g.idx :=
  (rfl)

/-- The element of the image of a generator under `f` is the image of its element. -/
@[simp]
theorem pushforward_val {n : ℕ} (f : Y ⟶ Z) (g : (Y.equivariantFamily X).Generator n) :
    (pushforward f g).val = EquivariantCellMap.pushforward (X := X) f g.val :=
  (rfl)

/-- The map of the image of a generator `g` under `f` is the map of `g` after the inverse of the
isomorphism of total cells of `f` at its index, followed by the map of spaces of `f` on the second
component. It is a `simp` lemma that fires before `pushforward_val` rewrites the element, since
after that rewrite the index of the map is no longer `(Hom.base f).map g.idx` syntactically. -/
@[simp↓]
theorem pushforward_val_map_apply {n : ℕ} (f : Y ⟶ Z) (g : (Y.equivariantFamily X).Generator n)
    (p : (Z.circleCell ((Hom.base f).map g.idx)).total) :
    EquivariantCellMap.map (X := X) (pushforward f g).val p =
      Prod.map id (Hom.spaceMap f) (EquivariantCellMap.map (X := X) g.val
        (inv (CircleCell.Hom.totalIso (Hom.cellHom f g.idx)) p)) :=
  EquivariantCellMap.pushforward_map_apply f g.val p

/-- The map of the image of a generator `g` under `f`, at the image of a point `y` under the
isomorphism of total cells of `f` at the index of `g`, is the map of `g` at `y` followed by the map
of spaces of `f` on the second component. -/
theorem pushforward_val_map_totalIso_apply {n : ℕ} (f : Y ⟶ Z)
    (g : (Y.equivariantFamily X).Generator n) (y : (Y.circleCell g.idx).total) :
    EquivariantCellMap.map (X := X) (pushforward f g).val
        (CircleCell.Hom.totalIso (Hom.cellHom f g.idx) y) =
      Prod.map id (Hom.spaceMap f) (EquivariantCellMap.map (X := X) g.val y) :=
  (pushforward_val_map_apply f g _).trans
    (congrArg (fun z => Prod.map id (Hom.spaceMap f) (EquivariantCellMap.map (X := X) g.val z))
      (IsIso.hom_inv_id_apply _ y))

/-- The image of a generator under the identity of a circle MF-set is the generator. -/
@[simp]
theorem pushforward_id {n : ℕ} (g : (Y.equivariantFamily X).Generator n) :
    pushforward (𝟙 Y) g = g := by
  rw [pushforward_def, equivariantFamilyHomOver_id]
  -- `Hom.base (𝟙 Y)` is `𝟙 Y.base` by definition, which `rw` does not see.
  exact MFSet.Family.Generator.pushforward_id g

/-- The image under `f'` of the image under `f` of a generator is its image under the composite
`f ≫ f'`. -/
@[simp]
theorem pushforward_pushforward {n : ℕ} (f : Y ⟶ Z) (f' : Z ⟶ W)
    (g : (Y.equivariantFamily X).Generator n) :
    pushforward f' (pushforward f g) = pushforward (f ≫ f') g := by
  rw [pushforward_def, pushforward_def, pushforward_def,
    MFSet.Family.Generator.pushforward_pushforward, equivariantFamilyHomOver_comp]
  -- `Hom.base (f ≫ f')` is `Hom.base f ≫ Hom.base f'` by definition, which `rw` does not see.
  rfl

/-- The face of the image of a generator `g` under a morphism of circle MF-sets `f`, at the image
`((Hom.base f).iso g.idx).idxIso t` of a stratum `t` of the base cell of `g.idx`, is the image
under `f` of the face of `g` at `t`. -/
@[simp]
theorem faceAt_pushforward_idxIso {m n : ℕ} (f : Y ⟶ Z) (g : (Y.equivariantFamily X).Generator m)
    (t : (Y.base.cell g.idx).Idx)
    (ht' : (Z.base.cell ((Hom.base f).map g.idx)).dim (((Hom.base f).iso g.idx).idxIso t) = n) :
    (pushforward f g).faceAt (((Hom.base f).iso g.idx).idxIso t) ht' =
      pushforward f (g.faceAt t (by rwa [PLCell.Iso.dim_idxIso] at ht')) :=
  MFSet.Family.Generator.faceAt_pushforward_idxIso _ g t ht'

/-- The face of the image of a generator `g` under a morphism of circle MF-sets `f`, at the image
`((Hom.base f).iso g.idx).idxIso s` of a stratum `s` of codimension one of the base cell of
`g.idx`, is the image under `f` of the face of `g` at `s`. -/
@[simp]
theorem face_pushforward_idxIso {n : ℕ} (f : Y ⟶ Z)
    (g : (Y.equivariantFamily X).Generator (n + 1)) (s : (Y.base.cell g.idx).Idx)
    (hs' : (Z.base.cell ((Hom.base f).map g.idx)).dim ⊤ =
      (Z.base.cell ((Hom.base f).map g.idx)).dim (((Hom.base f).iso g.idx).idxIso s) + 1) :
    (pushforward f g).face (((Hom.base f).iso g.idx).idxIso s) hs' =
      pushforward f (g.face s (by
        rwa [← ((Hom.base f).iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso,
          PLCell.Iso.dim_idxIso] at hs')) :=
  MFSet.Family.Generator.face_pushforward_idxIso _ g s hs'

end EquivariantFamily

/-- The map of equivariant chains over `ℤ` of degree `n` induced by a morphism of circle MF-sets
`f : Y ⟶ Z`: the map of chains of the morphism of families
`SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver` over `Hom.base f`. It sends the summand
of a generator `g` to the summand of its image under `f`, through the transport of orientations
`PLCell.Iso.orientationEquiv` along the isomorphism of base cells `(Hom.base f).iso g.idx`. -/
def intChainsPushforward (f : Y ⟶ Z) (n : ℕ) :
    (Y.equivariantFamily X).intChains n →ₗ[ℤ] (Z.equivariantFamily X).intChains n :=
  MFSet.Family.intChainsPushforward (equivariantFamilyHomOver X f) n

/-- `SymplecticGeometry.CircleMFSet.intChainsPushforward` unfolded. -/
theorem intChainsPushforward_def (f : Y ⟶ Z) (n : ℕ) :
    intChainsPushforward (X := X) f n =
      MFSet.Family.intChainsPushforward (equivariantFamilyHomOver X f) n :=
  (rfl)

/-- The map of chains of the morphism of families of equivariant maps over `Hom.base f` is
`SymplecticGeometry.CircleMFSet.intChainsPushforward f`, the form that `simp` keeps. -/
@[simp]
theorem _root_.SymplecticGeometry.MFSet.Family.intChainsPushforward_equivariantFamilyHomOver
    (f : Y ⟶ Z) (n : ℕ) :
    MFSet.Family.intChainsPushforward (equivariantFamilyHomOver X f) n =
      intChainsPushforward f n :=
  (rfl)

/-- The map of equivariant chains induced by a morphism of circle MF-sets `f` sends the summand
of a generator to the summand of its image under `f`, through the transport of orientations along
the isomorphism of base cells of `f`. -/
@[simp]
theorem intChainsPushforward_intChainsLof (f : Y ⟶ Z) {n : ℕ}
    (g : (Y.equivariantFamily X).Generator n)
    (z : (Y.base.cell g.idx).orientation ⊤) :
    intChainsPushforward f n ((Y.equivariantFamily X).intChainsLof g z) =
      (Z.equivariantFamily X).intChainsLof (EquivariantFamily.pushforward f g)
        (PLCell.Iso.orientationEquiv ((Hom.base f).iso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  rw [intChainsPushforward_def]
  -- `EquivariantFamily.pushforward f g` is `g.pushforward (equivariantFamilyHomOver X f)`
  -- (`EquivariantFamily.pushforward_def`); the type of the summand depends on the generator, so
  -- the equation cannot be rewritten with.
  exact MFSet.Family.intChainsPushforward_intChainsLof _ g z

variable (Y X) in
/-- The map of equivariant chains induced by the identity of a circle MF-set is the identity. -/
@[simp]
theorem intChainsPushforward_id (n : ℕ) :
    intChainsPushforward (X := X) (𝟙 Y) n = LinearMap.id := by
  rw [intChainsPushforward_def, equivariantFamilyHomOver_id]
  -- `Hom.base (𝟙 Y)` is `𝟙 Y.base` by definition, which `rw` does not see.
  exact MFSet.Family.intChainsPushforward_id _ n

/-- The map of equivariant chains induced by a composite of morphisms of circle MF-sets is the
composite of the maps of equivariant chains. -/
theorem intChainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) (n : ℕ) :
    intChainsPushforward (X := X) (f ≫ f') n =
      intChainsPushforward f' n ∘ₗ intChainsPushforward f n := by
  rw [intChainsPushforward_def, equivariantFamilyHomOver_comp]
  -- `Hom.base (f ≫ f')` is `Hom.base f ≫ Hom.base f'` by definition, which `rw` does not see.
  exact MFSet.Family.intChainsPushforward_comp _ _ n

/-- The maps of equivariant chains induced by a morphism of circle MF-sets commute with the
differential: the case of
`SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsPushforward` for the morphism of
families over `Hom.base f`. -/
theorem intDifferential_comp_intChainsPushforward (f : Y ⟶ Z) (n : ℕ) :
    (Z.equivariantFamily X).intDifferential n ∘ₗ intChainsPushforward f (n + 1) =
      intChainsPushforward f n ∘ₗ (Y.equivariantFamily X).intDifferential n := by
  rw [intChainsPushforward_def, intChainsPushforward_def,
    MFSet.Family.intDifferential_comp_intChainsPushforward]

section Complex

variable (X) in
/-- The map of complexes of equivariant chains over `ℤ` induced by a morphism of circle MF-sets
`f : Y ⟶ Z`: the map of complexes of the morphism of families
`SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver` over `Hom.base f`. -/
def intChainComplexPushforward (f : Y ⟶ Z) :
    (Y.equivariantFamily X).intChainComplex ⟶ (Z.equivariantFamily X).intChainComplex :=
  MFSet.Family.intChainComplexPushforward (equivariantFamilyHomOver X f)

variable (X) in
/-- `SymplecticGeometry.CircleMFSet.intChainComplexPushforward` unfolded. -/
theorem intChainComplexPushforward_def (f : Y ⟶ Z) :
    intChainComplexPushforward X f =
      MFSet.Family.intChainComplexPushforward (equivariantFamilyHomOver X f) :=
  (rfl)

/-- The map of complexes of the morphism of families of equivariant maps over `Hom.base f` is
`SymplecticGeometry.CircleMFSet.intChainComplexPushforward X f`, the form that `simp` keeps. -/
@[simp]
theorem _root_.SymplecticGeometry.MFSet.Family.intChainComplexPushforward_equivariantFamilyHomOver
    (f : Y ⟶ Z) :
    MFSet.Family.intChainComplexPushforward (equivariantFamilyHomOver X f) =
      intChainComplexPushforward X f :=
  (rfl)

/-- The map of complexes of equivariant chains over `ℤ` induced by `f` is, in degree `n`,
`SymplecticGeometry.CircleMFSet.intChainsPushforward`. -/
@[simp]
theorem intChainComplexPushforward_f (f : Y ⟶ Z) (n : ℕ) :
    (intChainComplexPushforward X f).f n = ModuleCat.ofHom (intChainsPushforward f n) := by
  rw [intChainComplexPushforward_def, MFSet.Family.intChainComplexPushforward_f,
    MFSet.Family.intChainsPushforward_equivariantFamilyHomOver]

variable (Y X) in
/-- The map of complexes of equivariant chains over `ℤ` induced by the identity of a circle
MF-set is the identity. -/
@[simp]
theorem intChainComplexPushforward_id : intChainComplexPushforward X (𝟙 Y) = 𝟙 _ := by
  rw [intChainComplexPushforward_def, equivariantFamilyHomOver_id]
  -- `Hom.base (𝟙 Y)` is `𝟙 Y.base` by definition, which `rw` does not see.
  exact MFSet.Family.intChainComplexPushforward_id _

variable (X) in
/-- The map of complexes of equivariant chains over `ℤ` induced by a composite of morphisms of
circle MF-sets is the composite of the maps of complexes. -/
theorem intChainComplexPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    intChainComplexPushforward X (f ≫ f') =
      intChainComplexPushforward X f ≫ intChainComplexPushforward X f' := by
  rw [intChainComplexPushforward_def, equivariantFamilyHomOver_comp]
  -- `Hom.base (f ≫ f')` is `Hom.base f ≫ Hom.base f'` by definition, which `rw` does not see.
  exact MFSet.Family.intChainComplexPushforward_comp _ _

section Chains

open scoped TensorProduct

universe w'

variable {R : Type w'} [CommRing R]

variable (X R) in
/-- The map of equivariant chains over `R` induced by a morphism of circle MF-sets `f : Y ⟶ Z`:
the map of chains over `R` of the morphism of families
`SymplecticGeometry.CircleMFSet.equivariantFamilyHomOver` over `Hom.base f`, which is the base
change to `R` of `SymplecticGeometry.CircleMFSet.intChainComplexPushforward`
(`SymplecticGeometry.CircleMFSet.chainsPushforward_eq_map`). -/
@[expose]
def chainsPushforward (f : Y ⟶ Z) : Y.chains X R ⟶ Z.chains X R :=
  MFSet.Family.chainsPushforward R (equivariantFamilyHomOver X f)

variable (X R) in
/-- `SymplecticGeometry.CircleMFSet.chainsPushforward` unfolded. -/
theorem chainsPushforward_def (f : Y ⟶ Z) :
    chainsPushforward X R f = MFSet.Family.chainsPushforward R (equivariantFamilyHomOver X f) :=
  (rfl)

variable (R) in
/-- The map of chains over `R` of the morphism of families of equivariant maps over `Hom.base f`
is `SymplecticGeometry.CircleMFSet.chainsPushforward X R f`, the form that `simp` keeps. -/
@[simp]
theorem _root_.SymplecticGeometry.MFSet.Family.chainsPushforward_equivariantFamilyHomOver
    (f : Y ⟶ Z) :
    MFSet.Family.chainsPushforward R (equivariantFamilyHomOver X f) = chainsPushforward X R f :=
  (rfl)

variable (X R) in
/-- The map of equivariant chains over `R` induced by a morphism of circle MF-sets `f` is the base
change to `R` of `SymplecticGeometry.CircleMFSet.intChainComplexPushforward`, its image under
`ModuleCat.baseChange`. -/
theorem chainsPushforward_eq_map (f : Y ⟶ Z) :
    chainsPushforward X R f =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map
        (intChainComplexPushforward X f) := by
  rw [chainsPushforward_def, MFSet.Family.chainsPushforward_eq_map, intChainComplexPushforward_def]

variable (X R) in
/-- The map of equivariant chains over `R` induced by `f`, in degree `n`, is the base change of
`SymplecticGeometry.CircleMFSet.intChainsPushforward`. -/
@[simp]
theorem chainsPushforward_f (f : Y ⟶ Z) (n : ℕ) :
    (chainsPushforward X R f).f n =
      ModuleCat.ofHom ((intChainsPushforward (X := X) f n).baseChange R) := by
  rw [chainsPushforward_def, MFSet.Family.chainsPushforward_f,
    MFSet.Family.intChainsPushforward_equivariantFamilyHomOver]

/-- The map of equivariant chains over `R` induced by a morphism of circle MF-sets `f` on an
element `x` is the base change of the map over `ℤ` at `x`. -/
theorem chainsPushforward_f_apply (f : Y ⟶ Z) (n : ℕ)
    (x : R ⊗[ℤ] (Y.equivariantFamily X).intChains n) :
    ((chainsPushforward X R f).f n).hom x = (intChainsPushforward f n).baseChange R x := by
  rw [chainsPushforward_f, ModuleCat.hom_ofHom]

variable (R) in
/-- The map of equivariant chains over `R` induced by a morphism of circle MF-sets `f` sends the
summand of a generator `g` to the summand of its image under `f`, through the base change of the
transport of orientations along the isomorphism of base cells `(Hom.base f).iso g.idx`. -/
theorem chainsPushforward_f_chainsLof (f : Y ⟶ Z) {n : ℕ}
    (g : (Y.equivariantFamily X).Generator n) :
    ((chainsPushforward X R f).f n).hom ∘ₗ MFSet.Family.chainsLof R g =
      MFSet.Family.chainsLof R (EquivariantFamily.pushforward f g) ∘ₗ
        (PLCell.Iso.orientationEquiv ((Hom.base f).iso g.idx)
          (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R := by
  rw [chainsPushforward_def]
  -- `EquivariantFamily.pushforward f g` is `g.pushforward (equivariantFamilyHomOver X f)`
  -- (`EquivariantFamily.pushforward_def`); the type of the summand depends on the generator, so
  -- the equation cannot be rewritten with.
  exact MFSet.Family.chainsPushforward_f_chainsLof R _ g

variable (R) in
/-- The base change of the map of equivariant chains over `ℤ` induced by a morphism of circle
MF-sets `f`, which is the map over `R` (`SymplecticGeometry.CircleMFSet.chainsPushforward_f`),
sends an element of the summand of a generator `g` to its image under the base change of the
transport of orientations along `(Hom.base f).iso g.idx`, in the summand of the image of `g`
under `f`. -/
@[simp]
theorem baseChange_intChainsPushforward_chainsLof (f : Y ⟶ Z) {n : ℕ}
    (g : (Y.equivariantFamily X).Generator n)
    (x : R ⊗[ℤ] (Y.base.cell g.idx).orientation ⊤) :
    (intChainsPushforward f n).baseChange R (MFSet.Family.chainsLof R g x) =
      MFSet.Family.chainsLof R (EquivariantFamily.pushforward f g)
        ((PLCell.Iso.orientationEquiv ((Hom.base f).iso g.idx)
          (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R x) := by
  rw [intChainsPushforward_def]
  -- `EquivariantFamily.pushforward f g` is `g.pushforward (equivariantFamilyHomOver X f)`
  -- (`EquivariantFamily.pushforward_def`); the type of the summand depends on the generator, so
  -- the equation cannot be rewritten with.
  exact MFSet.Family.baseChange_intChainsPushforward_chainsLof R _ g x

variable (Y X R) in
/-- The map of equivariant chains over `R` induced by the identity of a circle MF-set is the
identity. -/
@[simp]
theorem chainsPushforward_id : chainsPushforward X R (𝟙 Y) = 𝟙 _ := by
  rw [chainsPushforward_def, equivariantFamilyHomOver_id]
  -- `Hom.base (𝟙 Y)` is `𝟙 Y.base` by definition, which `rw` does not see.
  exact MFSet.Family.chainsPushforward_id _ R

variable (X R) in
/-- The map of equivariant chains over `R` induced by a composite of morphisms of circle MF-sets
is the composite of the maps of equivariant chains. -/
theorem chainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    chainsPushforward X R (f ≫ f') = chainsPushforward X R f ≫ chainsPushforward X R f' := by
  rw [chainsPushforward_def, equivariantFamilyHomOver_comp]
  -- `Hom.base (f ≫ f')` is `Hom.base f ≫ Hom.base f'` by definition, which `rw` does not see.
  exact MFSet.Family.chainsPushforward_comp R _ _

variable (X R) in
/-- The **equivariant chains over `R` on a space `X`, as a functor of the circle MF-set**: it
sends a circle MF-set `Y` to `Y.chains X R`, and a morphism `f` to
`SymplecticGeometry.CircleMFSet.chainsPushforward X R f`. -/
@[expose, simps]
def chainsPushforwardFunctor : CircleMFSet.{v} ⥤ ChainComplex (ModuleCat.{max v w w'} R) ℕ where
  obj Y := Y.chains X R
  map f := chainsPushforward X R f
  map_id Y := chainsPushforward_id Y X R
  map_comp f f' := chainsPushforward_comp X R f f'

end Chains

end Complex

end CircleMFSet

end SymplecticGeometry

end
