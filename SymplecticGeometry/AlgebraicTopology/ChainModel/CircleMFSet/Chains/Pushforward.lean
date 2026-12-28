/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward

/-!
# Equivariant chains of a circle MF-set: functoriality in morphisms of circle MF-sets

This file continues `SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic`,
where the equivariant chains of a circle MF-set `Y` on a space `X` with an action of `Circle` are
defined as the chains of the family of equivariant maps
`SymplecticGeometry.CircleMFSet.equivariantFamily`.

The equivariant chains are functorial in morphisms of circle MF-sets [Pardon2016, §8.7]. A
morphism `f : Y ⟶ Z` sends a generator `(i, σ)` to the generator with index
`(Hom.base f).map i`, whose map is `σ` read on the total cell of that index through the inverse of
the isomorphism of total cells `CircleCell.Hom.totalIso (Hom.cellHom f i)`, followed by the map of
spaces of `f` on the second component
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward`
and `SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward`).
That isomorphism commutes with the translations of the circle factor, and with the equivariant
maps after the map of spaces (`CircleCell.Hom.totalMap_totalIso_apply`), so this is again a
generator. Its summand is sent to the summand of the image by the transport of orientations
`PLCell.Iso.orientationEquiv` along the isomorphism `(Hom.base f).iso i` of the base cells.

Since the morphism of MF-sets of total cells `SymplecticGeometry.CircleMFSet.Hom.toMFSet f` is
compatible with the face identifications, the faces of the image of a generator are the images of
its faces; and since the coefficients of the faces are those of the MF-set of bases, they are
transported by `SymplecticGeometry.MFSet.Hom.orientationEquiv_faceCoeff` of `Hom.base f`. So
this is a map of complexes, built over `ℤ` and base changed to a commutative ring `R`, and it is
functorial in `f`.

The definitions and proofs follow those of the pushforward of chains of MF-sets in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward`, adapted to the
generators of the family of equivariant maps. The counterpart of
`SymplecticGeometry.MFSet.Generator.pushforward` is
`SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward`; the chain-level declarations
`SymplecticGeometry.MFSet.intChainsPushforward`,
`SymplecticGeometry.MFSet.intDifferential_comp_intChainsPushforward`,
`SymplecticGeometry.MFSet.chainsPushforward` and their lemmas keep their names here.

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward`: the image of an equivariant
  map under a morphism of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward`: the image of a generator of the
  family of equivariant maps under a morphism of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.intChainsPushforward`,
  `SymplecticGeometry.CircleMFSet.intChainComplexPushforward`,
  `SymplecticGeometry.CircleMFSet.chainsPushforward`: the maps of equivariant chains over `ℤ` and
  over `R` induced by a morphism of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.chainsPushforwardFunctor`: the equivariant chains over `R` as a
  functor of the circle MF-set.

## Main results

* `SymplecticGeometry.CircleMFSet.intChainsLof_face_pushforward`: the faces of the image of a
  generator are the images of its faces, with the transported coefficients.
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

open MFSet.Family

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
    ⟨_, map_continuous (ConcreteCategory.hom
      (inv (CircleCell.Hom.totalIso (Hom.cellHom f i))))⟩)
  map_add p a b := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, CircleCell.Hom.inv_totalIso,
      CircleCell.Hom.totalIso_apply]
    rw [← add_assoc, σ.map_add]
    exact Prod.ext rfl (Hom.spaceMap_smul f _ _)
  snd_map p := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.prodMap_apply,
      Prod.map_snd]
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

end EquivariantCellMap

namespace EquivariantFamily

/-- The **image of a generator** of the family of equivariant maps under a morphism of circle
MF-sets `f : Y ⟶ Z`: the generator of the same degree with index `(Hom.base f).map g.idx` and the
image of its element under `f`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward`).

It is `implicit_reducible`, as `SymplecticGeometry.MFSet.Generator.pushforward`, so that the
summand of the image is seen as the orientation module of the base cell of
`(Hom.base f).map g.idx`. -/
@[expose, implicit_reducible]
def pushforward {n : ℕ} (f : Y ⟶ Z) (g : (Y.equivariantFamily X).Generator n) :
    (Z.equivariantFamily X).Generator n where
  idx := (Hom.base f).map g.idx
  dim_top := by
    rw [← ((Hom.base f).iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso, g.dim_top]
  val := EquivariantCellMap.pushforward f g.val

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

/-- The image of a generator under the identity of a circle MF-set is the generator. -/
@[simp]
theorem pushforward_id {n : ℕ} (g : (Y.equivariantFamily X).Generator n) :
    pushforward (𝟙 Y) g = g := by
  -- The isomorphism of total cells of `𝟙 Y` at `g.idx` is the identity on points.
  have hT (q : ((Y.circleCell g.idx).postcomp (Hom.spaceMap (𝟙 Y))).total) :
      CircleCell.Hom.totalIso (Hom.cellHom (𝟙 Y) g.idx) q = q := by
    rw [Hom.totalIso_cellHom_apply, id_shift_apply, zero_add]
    exact Prod.ext (CategoryTheory.id_apply q.1) rfl
  have hinv (q : (Y.circleCell ((Hom.base (𝟙 Y)).map g.idx)).total) :
      inv (CircleCell.Hom.totalIso (Hom.cellHom (𝟙 Y) g.idx)) q = q :=
    (hT _).symm.trans (IsIso.inv_hom_id_apply _ _)
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun p =>
    Eq.trans ?_ (congrArg (EquivariantCellMap.map (X := X) g.val)
      (Prod.ext ((PLCell.eqToHom_apply _ _).trans (cast_eq _ _)).symm rfl)))
  rw [pushforward_val, EquivariantCellMap.pushforward_map_apply, hinv, id_spaceMap,
    ContinuousMap.coe_id, Prod.map_id, id_eq]

/-- The image under `f'` of the image under `f` of a generator is its image under the composite
`f ≫ f'`. -/
@[simp]
theorem pushforward_pushforward {n : ℕ} (f : Y ⟶ Z) (f' : Z ⟶ W)
    (g : (Y.equivariantFamily X).Generator n) :
    pushforward f' (pushforward f g) = pushforward (f ≫ f') g := by
  -- The isomorphism of total cells of `f ≫ f'` at `g.idx` is the composite of those of `f` and
  -- `f'`, on points.
  have hT (q : (Y.circleCell g.idx).total) :
      CircleCell.Hom.totalIso (Hom.cellHom f' ((Hom.base f).map g.idx))
          (CircleCell.Hom.totalIso (Hom.cellHom f g.idx) q) =
        CircleCell.Hom.totalIso (Hom.cellHom (f ≫ f') g.idx) q := by
    rw [Hom.totalIso_cellHom_apply, Hom.totalIso_cellHom_apply, Hom.totalIso_cellHom_apply,
      comp_shift_apply]
    exact Prod.ext (CategoryTheory.comp_apply _ _ q.1).symm (by dsimp only; abel)
  have hinv (q : (W.circleCell ((Hom.base f').map ((Hom.base f).map g.idx))).total) :
      inv (CircleCell.Hom.totalIso (Hom.cellHom (f ≫ f') g.idx)) q =
        inv (CircleCell.Hom.totalIso (Hom.cellHom f g.idx))
          (inv (CircleCell.Hom.totalIso (Hom.cellHom f' ((Hom.base f).map g.idx))) q) := by
    refine Eq.trans ?_
      (IsIso.hom_inv_id_apply (CircleCell.Hom.totalIso (Hom.cellHom (f ≫ f') g.idx)) _)
    rw [← hT, IsIso.inv_hom_id_apply, IsIso.inv_hom_id_apply]
  refine Eq.symm <| MFSet.Family.Generator.ext rfl
    ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun p => Eq.trans ?_ (congrArg _
      (Prod.ext ((PLCell.eqToHom_apply _ _).trans (cast_eq _ _)).symm rfl)))
  rw [pushforward_val, EquivariantCellMap.pushforward_map_apply]
  -- Both sides are the map of `g` after the inverses of the isomorphisms of total cells, by
  -- definition of `EquivariantCellMap.pushforward`.
  exact congrArg (fun q => Prod.map id (Hom.spaceMap (f ≫ f'))
    (EquivariantCellMap.map (X := X) g.val q)) (hinv p)

/-- The image under `f` of the face of a generator `g` at `s`, and the face of the image of `g` at
the image of `s` under the isomorphism of base cells of `f`, have the same map, through the cast
of base cells along `MFSet.Hom.map_faceIdx`. -/
theorem pushforward_faceAt_val_map_apply {m n : ℕ} (f : Y ⟶ Z)
    (g : (Y.equivariantFamily X).Generator m)
    (s : (Y.base.cell g.idx).Idx) (hs : (Y.base.cell g.idx).dim s = n)
    (hs' : (Z.base.cell ((Hom.base f).map g.idx)).dim (((Hom.base f).iso g.idx).idxIso s) = n)
    (p : (Z.circleCell ((Hom.base f).map (Y.base.faceIdx g.idx s))).total) :
    EquivariantCellMap.map (X := X) (pushforward f (g.faceAt s hs)).val p =
      EquivariantCellMap.map (X := X)
        ((pushforward f g).faceAt (((Hom.base f).iso g.idx).idxIso s) hs').val
        ((ConcreteCategory.hom (eqToHom (congrArg Z.base.cell ((Hom.base f).map_faceIdx g.idx s)))
          p.1, p.2) : (Z.circleCell _).total) := by
  -- The stratum `(s, ⊤)` of the total cell of `g.idx`, and its image `S'` under the
  -- isomorphism of total cells of `f`.
  let S : (Y.circleCell g.idx).total.Idx := ((s, ⊤) : _ × PLCell.circle.Idx)
  let S' : (Z.circleCell ((Hom.base f).map g.idx)).total.Idx :=
    ((((Hom.base f).iso g.idx).idxIso s, ⊤) : _ × PLCell.circle.Idx)
  have hu : ((Hom.toMFSet f).iso g.idx).idxIso S = S' := by
    rw [Hom.toMFSet_iso]
    exact Prod.ext (Hom.totalIso_cellHom_idxIso_apply_fst f g.idx S) (Subsingleton.elim _ _)
  have h : Z.toMFSet.faceIdx ((Hom.toMFSet f).map g.idx) S' =
      (Hom.toMFSet f).map (Y.toMFSet.faceIdx g.idx S) :=
    ((Hom.base f).map_faceIdx g.idx s).symm
  -- The point of the face of the total cell of `g.idx` at `S` read on the left, and its image.
  let y := inv (Y.toMFSet.faceIso g.idx S)
    (inv (CircleCell.Hom.totalIso (Hom.cellHom f (Y.base.faceIdx g.idx s))) p)
  let y' : (Z.circleCell ((Hom.base f).map g.idx)).total.face S' :=
    ⟨CircleCell.Hom.totalIso (Hom.cellHom f g.idx) y.val, by
      have := (PLCell.Iso.face ((Hom.toMFSet f).iso g.idx) S y).property
      rwa [PLCell.Iso.face_apply_coe, hu, ConcreteCategory.congr_hom (Hom.toMFSet_iso f g.idx)]
        at this⟩
  have key := (Hom.toMFSet f).iso_faceIso_apply_of_eq y hu h y'
    (ConcreteCategory.congr_hom (Hom.toMFSet_iso f g.idx) y.val).symm
  rw [Hom.toMFSet_iso, IsIso.inv_hom_id_apply] at key
  have key' : p = _ := (IsIso.inv_hom_id_apply
    (CircleCell.Hom.totalIso (Hom.cellHom f (Y.base.faceIdx g.idx s))) p).symm.trans key
  rw [Z.base.eqToHom_cell_prod_circle_apply h] at key'
  -- The point `p`, read through the cast of base cells, is the image of `y'`.
  have hz : inv (Z.toMFSet.faceIso _ S') ((ConcreteCategory.hom
      (eqToHom (congrArg Z.base.cell ((Hom.base f).map_faceIdx g.idx s))) p.1, p.2) :
        (Z.circleCell _).total) = y' := by
    rw [key']
    refine Eq.trans (congrArg (inv (Z.toMFSet.faceIso _ S')) ?_)
      (IsIso.hom_inv_id_apply (Z.toMFSet.faceIso _ S') y')
    refine Prod.ext ?_ rfl
    rw [PLCell.eqToHom_apply, PLCell.eqToHom_apply]
    -- The two casts compose to one along an equality of cells that holds by definition: the
    -- index `(Hom.toMFSet f).map g.idx` is `f.base.map g.idx`.
    exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  calc EquivariantCellMap.map (X := X) (pushforward f (g.faceAt s hs)).val p =
        Prod.map id (Hom.spaceMap f) (EquivariantCellMap.map (X := X) g.val y.val) :=
      (EquivariantCellMap.pushforward_map_apply f _ p).trans
        (congrArg _ (faceAt_val_map_apply g s hs _))
    _ = Prod.map id (Hom.spaceMap f) (EquivariantCellMap.map (X := X) g.val
          (inv (CircleCell.Hom.totalIso (Hom.cellHom f g.idx))
            (inv (Z.toMFSet.faceIso _ S') ((ConcreteCategory.hom
              (eqToHom (congrArg Z.base.cell ((Hom.base f).map_faceIdx g.idx s))) p.1, p.2) :
                (Z.circleCell _).total)).val)) := by
      rw [hz]
      exact congrArg _ (congrArg _ (IsIso.hom_inv_id_apply _ _).symm)
    _ = _ := ((faceAt_val_map_apply (pushforward f g) _ hs' _).trans
      (EquivariantCellMap.pushforward_map_apply f g.val _)).symm

end EquivariantFamily

/-- The face of the image under a morphism of circle MF-sets `f` of a generator `g`, at the image
of a stratum `s` of codimension one of its base cell, with its coefficient, is the image under `f`
of the face of `g` at `s`, with its coefficient transported along the isomorphism of base cells of
`f` at the face index. -/
theorem intChainsLof_face_pushforward (f : Y ⟶ Z) {n : ℕ}
    (g : (Y.equivariantFamily X).Generator (n + 1))
    (s : (Y.base.cell g.idx).Idx) (hs : (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1)
    {s' : (Z.base.cell ((Hom.base f).map g.idx)).Idx}
    (hss' : ((Hom.base f).iso g.idx).idxIso s = s')
    (hs' : (Z.base.cell ((Hom.base f).map g.idx)).dim ⊤ =
      (Z.base.cell ((Hom.base f).map g.idx)).dim s' + 1)
    (z : (Y.base.cell g.idx).orientation ⊤) :
    (Z.equivariantFamily X).intChainsLof ((EquivariantFamily.pushforward f g).face s' hs')
        (Z.base.faceCoeff ((Hom.base f).map g.idx) s' hs'
          (PLCell.Iso.orientationEquiv ((Hom.base f).iso g.idx) (PLCell.Iso.idxIso _).map_top z)) =
      (Z.equivariantFamily X).intChainsLof (EquivariantFamily.pushforward f (g.face s hs))
        (PLCell.Iso.orientationEquiv ((Hom.base f).iso (Y.base.faceIdx g.idx s))
          (PLCell.Iso.idxIso _).map_top (Y.base.faceCoeff g.idx s hs z)) := by
  subst hss'
  rw [← MFSet.Hom.orientationEquiv_faceCoeff (Hom.base f) g.idx s hs hs' z]
  have hmap := EquivariantFamily.pushforward_faceAt_val_map_apply (n := n) f g s
    (by have := g.dim_top; omega)
    (by rw [PLCell.Iso.dim_idxIso]; have := g.dim_top; omega)
  exact ((Z.equivariantFamily X).intChainsLof_eq_of_idx_eq
    (g := EquivariantFamily.pushforward f (g.face s hs))
    (g' := (EquivariantFamily.pushforward f g).face (((Hom.base f).iso g.idx).idxIso s) hs')
    ((Hom.base f).map_faceIdx g.idx s)
    ((EquivariantCellMap.cast_eq_iff ((Hom.base f).map_faceIdx g.idx s) _ _).mpr hmap) _).symm

open scoped Classical in
/-- The map of equivariant chains over `ℤ` of degree `n` induced by a morphism of circle MF-sets
`f : Y ⟶ Z`: it sends the summand of a generator `g` to the summand of its image under `f`,
through the transport of orientations `PLCell.Iso.orientationEquiv` along the isomorphism of base
cells `(Hom.base f).iso g.idx`. -/
def intChainsPushforward (f : Y ⟶ Z) (n : ℕ) :
    (Y.equivariantFamily X).intChains n →ₗ[ℤ] (Z.equivariantFamily X).intChains n :=
  DirectSum.toModule ℤ ((Y.equivariantFamily X).Generator n)
    ((Z.equivariantFamily X).intChains n) fun g =>
    (Z.equivariantFamily X).intChainsLof (EquivariantFamily.pushforward f g) ∘ₗ
      (PLCell.Iso.orientationEquiv ((Hom.base f).iso g.idx)
        (PLCell.Iso.idxIso _).map_top).toLinearMap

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
  classical
  rw [intChainsPushforward, intChainsLof_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

variable (Y X) in
/-- The map of equivariant chains induced by the identity of a circle MF-set is the identity. -/
@[simp]
theorem intChainsPushforward_id (n : ℕ) :
    intChainsPushforward (X := X) (𝟙 Y) n = LinearMap.id :=
  intChains_hom_ext (M := (Y.equivariantFamily X).intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, intChainsPushforward_intChainsLof, LinearMap.id_comp]
    -- The isomorphism of base cells of `𝟙 Y` at `g.idx` is the identity.
    exact intChainsLof_congr (EquivariantFamily.pushforward_id g) (heq_of_eq (LinearEquiv.congr_fun
      (PLCell.Iso.orientationEquiv_of_eq_id (MFSet.id_iso Y.base g.idx) _) z))

/-- The map of equivariant chains induced by a composite of morphisms of circle MF-sets is the
composite of the maps of equivariant chains. -/
theorem intChainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) (n : ℕ) :
    intChainsPushforward (X := X) (f ≫ f') n =
      intChainsPushforward f' n ∘ₗ intChainsPushforward f n :=
  intChains_hom_ext (M := (W.equivariantFamily X).intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsPushforward_intChainsLof, intChainsPushforward_intChainsLof,
      intChainsPushforward_intChainsLof, PLCell.Iso.orientationEquiv_comp_apply]
    -- The isomorphism of base cells of `f ≫ f'` at `g.idx` is the composite of those of `f` and
    -- `f'`.
    exact intChainsLof_congr (EquivariantFamily.pushforward_pushforward f f' g).symm (heq_of_eq
      (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
        (MFSet.comp_iso (Hom.base f) (Hom.base f') g.idx) _ _) z))

-- The differential sums over the strata of codimension one of a cell; this makes them a
-- `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne

/-- The maps of equivariant chains induced by a morphism of circle MF-sets commute with the
differential, since the faces of the image of a generator are the images of its faces, with
compatible coefficients (`SymplecticGeometry.CircleMFSet.intChainsLof_face_pushforward`). -/
theorem intDifferential_comp_intChainsPushforward (f : Y ⟶ Z) (n : ℕ) :
    (Z.equivariantFamily X).intDifferential n ∘ₗ intChainsPushforward f (n + 1) =
      intChainsPushforward f n ∘ₗ (Y.equivariantFamily X).intDifferential n := by
  refine intChains_hom_ext (M := (Z.equivariantFamily X).intChains n) fun g =>
    LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsPushforward_intChainsLof, intDifferential_intChainsLof,
    intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  -- The strata of codimension one of the base cell of the image of `g` are the images of those
  -- of the base cell of `g`.
  have htop : (Z.base.cell ((Hom.base f).map g.idx)).dim ⊤ = (Y.base.cell g.idx).dim ⊤ := by
    rw [← ((Hom.base f).iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso]
  have hdim (t : (Y.base.cell g.idx).Idx) :
      (Z.base.cell ((Hom.base f).map g.idx)).dim (((Hom.base f).iso g.idx).idxIso t) =
        (Y.base.cell g.idx).dim t :=
    PLCell.Iso.dim_idxIso _ t
  let e : {s : (Y.base.cell g.idx).Idx //
        (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1} ≃
      {s : (Z.base.cell ((Hom.base f).map g.idx)).Idx //
        (Z.base.cell ((Hom.base f).map g.idx)).dim ⊤ =
          (Z.base.cell ((Hom.base f).map g.idx)).dim s + 1} :=
    ((Hom.base f).iso g.idx).idxIso.toEquiv.subtypeEquiv fun s => by
      rw [OrderIso.coe_toEquiv, htop, hdim]
  refine (finsum_comp_equiv e).symm.trans (finsum_congr fun s => ?_)
  have h1 := intChainsLof_face_pushforward f g s.val s.property (s' := (e s).val) rfl
    (e s).property z
  have h2 := intChainsPushforward_intChainsLof f (g.face s.val s.property)
    (Y.base.faceCoeff g.idx s.val s.property z)
  refine Eq.trans ?_ h2.symm
  -- The index of the face of `g` at `s` is `Y.base.faceIdx g.idx s` by definition.
  have hoe : PLCell.Iso.orientationEquiv ((Hom.base f).iso (Y.base.faceIdx g.idx s.val))
      (PLCell.Iso.idxIso _).map_top (Y.base.faceCoeff g.idx s.val s.property z) =
      PLCell.Iso.orientationEquiv ((Hom.base f).iso (g.face s.val s.property).idx)
        (PLCell.Iso.idxIso _).map_top (Y.base.faceCoeff g.idx s.val s.property z) := rfl
  -- As in `SymplecticGeometry.MFSet.intDifferential_comp_intChainsPushforward`, `convert` splits
  -- the equation into its two sides, so that the transports of orientations are not unfolded.
  -- The left sides agree since the index of `EquivariantFamily.pushforward f g` is
  -- `(Hom.base f).map g.idx` by definition, and `hoe` matches the right ones.
  convert h1 using 1
  · rfl
  exact (congrArg ((Z.equivariantFamily X).intChainsLof
    (EquivariantFamily.pushforward f (g.face s.val s.property))) hoe).symm

section Complex

variable (X) in
/-- The map of complexes of equivariant chains over `ℤ` induced by a morphism of circle MF-sets
`f : Y ⟶ Z`. -/
def intChainComplexPushforward (f : Y ⟶ Z) :
    (Y.equivariantFamily X).intChainComplex ⟶ (Z.equivariantFamily X).intChainComplex :=
  intChainComplexHom (intChainsPushforward f) (intDifferential_comp_intChainsPushforward f)

variable (X) in
/-- `SymplecticGeometry.CircleMFSet.intChainComplexPushforward` unfolded. -/
theorem intChainComplexPushforward_def (f : Y ⟶ Z) :
    intChainComplexPushforward X f =
      intChainComplexHom (intChainsPushforward f) (intDifferential_comp_intChainsPushforward f) :=
  (rfl)

/-- The map of complexes of equivariant chains over `ℤ` induced by `f` is, in degree `n`,
`SymplecticGeometry.CircleMFSet.intChainsPushforward`. -/
@[simp]
theorem intChainComplexPushforward_f (f : Y ⟶ Z) (n : ℕ) :
    (intChainComplexPushforward X f).f n = ModuleCat.ofHom (intChainsPushforward f n) :=
  intChainComplexHom_f _ _ n

variable (Y X) in
/-- The map of complexes of equivariant chains over `ℤ` induced by the identity of a circle
MF-set is the identity. -/
@[simp]
theorem intChainComplexPushforward_id : intChainComplexPushforward X (𝟙 Y) = 𝟙 _ := by
  rw [intChainComplexPushforward_def, ← intChainComplexHom_id]
  congr 1
  exact funext (intChainsPushforward_id Y X)

variable (X) in
/-- The map of complexes of equivariant chains over `ℤ` induced by a composite of morphisms of
circle MF-sets is the composite of the maps of complexes. -/
theorem intChainComplexPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    intChainComplexPushforward X (f ≫ f') =
      intChainComplexPushforward X f ≫ intChainComplexPushforward X f' := by
  rw [intChainComplexPushforward_def, intChainComplexPushforward_def,
    intChainComplexPushforward_def, intChainComplexHom_comp]
  congr 1
  exact funext (intChainsPushforward_comp f f')

section Chains

open scoped TensorProduct

universe w'

variable {R : Type w'} [CommRing R]

variable (X R) in
/-- The map of equivariant chains over `R` induced by a morphism of circle MF-sets `f : Y ⟶ Z`:
the base change to `R` of `SymplecticGeometry.CircleMFSet.intChainComplexPushforward`, its image
under `ModuleCat.baseChange`. -/
@[expose]
def chainsPushforward (f : Y ⟶ Z) : Y.chains X R ⟶ Z.chains X R :=
  ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map
    (intChainComplexPushforward X f)

variable (X R) in
/-- `SymplecticGeometry.CircleMFSet.chainsPushforward` unfolded. -/
theorem chainsPushforward_def (f : Y ⟶ Z) :
    chainsPushforward X R f =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (intChainComplexPushforward X f) :=
  (rfl)

variable (X R) in
/-- The map of equivariant chains over `R` induced by `f`, in degree `n`, is the base change of
`SymplecticGeometry.CircleMFSet.intChainsPushforward`. -/
@[simp]
theorem chainsPushforward_f (f : Y ⟶ Z) (n : ℕ) :
    (chainsPushforward X R f).f n =
      ModuleCat.ofHom ((intChainsPushforward (X := X) f n).baseChange R) := by
  rw [chainsPushforward_def, Functor.mapHomologicalComplex_map_f, intChainComplexPushforward_f,
    ModuleCat.baseChange_map_ofHom]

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
    ((chainsPushforward X R f).f n).hom ∘ₗ chainsLof R g =
      chainsLof R (EquivariantFamily.pushforward f g) ∘ₗ
        (PLCell.Iso.orientationEquiv ((Hom.base f).iso g.idx)
          (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R := by
  refine TensorProduct.AlgebraTensorModule.ext fun r z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, chainsLof_tmul,
    chainsLof_tmul, chainsPushforward_f_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap, intChainsPushforward_intChainsLof]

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
    (intChainsPushforward f n).baseChange R (chainsLof R g x) =
      chainsLof R (EquivariantFamily.pushforward f g)
        ((PLCell.Iso.orientationEquiv ((Hom.base f).iso g.idx)
          (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R x) := by
  rw [← chainsPushforward_f_apply, ← LinearMap.comp_apply, chainsPushforward_f_chainsLof,
    LinearMap.comp_apply]

variable (Y X R) in
/-- The map of equivariant chains over `R` induced by the identity of a circle MF-set is the
identity. -/
@[simp]
theorem chainsPushforward_id : chainsPushforward X R (𝟙 Y) = 𝟙 _ := by
  rw [chainsPushforward_def, intChainComplexPushforward_id, CategoryTheory.Functor.map_id]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`chains_eq_mapHomologicalComplex`), by definition.
  rfl

variable (X R) in
/-- The map of equivariant chains over `R` induced by a composite of morphisms of circle MF-sets
is the composite of the maps of equivariant chains. -/
theorem chainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    chainsPushforward X R (f ≫ f') = chainsPushforward X R f ≫ chainsPushforward X R f' := by
  rw [chainsPushforward_def, intChainComplexPushforward_comp, CategoryTheory.Functor.map_comp]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`chains_eq_mapHomologicalComplex`), by definition.
  rfl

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
