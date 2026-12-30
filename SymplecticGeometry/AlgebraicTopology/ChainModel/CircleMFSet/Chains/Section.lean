/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Section
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.ContractibleExtension

/-!
# Pairing equivariant maps with a section

Let `Y` be a circle MF-set and `X`, `F` spaces with actions of `Circle`; the product `X × F`
carries the diagonal action. Two equivariant maps `σ` to `X` and `τ` to `F` over the same index
of `Y.base` pair to an equivariant map to `X × F`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pair`): its first component is the pair of
the first components of `σ` and `τ`, and its second component, in `Y.space`, is that of `σ`.
Pairing commutes with the restriction to faces.

A section `e` of the family of equivariant maps to `F`
(`SymplecticGeometry.MFSet.Family.Section`) therefore gives a morphism of families
`SymplecticGeometry.CircleMFSet.pairSection e` from the family of equivariant maps to `X` to that
of equivariant maps to `X × F`, which pairs an equivariant map over an index with the element of
`e` over it. Followed by the morphism of families induced by the projection `X × F → X`
(`SymplecticGeometry.CircleMFSet.equivariantFamilyMap` of `ContinuousMap.fst`), it is the
identity.

Such a section exists when the base cells of `Y` are collared and `F` is contractible, with a
continuous action of `Circle` (`SymplecticGeometry.CircleMFSet.exists_equivariantFamily_section`).
By `SymplecticGeometry.MFSet.Family.nonempty_section_of_forall_exists` it is enough to extend
equivariant maps given over the proper faces of a base cell, compatible on the boundary, over the
cell (`SymplecticGeometry.CircleMFSet.exists_faceAt_eq_of_boundaryCompatible`). Their first
components glue to a map on `∂X × S¹`, for `X` the base cell, which is continuous since the faces
are finitely many closed sets on each of which it is the map over that face, and equivariant since
the face identifications of total cells commute with the translations of the circle factor. The
collar of `∂X` extends it equivariantly over `X × S¹`
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_equivariant_extension`), and paired with the
map of the total cell it is an equivariant map over the cell
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofFst`).

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.pair`: the pair of two equivariant maps over
  an index.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofFst`: the equivariant map over an index
  with a given equivariant first component.
* `SymplecticGeometry.CircleMFSet.pairSection`: the morphism of families that pairs with a
  section.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_pair`: pairing commutes with the
  restriction to faces.
* `SymplecticGeometry.CircleMFSet.pairSection_comp_equivariantFamilyMap_fst`: pairing with a
  section and then projecting to `X` is the identity.
* `SymplecticGeometry.CircleMFSet.exists_faceAt_eq_of_boundaryCompatible`: into a contractible
  space, compatible equivariant maps over the proper faces of a collared base cell are the
  restrictions of an equivariant map over the cell.
* `SymplecticGeometry.CircleMFSet.exists_equivariantFamily_section`: for collared base cells, the
  family of equivariant maps to a contractible space has a section.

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

variable {Y : CircleMFSet.{v}} {X F : Type w} [TopologicalSpace X] [TopologicalSpace F]
  [MulAction Circle X] [MulAction Circle F]

namespace EquivariantCellMap

/-- The **pair** of an equivariant map `σ` to `X` and an equivariant map `τ` to `F` over the same
index: the equivariant map to `X × F` whose map sends a point `p` of the total cell to
`(((σ.map p).1, (τ.map p).1), (σ.map p).2)`. -/
def pair {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (τ : Y.EquivariantCellMap F i) :
    Y.EquivariantCellMap (X × F) i where
  map := ((ContinuousMap.fst.comp σ.map).prodMk (ContinuousMap.fst.comp τ.map)).prodMk
    (ContinuousMap.snd.comp σ.map)
  map_add p a b := by
    simp only [ContinuousMap.prod_eval, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
      ContinuousMap.snd_apply, σ.map_add, τ.map_add, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
  snd_map p := σ.snd_map p

/-- The map of the pair of `σ` and `τ` at a point `p` is `(((σ.map p).1, (τ.map p).1),
(σ.map p).2)`. -/
@[simp]
theorem pair_map_apply {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (τ : Y.EquivariantCellMap F i) (p : (Y.circleCell i).total) :
    (σ.pair τ).map p = (((σ.map p).1, (τ.map p).1), (σ.map p).2) :=
  (rfl)

/-- The restriction of the pair of `σ` and `τ` to the face at a stratum of the base cell is the
pair of their restrictions. -/
@[simp]
theorem faceAt_pair {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (τ : Y.EquivariantCellMap F i)
    (t : (Y.base.cell i).Idx) : (σ.pair τ).faceAt t = (σ.faceAt t).pair (τ.faceAt t) :=
  EquivariantCellMap.ext fun x => by
    rw [faceAt_map_apply, pair_map_apply, pair_map_apply, faceAt_map_apply, faceAt_map_apply]

/-- Pairing `σ` with any `τ` and then composing with the projection `X × F → X` gives `σ`. -/
@[simp]
theorem pair_postcomp_fst {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (τ : Y.EquivariantCellMap F i)
    (hfst : ∀ (c : Circle) (x : X × F), ContinuousMap.fst (c • x) = c • ContinuousMap.fst x) :
    (σ.pair τ).postcomp ContinuousMap.fst hfst = σ :=
  EquivariantCellMap.ext fun p => by
    rw [postcomp_map_apply, pair_map_apply, ContinuousMap.fst_apply]

/-- The equivariant map over an index whose first component is an equivariant map `g` from the
total cell to `X`, and whose second component is the map of the total cell. -/
def ofFst {i : Y.base.ι} (g : C((Y.circleCell i).total, X))
    (hg : ∀ (p : Y.base.cell i) (a b : AddCircle (1 : ℝ)),
      g ((p, a + b) : (Y.circleCell i).total) = b.toCircle • g ((p, a) : (Y.circleCell i).total)) :
    Y.EquivariantCellMap X i where
  map := g.prodMk (Y.circleCell i).totalMap
  map_add p a b := Prod.ext (hg p a b) ((Y.circleCell i).totalMap_add p a b)
  snd_map _ := rfl

/-- The map of the equivariant map with first component `g` sends `p` to
`(g p, (Y.circleCell i).totalMap p)`. -/
@[simp]
theorem ofFst_map_apply {i : Y.base.ι} (g : C((Y.circleCell i).total, X))
    (hg : ∀ (p : Y.base.cell i) (a b : AddCircle (1 : ℝ)),
      g ((p, a + b) : (Y.circleCell i).total) = b.toCircle • g ((p, a) : (Y.circleCell i).total))
    (p : (Y.circleCell i).total) : (ofFst g hg).map p = (g p, (Y.circleCell i).totalMap p) :=
  (rfl)

end EquivariantCellMap

variable (X) in
/-- The **pairing with a section** `e` of the family of equivariant maps to `F`: the morphism of
families from the equivariant maps to `X` to the equivariant maps to `X × F` that pairs an
equivariant map over an index with the element of `e` over that index
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pair`). It commutes with the restrictions
since pairing does (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_pair`) and `e` is a
section. -/
def pairSection (e : (Y.equivariantFamily F).Section) :
    Y.equivariantFamily X ⟶ Y.equivariantFamily (X × F) where
  app i σ := EquivariantCellMap.pair σ (e.val i)
  app_res i t σ := by
    rw [equivariantFamily_res, equivariantFamily_res, EquivariantCellMap.faceAt_pair,
      ← e.res_val i t, equivariantFamily_res]

/-- The pairing with a section is, over an index, the pair with the element of the section. -/
@[simp]
theorem pairSection_app (e : (Y.equivariantFamily F).Section) (i : Y.base.ι)
    (σ : (Y.equivariantFamily X).obj i) :
    (pairSection X e).app i σ = EquivariantCellMap.pair σ (e.val i) :=
  (rfl)

variable (X) in
/-- The pairing with a section, followed by the morphism of families induced by the projection
`X × F → X`, is the identity of the family of equivariant maps to `X`. -/
@[reassoc (attr := simp)]
theorem pairSection_comp_equivariantFamilyMap_fst (e : (Y.equivariantFamily F).Section)
    (hfst : ∀ (c : Circle) (x : X × F), ContinuousMap.fst (c • x) = c • ContinuousMap.fst x) :
    pairSection X e ≫ Y.equivariantFamilyMap ContinuousMap.fst hfst =
      𝟙 (Y.equivariantFamily X) := by
  ext i σ
  rw [MFSet.Family.comp_app, pairSection_app, equivariantFamilyMap_app,
    EquivariantCellMap.pair_postcomp_fst, MFSet.Family.id_app]


/-! ### Existence of a section into a contractible space -/

section Exists

variable {F : Type w} [TopologicalSpace F] [MulAction Circle F]

/-- A point of the total cell of `k` whose base coordinate lies in the closed stratum of `t`, as a
point of the face of the total cell at `(t, ⊤)`. -/
private def toFace {k : Y.base.ι} (t : (Y.base.cell k).Idx) (y : (Y.circleCell k).total)
    (hy : (Y.base.cell k).stratum y.1 ≤ t) :
    (Y.circleCell k).total.face ((t, ⊤) : (Y.base.cell k).Idx × PLCell.circle.Idx) :=
  ⟨y, PLCell.prod_stratum_le_iff.2 ⟨hy, le_top⟩⟩

/-- Equivariant maps over the faces of the base cell of `k` at the strata below the greatest one,
compatible on the boundary, agree where those faces meet: at a point `y` of the total cell of `k`
over the closed stratum of `s ≤ t`, the map over the face at `s`, at the image of `y` under the
face identification of total cells at `(s, ⊤)`, is the map over the face at `t` at its image under
the identification at `(t, ⊤)`. -/
private theorem map_toMFSet_faceIso_toFace_eq {k : Y.base.ι}
    {b : ∀ t : (Y.base.cell k).Idx, t < ⊤ → Y.EquivariantCellMap F (Y.base.faceIdx k t)}
    (hb : MFSet.Family.BoundaryCompatible (F := Y.equivariantFamily F) b)
    {s t : (Y.base.cell k).Idx} (hst : s ≤ t) (ht : t < ⊤) (y : (Y.circleCell k).total)
    (hy : (Y.base.cell k).stratum y.1 ≤ s) :
    (b s (hst.trans_lt ht)).map (Y.toMFSet.faceIso k ((s, ⊤) : _ × PLCell.circle.Idx)
      (toFace s y hy)) =
      (b t ht).map (Y.toMFSet.faceIso k ((t, ⊤) : _ × PLCell.circle.Idx)
        (toFace t y (hy.trans hst))) := by
  let u : ((Y.base.cell k).face t).Idx := ⟨s, hst⟩
  have h := (EquivariantCellMap.cast_eq_iff (Y.base.faceIdx_faceIdx k t u)
    ((b t ht).faceAt ((Y.base.faceIso k t).idxIso u)) (b s (hst.trans_lt ht))).mp
    (hb.cast_res t ht u)
  -- The stratum `(s, ⊤)` of the face at `(t, ⊤)` of the total cell.
  let t' : ((Y.toMFSet.cell k).face ((t, ⊤) : _ × PLCell.circle.Idx)).Idx :=
    ⟨((s, ⊤) : _ × PLCell.circle.Idx), ⟨hst, le_rfl⟩⟩
  have hu : (Y.toMFSet.faceIso k ((t, ⊤) : _ × PLCell.circle.Idx)).idxIso t' =
      (((Y.base.faceIso k t).idxIso u, ⊤) : _ × PLCell.circle.Idx) :=
    Prod.ext (by rw [toMFSet_faceIso]; exact MFSet.circleShearFaceIso_idxIso_apply_fst k _ t')
      (Subsingleton.elim _ _)
  let x : ((Y.toMFSet.cell k).face ((t, ⊤) : _ × PLCell.circle.Idx)).face t' :=
    ⟨toFace t y (hy.trans hst), PLCell.prod_stratum_le_iff.2 ⟨hy, le_top⟩⟩
  let y' : (Y.toMFSet.cell _).face (((Y.base.faceIso k t).idxIso u, ⊤) : _ × PLCell.circle.Idx) :=
    ⟨Y.toMFSet.faceIso k ((t, ⊤) : _ × PLCell.circle.Idx) x.val, by
      -- Membership in a closed stratum, as an inequality of strata.
      change (Y.toMFSet.cell _).stratum _ ≤ _
      rw [PLCell.Iso.stratum_apply, ← hu]
      exact (PLCell.Iso.idxIso _).monotone x.property⟩
  have key := MFSet.faceIso_faceIso_apply_of_eq (Y := Y.toMFSet) x hu rfl
    (Y.base.faceIdx_faceIdx k t u) y' rfl (toFace s y hy) rfl
  have h' := h (Y.toMFSet.faceIso _ _ y')
  rw [EquivariantCellMap.faceAt_map_apply, IsIso.hom_inv_id_apply] at h'
  refine (h'.trans (congrArg (b s (hst.trans_lt ht)).map ?_)).symm
  rw [← key]
  exact (Y.base.eqToHom_cell_prod_circle_apply (Y.base.faceIdx_faceIdx k t u) _ _).symm

/-- The face identification of total cells at `(t, ⊤)` commutes with the translations of the
circle factor. -/
private theorem toMFSet_faceIso_toFace_add {k : Y.base.ι} (t : (Y.base.cell k).Idx)
    (p : Y.base.cell k) (hp : (Y.base.cell k).stratum p ≤ t) (a c : AddCircle (1 : ℝ)) :
    Y.toMFSet.faceIso k ((t, ⊤) : _ × PLCell.circle.Idx)
        (toFace t ((p, a + c) : (Y.circleCell k).total) hp) =
      (((Y.toMFSet.faceIso k ((t, ⊤) : _ × PLCell.circle.Idx)
          (toFace t ((p, a) : (Y.circleCell k).total) hp)).1,
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (Y.toMFSet.faceIso k ((t, ⊤) : _ × PLCell.circle.Idx)
            (toFace t ((p, a) : (Y.circleCell k).total) hp)).2 c) :
        (Y.circleCell (Y.base.faceIdx k t)).total) := by
  rw [toMFSet_faceIso_apply, toMFSet_faceIso_apply]
  exact Prod.ext rfl (add_assoc (G := AddCircle (1 : ℝ)) _ _ _).symm

open Classical in
/-- The map on the total cell of `k` glued from equivariant maps over the faces of the base cell
of `k` at the strata below the greatest one: at a point whose base coordinate lies in a stratum
`t < ⊤`, the first component of the map over the face at `t`, at the image of the point under the
face identification of total cells at `(t, ⊤)`; at the other points, an arbitrary point of `F`. -/
private def boundaryGlue [Nonempty F] {k : Y.base.ι}
    (b : ∀ t : (Y.base.cell k).Idx, t < ⊤ → Y.EquivariantCellMap F (Y.base.faceIdx k t))
    (y : (Y.circleCell k).total) : F :=
  if hy : (Y.base.cell k).stratum y.1 < ⊤ then
    ((b _ hy).map (Y.toMFSet.faceIso k ((_, ⊤) : _ × PLCell.circle.Idx) (toFace _ y le_rfl))).1
  else Classical.arbitrary F

/-- For maps compatible on the boundary, the glued map at a point over the closed stratum of
`t < ⊤` is given by the map over the face at `t`. -/
private theorem boundaryGlue_eq [Nonempty F] {k : Y.base.ι}
    {b : ∀ t : (Y.base.cell k).Idx, t < ⊤ → Y.EquivariantCellMap F (Y.base.faceIdx k t)}
    (hb : MFSet.Family.BoundaryCompatible (F := Y.equivariantFamily F) b)
    {t : (Y.base.cell k).Idx} (ht : t < ⊤) (y : (Y.circleCell k).total)
    (hy : (Y.base.cell k).stratum y.1 ≤ t) :
    boundaryGlue b y =
      ((b t ht).map (Y.toMFSet.faceIso k ((t, ⊤) : _ × PLCell.circle.Idx) (toFace t y hy))).1 := by
  rw [boundaryGlue, dite_eq_left (hy.trans_lt ht), map_toMFSet_faceIso_toFace_eq hb hy ht y le_rfl]

/-- For maps compatible on the boundary, the glued map is continuous on the points whose base
coordinate lies in the boundary: that set is the union of the finitely many closed sets over the
closed strata `t < ⊤`, on each of which the glued map is the continuous map over the face at
`t`. -/
private theorem continuousOn_boundaryGlue [Nonempty F] {k : Y.base.ι}
    {b : ∀ t : (Y.base.cell k).Idx, t < ⊤ → Y.EquivariantCellMap F (Y.base.faceIdx k t)}
    (hb : MFSet.Family.BoundaryCompatible (F := Y.equivariantFamily F) b) :
    ContinuousOn (boundaryGlue b)
      {p : (Y.circleCell k).total | p.1 ∈ (Y.base.cell k).boundary} := by
  have hU : {p : (Y.circleCell k).total | p.1 ∈ (Y.base.cell k).boundary} =
      ⋃ t : {t : (Y.base.cell k).Idx // t < ⊤},
        {p : (Y.circleCell k).total | (Y.base.cell k).stratum p.1 ≤ t.val} := by
    ext p
    simp only [Set.mem_iUnion, PLCell.boundary_def, Set.mem_preimage, Set.mem_Iio]
    exact ⟨fun h => ⟨⟨_, h⟩, le_rfl⟩, fun ⟨t, ht⟩ => ht.trans_lt t.property⟩
  rw [hU]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun t => ((Y.base.cell k).isClosed_preimage_Iic t.val).preimage continuous_fst)
    fun t => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {p : (Y.circleCell k).total | (Y.base.cell k).stratum p.1 ≤ t.val}
      (boundaryGlue b) = fun y => ((b t.val t.property).map
        (Y.toMFSet.faceIso k ((t.val, ⊤) : _ × PLCell.circle.Idx)
          (toFace t.val y.val y.property))).1 :=
    funext fun y => boundaryGlue_eq hb t.property y.val y.property
  rw [this]
  exact continuous_fst.comp ((b t.val t.property).map.continuous.comp
    ((ContinuousMap.ofClass (ConcreteCategory.hom (Y.toMFSet.faceIso k
      ((t.val, ⊤) : _ × PLCell.circle.Idx)))).continuous.comp
      (continuous_subtypeVal.subtype_mk _)))

/-- For maps compatible on the boundary, the glued map is equivariant over the boundary:
translating the circle coordinate by `c` multiplies its value by `c`. -/
private theorem boundaryGlue_add [Nonempty F] {k : Y.base.ι}
    {b : ∀ t : (Y.base.cell k).Idx, t < ⊤ → Y.EquivariantCellMap F (Y.base.faceIdx k t)}
    (hb : MFSet.Family.BoundaryCompatible (F := Y.equivariantFamily F) b)
    {x : Y.base.cell k} (hx : x ∈ (Y.base.cell k).boundary) (a c : AddCircle (1 : ℝ)) :
    boundaryGlue b ((x, a + c) : (Y.circleCell k).total) =
      AddCircle.toCircle c • boundaryGlue b ((x, a) : (Y.circleCell k).total) := by
  rw [PLCell.boundary_def] at hx
  rw [boundaryGlue_eq hb hx _ le_rfl, boundaryGlue_eq hb hx _ le_rfl, toMFSet_faceIso_toFace_add,
    EquivariantCellMap.map_add, Prod.smul_fst]
  rw [Prod.mk.eta]

/-- **Compatible equivariant maps over the boundary of a collared base cell extend over the
cell.** Let `F` be contractible, with a continuous action of `Circle`, and let the base cell of
`k` be collared. Equivariant maps to `F` over the faces of the base cell of `k` at the strata
below the greatest one that are compatible on the boundary are the restrictions of one
equivariant map over `k`. -/
theorem exists_faceAt_eq_of_boundaryCompatible [ContinuousSMul Circle F] [ContractibleSpace F]
    {k : Y.base.ι} (hk : (Y.base.cell k).IsCollared)
    (b : ∀ t : (Y.base.cell k).Idx, t < ⊤ → Y.EquivariantCellMap F (Y.base.faceIdx k t))
    (hb : MFSet.Family.BoundaryCompatible (F := Y.equivariantFamily F) b) :
    ∃ σ : Y.EquivariantCellMap F k, ∀ t (ht : t < ⊤), σ.faceAt t = b t ht := by
  obtain ⟨c⟩ : Nonempty (Y.base.cell k).BoundaryCollar :=
    (PLCell.Iso.nonempty_boundaryCollar_iff (Y.base.cell k).faceTopIso).mp
      (PLCell.isCollared_iff.mp hk ⊤)
  obtain ⟨g, hg, hgf⟩ := c.exists_equivariant_extension (continuousOn_boundaryGlue hb)
    fun _ hx a c => boundaryGlue_add hb hx a c
  refine ⟨EquivariantCellMap.ofFst g hg, fun t ht => EquivariantCellMap.ext fun x => ?_⟩
  set z := inv (Y.toMFSet.faceIso k ((t, ⊤) : _ × PLCell.circle.Idx)) x
  have hz : (Y.base.cell k).stratum z.val.1 ≤ t := (PLCell.prod_stratum_le_iff.1 z.property).1
  have hzb : z.val.1 ∈ (Y.base.cell k).boundary := by
    rw [PLCell.boundary_def]
    exact hz.trans_lt ht
  refine Prod.ext ?_ ?_
  · rw [EquivariantCellMap.faceAt_map_apply, EquivariantCellMap.ofFst_map_apply, hgf hzb,
      boundaryGlue_eq hb ht z.val hz]
    exact congrArg (fun q => ((b t ht).map q).1) (IsIso.inv_hom_id_apply _ x)
  · rw [EquivariantCellMap.snd_map, EquivariantCellMap.snd_map]

/-- **An equivariant family into a contractible space has a section.** If the base cells of a
circle MF-set `Y` are collared and `F` is a contractible space with a continuous action of
`Circle`, the family of equivariant maps of `Y` to `F` has a section: an equivariant map to `F`
over every index, compatible with the restrictions to faces. -/
theorem exists_equivariantFamily_section [ContinuousSMul Circle F] [ContractibleSpace F]
    (hY : Y.base.HasCollaredCells) : Nonempty (Y.equivariantFamily F).Section :=
  MFSet.Family.nonempty_section_of_forall_exists fun k b hb =>
    exists_faceAt_eq_of_boundaryCompatible (hY.isCollared_cell k) b hb

end Exists

end CircleMFSet

end SymplecticGeometry

end
