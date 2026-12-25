/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.CirclePair

/-!
# The circle pairs `(Y', ∅)` and `(Y, ∅)` of a circle pair

For a circle pair `P` with pair `(Y, Y')`, the action of `Circle` on `Y` restricts to the subspace
`Y'`, jointly continuously since `Y'` is embedded in `Y` (`CirclePair.sndMulAction`,
`CirclePair.sndContinuousSMul`). With empty subspaces, `Y'` and `Y` are then the circle pairs
`CirclePair.sndPair P = (Y', ∅)` and `CirclePair.fstPair P = (Y, ∅)`, and the embedding of `Y'`
and the identity of `Y` are equivariant maps of circle pairs
`(Y', ∅) ⟶ (Y, ∅) ⟶ (Y, Y')` (`CirclePair.sndPairHom P` and `CirclePair.fstPairHom P`). They are
the pairs of the triple `(Y, Y', ∅)` and its maps, along which relative chains form a short exact
sequence; for the equivariant chains of `Circle/Chains/Basic.lean` this is
`Circle/Chains/ShortExact.lean`.

## Main definitions

* `SymplecticGeometry.CirclePair.sndMulAction P`: the action of `Circle` on the subspace of `P`;
  not an instance.
* `SymplecticGeometry.CirclePair.sndPair P` and `SymplecticGeometry.CirclePair.fstPair P`: the
  absolute circle pairs `ofSpace Y' = (Y', ∅)` and `ofSpace Y = (Y, ∅)`, whose subspaces are empty
  (`isEmpty_forget_obj_sndPair_snd`, `isEmpty_forget_obj_fstPair_snd`).
* `SymplecticGeometry.CirclePair.sndPairHom P : sndPair P ⟶ fstPair P` and
  `SymplecticGeometry.CirclePair.fstPairHom P : fstPair P ⟶ P`: on ambient spaces, the embedding
  of `Y'` and the identity of `Y` (`fst_forget_map_sndPairHom`, `fst_forget_map_fstPairHom`),
  built with `CirclePair.ofSpaceHom` and `CirclePair.ofSpaceLift`.
* `SymplecticGeometry.CirclePair.fstPairOfIsoOfSpace Y S hS : fstPair (of Y S hS) ≅ ofSpace Y`:
  for the circle pair `(Y, S)`, the pair `(Y, ∅)` is the absolute circle pair of `Y`, so that an
  equivariant map out of `Y` gives a morphism out of `fstPair (of Y S hS)`.
-/

public noncomputable section

universe u

open CategoryTheory

namespace SymplecticGeometry

namespace CirclePair

variable (P : CirclePair.{u})

/-- The action of `Circle` on the subspace `Y'` of a circle pair with pair `(Y, Y')`, by the maps
of subspaces of the maps of pairs `act P g`; it is an action since the embedding of `Y'` in `Y`
is injective and commutes with these maps. It is not an instance, as `mulAction P` is not. -/
@[implicit_reducible]
def sndMulAction : MulAction Circle (forget.obj P).snd :=
  letI : SMul Circle (forget.obj P).snd := ⟨fun g y ↦ TopPair.Hom.snd (act P g) y⟩
  letI := mulAction P
  Function.Injective.mulAction (forget.obj P).map (forget.obj P).isEmbedding_map.injective
    fun g y ↦ (TopPair.Hom.w_apply (act P g) y).trans (smul_def P g _).symm

lemma sndSmul_def (g : Circle) (y : (forget.obj P).snd) :
    letI := sndMulAction P
    g • y = TopPair.Hom.snd (act P g) y :=
  (rfl)

/-- The embedding of the subspace of a circle pair commutes with the actions of `Circle`. -/
lemma map_sndSmul (g : Circle) (y : (forget.obj P).snd) :
    letI := sndMulAction P
    letI := mulAction P
    (forget.obj P).map (g • y) = g • (forget.obj P).map y := by
  rw [sndSmul_def, smul_def]
  exact TopPair.Hom.w_apply (act P g) y

/-- The action `sndMulAction P` on the subspace of a circle pair is jointly continuous, since the
subspace is embedded in the ambient space, where the action is. -/
lemma sndContinuousSMul :
    letI := sndMulAction P
    ContinuousSMul Circle (forget.obj P).snd :=
  letI := sndMulAction P
  letI := mulAction P
  letI := continuousSMul P
  (forget.obj P).isEmbedding_map.isInducing.continuousSMul continuous_id (map_sndSmul P _ _)

/-- The circle pair `(Y, ∅)` of a circle pair with pair `(Y, Y')`: the absolute circle pair
`ofSpace Y` of its ambient space, with the same action of `Circle`. -/
@[expose]
def fstPair : CirclePair.{u} :=
  letI := mulAction P
  letI := continuousSMul P
  ofSpace (forget.obj P).fst

/-- The circle pair `(Y', ∅)` of a circle pair with pair `(Y, Y')`: the absolute circle pair
`ofSpace Y'` of its subspace, with the restricted action of `Circle` (`sndMulAction`). -/
@[expose]
def sndPair : CirclePair.{u} :=
  letI := sndMulAction P
  letI := sndContinuousSMul P
  ofSpace (forget.obj P).snd

lemma fstPair_def :
    letI := mulAction P
    letI := continuousSMul P
    fstPair P = ofSpace (forget.obj P).fst :=
  (rfl)

lemma sndPair_def :
    letI := sndMulAction P
    letI := sndContinuousSMul P
    sndPair P = ofSpace (forget.obj P).snd :=
  (rfl)

lemma forget_obj_fstPair :
    forget.obj (fstPair P) = TopPair.ofSubset (∅ : Set (forget.obj P).fst) :=
  letI := mulAction P
  letI := continuousSMul P
  (congrArg forget.obj (fstPair_def P)).trans (forget_obj_ofSpace _)

lemma forget_obj_sndPair :
    forget.obj (sndPair P) = TopPair.ofSubset (∅ : Set (forget.obj P).snd) :=
  letI := sndMulAction P
  letI := sndContinuousSMul P
  (congrArg forget.obj (sndPair_def P)).trans (forget_obj_ofSpace _)

instance isEmpty_forget_obj_fstPair_snd : IsEmpty (forget.obj (fstPair P)).snd :=
  letI := mulAction P
  letI := continuousSMul P
  fstPair_def P ▸ isEmpty_forget_obj_ofSpace_snd _

instance isEmpty_forget_obj_sndPair_snd : IsEmpty (forget.obj (sndPair P)).snd :=
  letI := sndMulAction P
  letI := sndContinuousSMul P
  sndPair_def P ▸ isEmpty_forget_obj_ofSpace_snd _

/-- An equation between points of the ambient space `Y` of `P`, read in the ambient space of
`forget.obj (fstPair P)`, is one in `Y`, as in `forget_obj_of_fst_eq_iff`. -/
@[simp]
lemma forget_obj_fstPair_fst_eq_iff (a b : (forget.obj P).fst) :
    Eq (α := (forget.obj (fstPair P)).fst) a b ↔ a = b :=
  Iff.rfl

/-- An equation between points of the subspace `Y'` of `P`, read in the ambient space of
`forget.obj (sndPair P)`, is one in `Y'`, as in `forget_obj_of_fst_eq_iff`. -/
@[simp]
lemma forget_obj_sndPair_fst_eq_iff (a b : (forget.obj P).snd) :
    Eq (α := (forget.obj (sndPair P)).fst) a b ↔ a = b :=
  Iff.rfl

/-- On the ambient space `Y` of `(Y, ∅)`, `Circle` acts as on that of `P`. -/
@[simp]
lemma fst_act_fstPair_apply (g : Circle) (x : (forget.obj (fstPair P)).fst) :
    Eq (α := (forget.obj P).fst) (TopPair.Hom.fst (act (fstPair P) g) x)
      (TopPair.Hom.fst (act P g) x) :=
  letI := mulAction P
  letI := continuousSMul P
  (ofSpace_act_fst_apply (forget.obj P).fst g x).trans (smul_def P g x)

/-- On the ambient space `Y'` of `(Y', ∅)`, `Circle` acts as on the subspace of `P`. -/
@[simp]
lemma fst_act_sndPair_apply (g : Circle) (x : (forget.obj (sndPair P)).fst) :
    Eq (α := (forget.obj P).snd) (TopPair.Hom.fst (act (sndPair P) g) x)
      (TopPair.Hom.snd (act P g) x) :=
  letI := sndMulAction P
  letI := sndContinuousSMul P
  (ofSpace_act_fst_apply (forget.obj P).snd g x).trans (sndSmul_def P g x)

/-- The equivariant map of circle pairs `(Y', ∅) ⟶ (Y, ∅)` given by the embedding of `Y'`. -/
def sndPairHom : sndPair P ⟶ fstPair P :=
  letI := sndMulAction P
  letI := sndContinuousSMul P
  letI := mulAction P
  letI := continuousSMul P
  ofSpaceHom (forget.obj P).map (map_sndSmul P)

/-- The equivariant map of circle pairs `(Y, ∅) ⟶ (Y, Y')` given by the identity of `Y`. -/
def fstPairHom : fstPair P ⟶ P :=
  letI := mulAction P
  letI := continuousSMul P
  ofSpaceLift (𝟙 (forget.obj P).fst) (smul_def P)

lemma sndPairHom_def :
    letI := sndMulAction P
    letI := sndContinuousSMul P
    letI := mulAction P
    letI := continuousSMul P
    sndPairHom P = ofSpaceHom (forget.obj P).map (map_sndSmul P) :=
  (rfl)

lemma fstPairHom_def :
    letI := mulAction P
    letI := continuousSMul P
    fstPairHom P = ofSpaceLift (𝟙 (forget.obj P).fst) (smul_def P) :=
  (rfl)

/-- On ambient spaces, `sndPairHom P` is the embedding of the subspace of `P`. -/
lemma fst_forget_map_sndPairHom :
    TopPair.Hom.fst (forget.map (sndPairHom P)) = (forget.obj P).map := by
  let := sndMulAction P
  let := sndContinuousSMul P
  let := mulAction P
  let := continuousSMul P
  exact (congrArg TopPair.Hom.fst (forget_map_ofSpaceHom _ (map_sndSmul P))).trans
    (TopPair.ofSubsetMap_fst _ _)

/-- On ambient spaces, `sndPairHom P` is an embedding. -/
lemma isEmbedding_fst_forget_map_sndPairHom :
    Topology.IsEmbedding (TopPair.Hom.fst (forget.map (sndPairHom P))) := by
  rw [fst_forget_map_sndPairHom]
  exact (forget.obj P).isEmbedding_map

/-- On ambient spaces, `fstPairHom P` is the identity. -/
lemma fst_forget_map_fstPairHom :
    TopPair.Hom.fst (forget.map (fstPairHom P)) = 𝟙 (forget.obj P).fst := by
  let := mulAction P
  let := continuousSMul P
  ext x
  exact forget_map_ofSpaceLift_fst_apply (𝟙 (forget.obj P).fst) (smul_def P) x

/-- On ambient spaces, `fstPairHom P` is a homeomorphism: it is the identity. -/
instance isIso_fst_forget_map_fstPairHom :
    IsIso (TopPair.Hom.fst (forget.map (fstPairHom P))) := by
  rw [fst_forget_map_fstPairHom]
  exact inferInstanceAs (IsIso (𝟙 (forget.obj P).fst))

/-- On ambient spaces, the composite `(Y', ∅) ⟶ (Y, ∅) ⟶ (Y, Y')` is the embedding of `Y'`. -/
lemma fst_forget_map_sndPairHom_comp_fstPairHom :
    TopPair.Hom.fst (forget.map (sndPairHom P ≫ fstPairHom P)) = (forget.obj P).map := by
  rw [Functor.map_comp, TopPair.Hom.fst_comp, fst_forget_map_sndPairHom, fst_forget_map_fstPairHom]
  exact Category.comp_id _

section Of

variable (Y : TopCat.{u}) [MulAction Circle Y] [ContinuousSMul Circle Y] (S : Set Y)
  (hS : ∀ g : Circle, Set.MapsTo (g • ·) S S)

/-- An equation between points of `Y`, read in the ambient space of
`forget.obj (fstPair (of Y S hS))`, is one in `Y`. `forget_obj_fstPair_fst_eq_iff` does not apply
to points typed as those of `Y`, since `Y` is the ambient space of `forget.obj (of Y S hS)` only
after unfolding; it does apply to points typed as those of that ambient space. -/
@[simp]
lemma forget_obj_fstPair_of_fst_eq_iff (a b : Y) :
    Eq (α := (forget.obj (fstPair (of Y S hS))).fst) a b ↔ a = b :=
  Iff.rfl

/-- In the circle pair `(Y, ∅)` of `(Y, S)` and in `ofSpace Y`, `Circle` acts by the same maps of
pairs. -/
lemma act_fstPair_of (g : Circle) :
    act (fstPair (of Y S hS)) g = act (ofSpace Y) g :=
  TopPair.hom_ext_of_fst _ <| TopCat.ext fun x ↦
    ((fst_act_fstPair_apply _ g x).trans (of_act_fst_apply Y S hS g x)).trans
      (ofSpace_act_fst_apply Y g x).symm

/-- For the circle pair `(Y, S)`, its circle pair `(Y, ∅)` is the absolute circle pair
`ofSpace Y`; on ambient spaces, the isomorphism and its inverse are the identity of `Y`
(`forget_map_fstPairOfIsoOfSpace_hom_fst_apply`, `forget_map_fstPairOfIsoOfSpace_inv_fst_apply`).
Composed with `ofSpaceHom`, it turns a continuous map `Y ⟶ Z` that commutes with the actions of
`Circle` into a morphism `fstPair (of Y S hS) ⟶ ofSpace Z`. -/
def fstPairOfIsoOfSpace : fstPair (of Y S hS) ≅ ofSpace Y :=
  -- Not `Iso.refl _`: the two pairs agree only after unfolding `mulAction` and
  -- `TopPair.ofSubsetMap`, which are not exposed.
  ObjectProperty.isoMk _ <| Action.mkIso (Iso.refl (TopPair.ofSubset (∅ : Set Y))) fun g ↦
    (Category.comp_id _).trans <| ((act_def _ g).symm.trans <| (act_fstPair_of Y S hS g).trans
      (act_def _ g)).trans (Category.id_comp _).symm

/-- The map of pairs underlying `fstPairOfIsoOfSpace Y S hS` is the identity of `(Y, ∅)`. -/
lemma forget_map_fstPairOfIsoOfSpace_hom :
    forget.map (fstPairOfIsoOfSpace Y S hS).hom = 𝟙 (TopPair.ofSubset (∅ : Set Y)) :=
  (rfl)

/-- The map of pairs underlying the inverse of `fstPairOfIsoOfSpace Y S hS` is the identity of
`(Y, ∅)`. -/
lemma forget_map_fstPairOfIsoOfSpace_inv :
    forget.map (fstPairOfIsoOfSpace Y S hS).inv = 𝟙 (TopPair.ofSubset (∅ : Set Y)) :=
  (rfl)

/-- On ambient spaces, `fstPairOfIsoOfSpace Y S hS` is the identity of `Y`. -/
@[simp]
lemma forget_map_fstPairOfIsoOfSpace_hom_fst_apply (x : Y) :
    Eq (α := Y) (TopPair.Hom.fst (forget.map (fstPairOfIsoOfSpace Y S hS).hom) x) x :=
  (rfl)

/-- On ambient spaces, the inverse of `fstPairOfIsoOfSpace Y S hS` is the identity of `Y`. -/
@[simp]
lemma forget_map_fstPairOfIsoOfSpace_inv_fst_apply (x : Y) :
    Eq (α := Y) (TopPair.Hom.fst (forget.map (fstPairOfIsoOfSpace Y S hS).inv) x) x :=
  (rfl)

/-- On ambient spaces, `fstPairOfIsoOfSpace Y S hS` is the identity of `Y`, read through
`ofHomeomorph` and `ofSpaceHomeomorph`. Unlike `forget_map_fstPairOfIsoOfSpace_hom_fst_apply`,
this applies to `x` typed as a point of the ambient space of `forget.obj (fstPair (of Y S hS))`. -/
@[simp]
lemma forget_map_fstPairOfIsoOfSpace_hom_fst_apply' (x : (forget.obj (fstPair (of Y S hS))).fst) :
    TopPair.Hom.fst (forget.map (fstPairOfIsoOfSpace Y S hS).hom) x =
      (ofSpaceHomeomorph Y).symm (ofHomeomorph Y S hS x) :=
  (forget_map_fstPairOfIsoOfSpace_hom_fst_apply Y S hS x).trans
    ((ofSpaceHomeomorph_symm_apply Y _).trans (ofHomeomorph_apply Y S hS x)).symm

/-- On ambient spaces, the inverse of `fstPairOfIsoOfSpace Y S hS` is the identity of `Y`, read
through `ofSpaceHomeomorph` and `ofHomeomorph`. Unlike
`forget_map_fstPairOfIsoOfSpace_inv_fst_apply`, this applies to `x` typed as a point of the
ambient space of `forget.obj (ofSpace Y)`. -/
@[simp]
lemma forget_map_fstPairOfIsoOfSpace_inv_fst_apply' (x : (forget.obj (ofSpace Y)).fst) :
    Eq (α := (forget.obj (of Y S hS)).fst)
      (TopPair.Hom.fst (forget.map (fstPairOfIsoOfSpace Y S hS).inv) x)
      ((ofHomeomorph Y S hS).symm (ofSpaceHomeomorph Y x)) := by
  rw [ofHomeomorph_symm_apply, ofSpaceHomeomorph_apply]
  exact forget_map_fstPairOfIsoOfSpace_inv_fst_apply Y S hS x

end Of

end CirclePair

end SymplecticGeometry

end
