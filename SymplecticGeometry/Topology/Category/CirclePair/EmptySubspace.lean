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
  circle pairs `(Y', ∅)` and `(Y, ∅)`, whose subspaces are empty (`isEmpty_forget_obj_sndPair_snd`,
  `isEmpty_forget_obj_fstPair_snd`).
* `SymplecticGeometry.CirclePair.sndPairHom P : sndPair P ⟶ fstPair P` and
  `SymplecticGeometry.CirclePair.fstPairHom P : fstPair P ⟶ P`: on ambient spaces, the embedding
  of `Y'` and the identity of `Y` (`fst_forget_map_sndPairHom`, `fst_forget_map_fstPairHom`).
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

/-- The circle pair `(Y, ∅)` of a circle pair with pair `(Y, Y')`: its ambient space with the
same action of `Circle`, and the empty subspace. -/
@[expose]
def fstPair : CirclePair.{u} :=
  letI := mulAction P
  letI := continuousSMul P
  of (forget.obj P).fst ∅ fun _ ↦ Set.mapsTo_empty _ _

/-- The circle pair `(Y', ∅)` of a circle pair with pair `(Y, Y')`: its subspace with the
restricted action of `Circle` (`sndMulAction`), and the empty subspace. -/
@[expose]
def sndPair : CirclePair.{u} :=
  letI := sndMulAction P
  letI := sndContinuousSMul P
  of (forget.obj P).snd ∅ fun _ ↦ Set.mapsTo_empty _ _

lemma forget_obj_fstPair :
    forget.obj (fstPair P) = TopPair.ofSubset (∅ : Set (forget.obj P).fst) :=
  (rfl)

lemma forget_obj_sndPair :
    forget.obj (sndPair P) = TopPair.ofSubset (∅ : Set (forget.obj P).snd) :=
  (rfl)

instance isEmpty_forget_obj_fstPair_snd : IsEmpty (forget.obj (fstPair P)).snd :=
  inferInstanceAs (IsEmpty (∅ : Set (forget.obj P).fst))

instance isEmpty_forget_obj_sndPair_snd : IsEmpty (forget.obj (sndPair P)).snd :=
  inferInstanceAs (IsEmpty (∅ : Set (forget.obj P).snd))

/-- On the ambient space `Y` of `(Y, ∅)`, `Circle` acts as on that of `P`. -/
@[simp]
lemma fst_act_fstPair_apply (g : Circle) (x : (forget.obj (fstPair P)).fst) :
    TopPair.Hom.fst (act (fstPair P) g) x = TopPair.Hom.fst (act P g) x :=
  letI := mulAction P
  letI := continuousSMul P
  (of_act_fst_apply (forget.obj P).fst ∅ (fun _ ↦ Set.mapsTo_empty _ _) g x).trans
    (smul_def P g x)

/-- On the ambient space `Y'` of `(Y', ∅)`, `Circle` acts as on the subspace of `P`. -/
@[simp]
lemma fst_act_sndPair_apply (g : Circle) (x : (forget.obj (sndPair P)).fst) :
    TopPair.Hom.fst (act (sndPair P) g) x = TopPair.Hom.snd (act P g) x :=
  letI := sndMulAction P
  letI := sndContinuousSMul P
  (of_act_fst_apply (forget.obj P).snd ∅ (fun _ ↦ Set.mapsTo_empty _ _) g x).trans
    (sndSmul_def P g x)

/-- The equivariant map of circle pairs `(Y', ∅) ⟶ (Y, ∅)` given by the embedding of `Y'`. -/
def sndPairHom : sndPair P ⟶ fstPair P :=
  letI := sndMulAction P
  letI := sndContinuousSMul P
  letI := mulAction P
  letI := continuousSMul P
  ofHom (forget.obj P).map (map_sndSmul P) (Set.mapsTo_empty _ _)

/-- The map of pairs `(Y, ∅) ⟶ (Y, Y')` given by the identity of `Y`. -/
private def fstPairHomAux : TopPair.ofSubset (∅ : Set (forget.obj P).fst) ⟶ forget.obj P :=
  TopPair.ofSubsetMap (𝟙 (forget.obj P).fst) (Set.mapsTo_empty _ _) ≫
    (TopPair.isoOfSubsetRange (forget.obj P)).inv

private lemma fst_fstPairHomAux : TopPair.Hom.fst (fstPairHomAux P) = 𝟙 (forget.obj P).fst := by
  rw [fstPairHomAux, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst,
    TopPair.isoOfSubsetRange_inv_fst]
  exact Category.comp_id _

/-- The equivariant map of circle pairs `(Y, ∅) ⟶ (Y, Y')` given by the identity of `Y`. -/
def fstPairHom : fstPair P ⟶ P :=
  homMk (fstPairHomAux P) fun g ↦ TopPair.hom_ext_of_fst _ <| by
    ext x
    -- `TopPair.Hom.fst_comp` and `TopCat.comp_app`, which `rw` cannot use here: the source of
    -- `fstPairHomAux P` is that of `act (fstPair P) g` only up to unfolding `fstPair`.
    change TopPair.Hom.fst (fstPairHomAux P) (TopPair.Hom.fst (act (fstPair P) g) x) =
      TopPair.Hom.fst (act P g) (TopPair.Hom.fst (fstPairHomAux P) x)
    rw [fst_fstPairHomAux, fst_act_fstPair_apply]
    rfl

/-- On ambient spaces, `sndPairHom P` is the embedding of the subspace of `P`. -/
lemma fst_forget_map_sndPairHom :
    TopPair.Hom.fst (forget.map (sndPairHom P)) = (forget.obj P).map := by
  let := sndMulAction P
  let := sndContinuousSMul P
  let := mulAction P
  let := continuousSMul P
  exact (congrArg TopPair.Hom.fst (forget_map_ofHom _ (map_sndSmul P) _)).trans
    (TopPair.ofSubsetMap_fst _ _)

/-- On ambient spaces, `sndPairHom P` is an embedding. -/
lemma isEmbedding_fst_forget_map_sndPairHom :
    Topology.IsEmbedding (TopPair.Hom.fst (forget.map (sndPairHom P))) := by
  rw [fst_forget_map_sndPairHom]
  exact (forget.obj P).isEmbedding_map

/-- On ambient spaces, `fstPairHom P` is the identity. -/
lemma fst_forget_map_fstPairHom :
    TopPair.Hom.fst (forget.map (fstPairHom P)) = 𝟙 (forget.obj P).fst := by
  exact (congrArg TopPair.Hom.fst (forget_map_homMk (P := fstPair P) (fstPairHomAux P) _)).trans
    (fst_fstPairHomAux P)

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

/-- In the circle pair `(Y, ∅)` of `(Y, S)` and in `ofSpace Y`, `Circle` acts by the same maps of
pairs. -/
lemma act_fstPair_of (g : Circle) :
    act (fstPair (of Y S hS)) g = act (ofSpace Y) g :=
  TopPair.hom_ext_of_fst _ <| TopCat.ext fun x ↦
    ((fst_act_fstPair_apply _ g x).trans (of_act_fst_apply Y S hS g x)).trans
      (ofSpace_act_fst_apply Y g x).symm

/-- For the circle pair `(Y, S)`, its circle pair `(Y, ∅)` is the absolute circle pair
`ofSpace Y`; on ambient spaces, the isomorphism and its inverse are the identity of `Y`
(`fst_forget_map_fstPairOfIsoOfSpace_hom_apply`, `fst_forget_map_fstPairOfIsoOfSpace_inv_apply`).
Composed with `ofSpaceHom`, it turns a continuous map `Y ⟶ Z` that commutes with the actions of
`Circle` into a morphism `fstPair (of Y S hS) ⟶ ofSpace Z`. -/
def fstPairOfIsoOfSpace : fstPair (of Y S hS) ≅ ofSpace Y where
  hom := homMk (𝟙 (TopPair.ofSubset (∅ : Set Y))) fun g ↦
    (Category.comp_id _).trans ((act_fstPair_of Y S hS g).trans (Category.id_comp _).symm)
  inv := homMk (𝟙 (TopPair.ofSubset (∅ : Set Y))) fun g ↦
    (Category.comp_id _).trans
      ((act_fstPair_of Y S hS g).symm.trans (Category.id_comp _).symm)
  hom_inv_id := forget.map_injective <| (forget.map_comp _ _).trans <|
    (congrArg₂ (· ≫ ·) (forget_map_homMk (P := fstPair (of Y S hS)) (Q := ofSpace Y) _ _)
      (forget_map_homMk (P := ofSpace Y) (Q := fstPair (of Y S hS)) _ _)).trans <|
    (Category.comp_id _).trans (forget.map_id (fstPair (of Y S hS))).symm
  inv_hom_id := forget.map_injective <| (forget.map_comp _ _).trans <|
    (congrArg₂ (· ≫ ·) (forget_map_homMk (P := ofSpace Y) (Q := fstPair (of Y S hS)) _ _)
      (forget_map_homMk (P := fstPair (of Y S hS)) (Q := ofSpace Y) _ _)).trans <|
    (Category.comp_id _).trans (forget.map_id (ofSpace Y)).symm

/-- The map of pairs underlying `fstPairOfIsoOfSpace Y S hS` is the identity of `(Y, ∅)`. -/
lemma forget_map_fstPairOfIsoOfSpace_hom :
    forget.map (fstPairOfIsoOfSpace Y S hS).hom = 𝟙 (TopPair.ofSubset (∅ : Set Y)) :=
  forget_map_homMk _ _

/-- The map of pairs underlying the inverse of `fstPairOfIsoOfSpace Y S hS` is the identity of
`(Y, ∅)`. -/
lemma forget_map_fstPairOfIsoOfSpace_inv :
    forget.map (fstPairOfIsoOfSpace Y S hS).inv = 𝟙 (TopPair.ofSubset (∅ : Set Y)) :=
  forget_map_homMk _ _

/-- On ambient spaces, `fstPairOfIsoOfSpace Y S hS` is the identity of `Y`. -/
@[simp]
lemma fst_forget_map_fstPairOfIsoOfSpace_hom_apply (x : Y) :
    TopPair.Hom.fst (forget.map (fstPairOfIsoOfSpace Y S hS).hom) x = x :=
  (congrArg (fun f ↦ TopPair.Hom.fst f x) (forget_map_fstPairOfIsoOfSpace_hom Y S hS)).trans
    (by rw [TopPair.Hom.fst_id]; exact TopCat.id_app _ x)

/-- On ambient spaces, the inverse of `fstPairOfIsoOfSpace Y S hS` is the identity of `Y`. -/
@[simp]
lemma fst_forget_map_fstPairOfIsoOfSpace_inv_apply (x : Y) :
    TopPair.Hom.fst (forget.map (fstPairOfIsoOfSpace Y S hS).inv) x = x :=
  (congrArg (fun f ↦ TopPair.Hom.fst f x) (forget_map_fstPairOfIsoOfSpace_inv Y S hS)).trans
    (by rw [TopPair.Hom.fst_id]; exact TopCat.id_app _ x)

/-- On ambient spaces, `fstPairOfIsoOfSpace Y S hS` is the identity of `Y`, read through
`ofHomeomorph` and `ofSpaceHomeomorph`. Unlike `fst_forget_map_fstPairOfIsoOfSpace_hom_apply`,
this applies to `x` typed as a point of the ambient space of `forget.obj (fstPair (of Y S hS))`. -/
@[simp]
lemma fst_forget_map_fstPairOfIsoOfSpace_hom_apply' (x : (forget.obj (fstPair (of Y S hS))).fst) :
    TopPair.Hom.fst (forget.map (fstPairOfIsoOfSpace Y S hS).hom) x =
      (ofSpaceHomeomorph Y).symm (ofHomeomorph Y S hS x) :=
  (fst_forget_map_fstPairOfIsoOfSpace_hom_apply Y S hS x).trans
    ((ofSpaceHomeomorph_symm_apply Y _).trans (ofHomeomorph_apply Y S hS x)).symm

/-- On ambient spaces, the inverse of `fstPairOfIsoOfSpace Y S hS` is the identity of `Y`, read
through `ofSpaceHomeomorph` and `ofHomeomorph`. Unlike
`fst_forget_map_fstPairOfIsoOfSpace_inv_apply`, this applies to `x` typed as a point of the
ambient space of `forget.obj (ofSpace Y)`. -/
@[simp]
lemma fst_forget_map_fstPairOfIsoOfSpace_inv_apply' (x : (forget.obj (ofSpace Y)).fst) :
    TopPair.Hom.fst (forget.map (fstPairOfIsoOfSpace Y S hS).inv) x =
      (ofHomeomorph Y S hS).symm (ofSpaceHomeomorph Y x) := by
  rw [ofHomeomorph_symm_apply, ofSpaceHomeomorph_apply]
  exact fst_forget_map_fstPairOfIsoOfSpace_inv_apply Y S hS x

end Of

end CirclePair

end SymplecticGeometry

end
