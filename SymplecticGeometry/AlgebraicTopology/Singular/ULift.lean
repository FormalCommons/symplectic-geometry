/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.Singular.Relative
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.ULift
public import SymplecticGeometry.Algebra.Category.ModuleCat.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
import TauCeti.AlgebraicTopology.Singular.ReducedRelative

/-!
# Singular homology across universes

A topological pair `P : TopPair.{v}` and a module `M : ModuleCat.{v} k` can be moved to a larger
universe by wrapping the spaces and the module in `ULift`. This file shows that relative singular
homology commutes with this change of universe: the universe lift of `Hₙ(P; M)` is
`Hₙ(P'; M')`, where `P'` is the lifted pair and `M'` the lifted module
(`TopPair.uliftSingularHomologyIso`), naturally in maps of pairs
(`TopPair.map_singularHomologyMap_comp_uliftSingularHomologyIso_hom`). With the same comparison for
the singular homology of a space (`TopCat.uliftSingularHomologyIso`, natural in the space by
`TopCat.map_homologyMap_comp_uliftSingularHomologyIso_hom`) it commutes with the connecting
morphisms of the long exact sequences
(`TopPair.map_singularHomologyδ_comp_uliftSingularHomologyIso_hom`) and with the maps from the
homology of the ambient space to relative homology
(`TopPair.map_singularHomologyπ_comp_uliftSingularHomologyIso_hom`), so that it carries the
relative class of a point to that of the corresponding point
(`TopPair.map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom`).

For a ring `k : Type`, a map `f` from the universe lift of a space `X : TopCat.{v}` to
`Y : TopCat.{max v u}` induces `TopCat.uliftSingularHomologyMap f`, from the universe lift of
`Hₙ(X; ULift.{v} k)` to `Hₙ(Y; ULift.{max v u} k)`: the comparison
`TopCat.uliftSingularHomologyIso`, the map of `f`, and the change of coefficients
`ModuleCat.uliftFunctorObjULiftIso` from `ULift.{u} (ULift.{v} k)` to `ULift.{max v u} k`. It
composes with maps of spaces on both sides
(`TopCat.map_homologyMap_comp_uliftSingularHomologyMap`,
`TopCat.uliftSingularHomologyMap_comp_homologyMap`). Likewise, a map of pairs `f` from the
universe lift of `P : TopPair.{v}` to `Q : TopPair.{max v u}` induces
`TopPair.uliftSingularHomologyMap f`, from the universe lift of `Hₙ(P; ULift.{v} k)` to
`Hₙ(Q; ULift.{max v u} k)`: the comparison
`TopPair.uliftSingularHomologyIso`, the map of `f`, and the change of coefficients
`ModuleCat.uliftFunctorObjULiftIso` from `ULift.{u} (ULift.{v} k)` to `ULift.{max v u} k`. It
composes with maps of pairs on both sides, commutes in every degree with the maps from the homology
of the ambient spaces (`TopPair.map_singularHomologyπ_comp_uliftSingularHomologyMap`) and with the
connecting maps to the homology of the subspaces
(`TopPair.uliftSingularHomologyMap_comp_singularHomologyδ`), and carries
the class of a point `x` of `P` to the class
of the image of `x` under `f`
(`TopPair.uliftSingularHomologyMap_up_singularHomology₀Section_singularHomologyπ_apply`).

The comparison is built in two steps.

* A singular simplex of the lift of a space `X` is a singular simplex of `X` followed by the
  homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`, so the singular simplicial set of the lift is the
  lift of the singular simplicial set (`TopCat.toSSetUliftIso`), and likewise for pairs
  (`TopPair.toSSetPairUliftIso`).
* The homology of simplicial sets and of their pairs commutes with the universe lift
  (`SSet.uliftHomologyIso`, `SSetPair.uliftHomologyIso`, and the compatibility of the latter with
  connecting morphisms `SSetPair.map_homologyδ_comp_uliftHomologyIso_hom`); combining it with the
  first step gives the comparisons of singular homology.

The file also describes the lift of a subspace: for `S` a subset of `X` and `T` a subset of the
lift of `X` containing the image of `S`, the lift of the subspace `S` maps to the subspace `T`
(`TopCat.uliftFunctorObjSubtypeHom`), and likewise on singular simplicial sets
(`TopCat.uliftToSSetSubtypeHom`), naturally in inclusions of subsets. The lift of the pair
`(X, S)` is the pair of the lift of `X` and the preimage of `S` under the homeomorphism from the
lift of `X` to `X` (`TopPair.uliftFunctorObjOfSubsetIso`), so that a map of pairs out of the lift
of `(X, S)` can be written as this isomorphism followed by `TopPair.ofSubsetMap`.

## Main definitions

* `TopCat.uliftFunctorObjULiftIso`: the universe lift of `ULift.{v} X` as `ULift.{max v u} X`.
* `TopPair.uliftFunctor`: the universe lift of topological pairs.
* `TopPair.uliftFunctorObjOfSubsetIso`: the lift of the pair of a space and a subset, as the pair
  of the lifted space and a subset.
* `TopCat.uliftFunctorObjSubtypeHom`, `TopCat.uliftToSSetSubtypeHom`: the maps from the lift of
  a subspace, and from the lift of its singular simplicial set, to a subspace of the lift.
* `TopCat.uliftSingularHomologyIso`, `TopPair.uliftSingularHomologyIso`: the comparison for
  singular homology and for relative singular homology.
* `TopCat.uliftSingularHomologyMap`: the map on singular homology with coefficients `ULift k` of
  a map out of a universe lift.
* `TopPair.uliftSingularHomologyMap`: the map on relative singular homology with coefficients
  `ULift k` of a map of pairs out of a universe lift.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace TopCat

/-- The singular simplicial set of the universe lift of a space `X` is the universe lift of the
singular simplicial set of `X`: a singular simplex of the lift is a singular simplex of `X`
followed by the homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`. -/
def toSSetUliftIso (X : TopCat.{v}) :
    toSSet.obj (uliftFunctor.{u}.obj X) ≅ SSet.uliftFunctor.{u}.obj (toSSet.obj X) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    (((uliftFunctor.{u}.obj X).toSSetObjEquiv n).trans
      (((Homeomorph.refl _).continuousMapCongr X.uliftFunctorObjHomeo.{u}.symm).trans
        ((X.toSSetObjEquiv n).symm.trans Equiv.ulift.symm))))
    (fun _ ↦ (rfl))

/-- On singular simplices, `TopCat.toSSetUliftIso` composes a simplex of the lift of `X` with the
homeomorphism `TopCat.uliftFunctor.obj X ≃ₜ X`. -/
@[simp]
lemma toSSetUliftIso_hom_app_apply (X : TopCat.{v}) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj (uliftFunctor.{u}.obj X)).obj n) :
    dsimp% ((toSSetUliftIso X).hom.app n) σ =
      (toSSet.obj X).uliftFunctorObjEquiv n ((X.toSSetObjEquiv n).symm
        (X.uliftFunctorObjHomeo.{u}.symm.toContinuousMap.comp
          ((uliftFunctor.{u}.obj X).toSSetObjEquiv n σ))) :=
  ULift.ext (SSet.uliftFunctorObjEquiv_down ..).symm

/-- On singular simplices, the inverse of `TopCat.toSSetUliftIso` composes a simplex of `X` with
the homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`. -/
@[simp]
lemma toSSetUliftIso_inv_app_apply (X : TopCat.{v}) (n : SimplexCategoryᵒᵖ)
    (σ : (SSet.uliftFunctor.{u}.obj (toSSet.obj X)).obj n) :
    dsimp% ((toSSetUliftIso X).inv.app n) σ =
      ((uliftFunctor.{u}.obj X).toSSetObjEquiv n).symm
        (X.uliftFunctorObjHomeo.{u}.toContinuousMap.comp
          (X.toSSetObjEquiv n (((toSSet.obj X).uliftFunctorObjEquiv n).symm σ))) := by
  rw [SSet.uliftFunctorObjEquiv_symm_eq_down]
  rfl

/-- The comparison `TopCat.toSSetUliftIso` is natural in the space. -/
@[reassoc]
lemma toSSet_map_uliftFunctor_map_comp_toSSetUliftIso_hom {X Y : TopCat.{v}} (f : X ⟶ Y) :
    toSSet.map (uliftFunctor.{u}.map f) ≫ (toSSetUliftIso Y).hom =
      (toSSetUliftIso X).hom ≫ SSet.uliftFunctor.map (toSSet.map f) :=
  (rfl)

/-- The inverse of the comparison `TopCat.toSSetUliftIso` is natural in the space. -/
@[reassoc]
lemma uliftFunctor_map_toSSet_map_comp_toSSetUliftIso_inv {X Y : TopCat.{v}} (f : X ⟶ Y) :
    SSet.uliftFunctor.map (toSSet.map f) ≫ (toSSetUliftIso Y).inv =
      (toSSetUliftIso X).inv ≫ toSSet.map (uliftFunctor.{u}.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, toSSet_map_uliftFunctor_map_comp_toSSetUliftIso_hom,
    Iso.inv_hom_id_assoc]

/-- The universe lift of the space `ULift.{v} X` is the space `ULift.{max v u} X`: the
homeomorphism that unwraps twice and wraps once. This is the counterpart for spaces of
`ModuleCat.uliftFunctorObjULiftIso`. -/
def uliftFunctorObjULiftIso (X : Type w) [TopologicalSpace X] :
    uliftFunctor.{u}.obj (of (ULift.{v} X)) ≅ of (ULift.{max v u} X) :=
  isoOfHomeo (((of (ULift.{v} X)).uliftFunctorObjHomeo.{u}.symm.trans Homeomorph.ulift).trans
    Homeomorph.ulift.symm)

/-- The definition of `TopCat.uliftFunctorObjULiftIso`. -/
lemma uliftFunctorObjULiftIso_def (X : Type w) [TopologicalSpace X] :
    uliftFunctorObjULiftIso.{w, v, u} X =
      isoOfHomeo (((of (ULift.{v} X)).uliftFunctorObjHomeo.{u}.symm.trans
        Homeomorph.ulift).trans Homeomorph.ulift.symm) :=
  (rfl)

/-- `TopCat.uliftFunctorObjULiftIso` sends a point of the lift of `ULift.{v} X` to the point of
`ULift.{max v u} X` over the same point of `X`. -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `TopCat.of` objects that elaboration gives, the lemma would never fire.
@[simp]
lemma uliftFunctorObjULiftIso_hom_apply (X : Type w) [TopologicalSpace X]
    (x : uliftFunctor.{u}.obj (of (ULift.{v} X))) :
    DFunLike.coe (F := C(uliftFunctor.{u}.obj (of (ULift.{v} X)), ULift.{max v u} X))
      (β := fun _ ↦ ULift.{max v u} X)
      (ConcreteCategory.hom (uliftFunctorObjULiftIso.{w, v, u} X).hom) x =
      ULift.up ((of (ULift.{v} X)).uliftFunctorObjHomeo.symm x).down :=
  (rfl)

/-- The inverse of `TopCat.uliftFunctorObjULiftIso` sends a point of `ULift.{max v u} X` to the
point of the lift of `ULift.{v} X` over the same point of `X`. -/
-- The types of the coercion are given as `simp` reduces them, as for
-- `TopCat.uliftFunctorObjULiftIso_hom_apply`.
@[simp]
lemma uliftFunctorObjULiftIso_inv_apply (X : Type w) [TopologicalSpace X]
    (y : ULift.{max v u} X) :
    DFunLike.coe (F := C(ULift.{max v u} X, uliftFunctor.{u}.obj (of (ULift.{v} X))))
      (α := ULift.{max v u} X)
      (ConcreteCategory.hom (uliftFunctorObjULiftIso.{w, v, u} X).inv) y =
      (of (ULift.{v} X)).uliftFunctorObjHomeo (ULift.up y.down) :=
  (rfl)

section Subtype

variable {X : TopCat.{v}}

/-- The homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X` maps a subset `S` of `X` into the preimage of
`S` under its inverse. -/
lemma mapsTo_uliftFunctorObjHomeo_preimage_symm (S : Set X) :
    Set.MapsTo X.uliftFunctorObjHomeo.{u} S (X.uliftFunctorObjHomeo.symm ⁻¹' S) :=
  fun _ hx ↦ by rwa [Set.mem_preimage, Homeomorph.symm_apply_apply]

/-- For a subset `S` of a space `X` and a subset `T` of the universe lift of `X` containing the
image of `S`, the map from the universe lift of the subspace `S` to the subspace `T` that the
homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X` induces. -/
def uliftFunctorObjSubtypeHom {S : Set X} {T : Set (uliftFunctor.{u}.obj X)}
    (h : Set.MapsTo X.uliftFunctorObjHomeo S T) : uliftFunctor.{u}.obj (of S) ⟶ of T :=
  ofHom ⟨fun x ↦ ⟨X.uliftFunctorObjHomeo ((of S).uliftFunctorObjHomeo.symm x).val,
    h ((of S).uliftFunctorObjHomeo.symm x).property⟩, by fun_prop⟩

/-- On points, `TopCat.uliftFunctorObjSubtypeHom` sends the lift of a point of `S` to the lift of
that point, as a point of `T`.

The left side names the type of continuous maps `C(_, T)` explicitly: written as
`uliftFunctorObjSubtypeHom h x`, its key for `simp` keeps the carrier of `TopCat.of T`, which
the same term in a goal reduces to `T`, and `simp` would never use the lemma. -/
@[simp]
lemma uliftFunctorObjSubtypeHom_apply {S : Set X} {T : Set (uliftFunctor.{u}.obj X)}
    (h : Set.MapsTo X.uliftFunctorObjHomeo S T) (x : uliftFunctor.{u}.obj (of S)) :
    @DFunLike.coe C(uliftFunctor.{u}.obj (of S), T) _ _ _
        (ConcreteCategory.hom (uliftFunctorObjSubtypeHom h)) x =
      ⟨X.uliftFunctorObjHomeo ((of S).uliftFunctorObjHomeo.symm x).val,
        h ((of S).uliftFunctorObjHomeo.symm x).property⟩ :=
  (rfl)

/-- The map `TopCat.uliftFunctorObjSubtypeHom` followed by the inclusion of `T` is the universe
lift of the inclusion of `S`. -/
@[reassoc (attr := simp)]
lemma uliftFunctorObjSubtypeHom_comp_subtypeVal {S : Set X} {T : Set (uliftFunctor.{u}.obj X)}
    (h : Set.MapsTo X.uliftFunctorObjHomeo S T) :
    uliftFunctorObjSubtypeHom h ≫ ofHom (ContinuousMap.subtypeVal T) =
      uliftFunctor.{u}.map (ofHom (ContinuousMap.subtypeVal S)) :=
  (rfl)

/-- The maps `TopCat.uliftFunctorObjSubtypeHom` are natural in inclusions of subsets. -/
@[reassoc]
lemma uliftFunctor_map_inclusion_comp_uliftFunctorObjSubtypeHom {S S' : Set X}
    {T T' : Set (uliftFunctor.{u}.obj X)} (hS : S ⊆ S') (hT : T ⊆ T')
    (h : Set.MapsTo X.uliftFunctorObjHomeo S T) (h' : Set.MapsTo X.uliftFunctorObjHomeo S' T') :
    uliftFunctor.{u}.map (ofHom (ContinuousMap.inclusion hS)) ≫ uliftFunctorObjSubtypeHom h' =
      uliftFunctorObjSubtypeHom h ≫ ofHom (ContinuousMap.inclusion hT) :=
  (rfl)

/-- The map from the universe lift of the singular simplicial set of a subspace `S` of `X` to the
singular simplicial set of a subspace `T` of the lift of `X` containing the image of `S`:
the inverse of the comparison `TopCat.toSSetUliftIso` followed by the singular map of
`TopCat.uliftFunctorObjSubtypeHom`. -/
def uliftToSSetSubtypeHom {S : Set X} {T : Set (uliftFunctor.{u}.obj X)}
    (h : Set.MapsTo X.uliftFunctorObjHomeo S T) :
    SSet.uliftFunctor.{u}.obj (toSSet.obj (of S)) ⟶ toSSet.obj (of T) :=
  (toSSetUliftIso (of S)).inv ≫ toSSet.map (uliftFunctorObjSubtypeHom h)

/-- The definition of `TopCat.uliftToSSetSubtypeHom`. -/
lemma uliftToSSetSubtypeHom_def {S : Set X} {T : Set (uliftFunctor.{u}.obj X)}
    (h : Set.MapsTo X.uliftFunctorObjHomeo S T) :
    uliftToSSetSubtypeHom h =
      (toSSetUliftIso (of S)).inv ≫ toSSet.map (uliftFunctorObjSubtypeHom h) :=
  (rfl)

/-- The map `TopCat.uliftToSSetSubtypeHom` followed by the singular map of the inclusion of `T` is
the inverse of `TopCat.toSSetUliftIso` followed by the singular map of the universe lift of the
inclusion of `S`. -/
@[reassoc (attr := simp)]
lemma uliftToSSetSubtypeHom_comp_toSSet_map_subtypeVal {S : Set X}
    {T : Set (uliftFunctor.{u}.obj X)} (h : Set.MapsTo X.uliftFunctorObjHomeo S T) :
    uliftToSSetSubtypeHom h ≫ toSSet.map (ofHom (ContinuousMap.subtypeVal T)) =
      (toSSetUliftIso (of S)).inv ≫
        toSSet.map (uliftFunctor.{u}.map (ofHom (ContinuousMap.subtypeVal S))) := by
  rw [uliftToSSetSubtypeHom_def, Category.assoc, ← Functor.map_comp,
    uliftFunctorObjSubtypeHom_comp_subtypeVal]

/-- The maps `TopCat.uliftToSSetSubtypeHom` are natural in inclusions of subsets. -/
@[reassoc]
lemma uliftFunctor_map_toSSet_map_inclusion_comp_uliftToSSetSubtypeHom {S S' : Set X}
    {T T' : Set (uliftFunctor.{u}.obj X)} (hS : S ⊆ S') (hT : T ⊆ T')
    (h : Set.MapsTo X.uliftFunctorObjHomeo S T) (h' : Set.MapsTo X.uliftFunctorObjHomeo S' T') :
    SSet.uliftFunctor.{u}.map (toSSet.map (ofHom (ContinuousMap.inclusion hS))) ≫
        uliftToSSetSubtypeHom h' =
      uliftToSSetSubtypeHom h ≫ toSSet.map (ofHom (ContinuousMap.inclusion hT)) := by
  rw [uliftToSSetSubtypeHom_def, uliftToSSetSubtypeHom_def,
    uliftFunctor_map_toSSet_map_comp_toSSetUliftIso_inv_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp,
    uliftFunctor_map_inclusion_comp_uliftFunctorObjSubtypeHom hS hT h h']

end Subtype

end TopCat

namespace TopPair

/-- The universe lift of a topological pair: both spaces are lifted by `TopCat.uliftFunctor`. -/
-- Reducible and exposed, so that the sides of a lifted pair are, also for `rw` and `simp`, the
-- lifted sides, as the comparisons of chains and of singular simplicial sets need.
@[expose, reducible]
def uliftFunctor : TopPair.{v} ⥤ TopPair.{max v u} where
  obj P := TopPair.of (TopCat.uliftFunctor.{u}.map P.map)
    (P.fst.uliftFunctorObjHomeo.isEmbedding.comp
      (P.isEmbedding_map.comp P.snd.uliftFunctorObjHomeo.symm.isEmbedding))
  map f := TopPair.ofHom (TopCat.uliftFunctor.map (Hom.fst f)) (TopCat.uliftFunctor.map (Hom.snd f))
    ((Functor.map_comp ..).symm.trans ((congrArg TopCat.uliftFunctor.{u}.map (Arrow.w f.hom)).trans
      (Functor.map_comp ..)))

/-- On the ambient spaces, the universe lift of a map of pairs is the universe lift of its map. -/
lemma uliftFunctor_map_fst {P Q : TopPair.{v}} (f : P ⟶ Q) :
    Hom.fst (uliftFunctor.{v, u}.map f) = TopCat.uliftFunctor.map (Hom.fst f) :=
  (rfl)

section OfSubset

variable {X : TopCat.{v}} (S : Set X)

/-- The universe lift of the pair `(X, S)` of a space and a subset is the pair of the lift of `X`
and the preimage of `S` under the homeomorphism `TopCat.uliftFunctor.obj X ≃ₜ X`: the identity
of the lifted space, with `TopCat.uliftFunctorObjSubtypeHom` on the subspaces. -/
def uliftFunctorObjOfSubsetIso :
    uliftFunctor.{v, u}.obj (ofSubset S) ≅ ofSubset (X.uliftFunctorObjHomeo.{u}.symm ⁻¹' S) where
  hom := TopPair.ofHom (𝟙 _)
    (TopCat.uliftFunctorObjSubtypeHom (TopCat.mapsTo_uliftFunctorObjHomeo_preimage_symm S))
    (by ext; rfl)
  inv := TopPair.ofHom (𝟙 _)
    (TopCat.ofHom ⟨fun y ↦ (TopCat.of S).uliftFunctorObjHomeo ⟨X.uliftFunctorObjHomeo.symm y.val,
      y.property⟩, by fun_prop⟩)
    (by ext; rfl)
  hom_inv_id := hom_ext_of_fst _ (Category.id_comp _)
  inv_hom_id := hom_ext_of_fst _ (Category.id_comp _)

/-- On the ambient spaces, `TopPair.uliftFunctorObjOfSubsetIso` is the identity. -/
@[simp]
lemma uliftFunctorObjOfSubsetIso_hom_fst :
    Hom.fst (uliftFunctorObjOfSubsetIso.{v, u} S).hom = 𝟙 _ :=
  (rfl)

/-- On the subspaces, `TopPair.uliftFunctorObjOfSubsetIso` is
`TopCat.uliftFunctorObjSubtypeHom`. -/
lemma uliftFunctorObjOfSubsetIso_hom_snd :
    Hom.snd (uliftFunctorObjOfSubsetIso.{v, u} S).hom =
      TopCat.uliftFunctorObjSubtypeHom (TopCat.mapsTo_uliftFunctorObjHomeo_preimage_symm S) :=
  (rfl)

/-- On the ambient spaces, the inverse of `TopPair.uliftFunctorObjOfSubsetIso` is the
identity. -/
@[simp]
lemma uliftFunctorObjOfSubsetIso_inv_fst :
    Hom.fst (uliftFunctorObjOfSubsetIso.{v, u} S).inv = 𝟙 _ :=
  (rfl)

/-- On the ambient spaces, `TopPair.uliftFunctorObjOfSubsetIso` is the identity. -/
lemma uliftFunctorObjOfSubsetIso_hom_fst_apply (x : TopCat.uliftFunctor.{u}.obj X) :
    Hom.fst (uliftFunctorObjOfSubsetIso S).hom x = x :=
  (rfl)

/-- On the subspaces, `TopPair.uliftFunctorObjOfSubsetIso` sends the lift of a point of `S` to
the lift of that point. -/
lemma coe_uliftFunctorObjOfSubsetIso_hom_snd_apply
    (x : TopCat.uliftFunctor.{u}.obj (TopCat.of S)) :
    (Hom.snd (uliftFunctorObjOfSubsetIso S).hom x).val =
      X.uliftFunctorObjHomeo ((TopCat.of S).uliftFunctorObjHomeo.symm x).val :=
  (rfl)

/-- On the ambient spaces, the inverse of `TopPair.uliftFunctorObjOfSubsetIso` is the
identity. -/
lemma uliftFunctorObjOfSubsetIso_inv_fst_apply (x : TopCat.uliftFunctor.{u}.obj X) :
    Hom.fst (uliftFunctorObjOfSubsetIso S).inv x = x :=
  (rfl)

/-- On the subspaces, the inverse of `TopPair.uliftFunctorObjOfSubsetIso` sends a point `y` of
the preimage of `S` to the lift of the point of `S` that `y` lifts. -/
lemma uliftFunctorObjOfSubsetIso_inv_snd_apply
    (y : (X.uliftFunctorObjHomeo.{u}.symm ⁻¹' S : Set (TopCat.uliftFunctor.{u}.obj X))) :
    Hom.snd (uliftFunctorObjOfSubsetIso S).inv y =
      (TopCat.of S).uliftFunctorObjHomeo ⟨X.uliftFunctorObjHomeo.symm y.val, y.property⟩ :=
  (rfl)

end OfSubset

/-- The singular pair of the universe lift of a topological pair `P` is the universe lift of the
singular pair of `P`. -/
def toSSetPairUliftIso (P : TopPair.{v}) :
    toSSetPair.obj (uliftFunctor.{v, u}.obj P) ≅
      SSetPair.uliftFunctor.{v, u}.obj (toSSetPair.obj P) :=
  MorphismProperty.Comma.isoMk (TopCat.toSSetUliftIso P.snd) (TopCat.toSSetUliftIso P.fst)
    (TopCat.toSSet_map_uliftFunctor_map_comp_toSSetUliftIso_hom P.map).symm

/-- The comparison `TopPair.toSSetPairUliftIso` is natural in the pair. -/
@[reassoc]
lemma toSSetPair_map_uliftFunctor_map_comp_toSSetPairUliftIso_hom {P Q : TopPair.{v}}
    (f : P ⟶ Q) :
    toSSetPair.map (uliftFunctor.{v, u}.map f) ≫ (toSSetPairUliftIso Q).hom =
      (toSSetPairUliftIso P).hom ≫ SSetPair.uliftFunctor.map (toSSetPair.map f) :=
  (rfl)

/-- The inverse of the comparison `TopPair.toSSetPairUliftIso` is natural in the pair. -/
@[reassoc]
lemma uliftFunctor_map_toSSetPair_map_comp_toSSetPairUliftIso_inv {P Q : TopPair.{v}}
    (f : P ⟶ Q) :
    SSetPair.uliftFunctor.map (toSSetPair.map f) ≫ (toSSetPairUliftIso Q).inv =
      (toSSetPairUliftIso P).inv ≫ toSSetPair.map (uliftFunctor.{v, u}.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    toSSetPair_map_uliftFunctor_map_comp_toSSetPairUliftIso_hom, Iso.inv_hom_id_assoc]

variable {k : Type w} [Ring k]

/-- **Relative singular homology across universes.** The universe lift of the relative singular
homology of a pair `P : TopPair.{v}` with coefficients in `M : ModuleCat.{v} k` is the relative
singular homology of the universe lift of `P` with coefficients in the universe lift of `M`. -/
def uliftSingularHomologyIso (P : TopPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj (P.singularHomology M n) ≅
      (uliftFunctor.{v, u}.obj P).singularHomology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (toSSetPair.obj P).uliftHomologyIso M n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (((SSetPair.chainComplexFunctor _).obj _).mapIso (toSSetPairUliftIso P).symm)

/-- The comparison `TopPair.uliftSingularHomologyIso` is the comparison `SSetPair.uliftHomologyIso`
for the singular pair of `P`, followed by the map on relative homology of the inverse of
`TopPair.toSSetPairUliftIso`. -/
lemma uliftSingularHomologyIso_hom (P : TopPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (P.uliftSingularHomologyIso M n).hom =
      ((toSSetPair.obj P).uliftHomologyIso M n).hom ≫
        SSetPair.homologyMap (toSSetPairUliftIso P).inv ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (rfl)

/-- The comparison `TopPair.uliftSingularHomologyIso` is natural in maps of pairs. -/
@[reassoc]
lemma map_singularHomologyMap_comp_uliftSingularHomologyIso_hom {P Q : TopPair.{v}} (f : P ⟶ Q)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (TopPair.singularHomologyMap f M n) ≫
        (Q.uliftSingularHomologyIso M n).hom =
      (P.uliftSingularHomologyIso M n).hom ≫
        TopPair.singularHomologyMap (uliftFunctor.{v, u}.map f) _ n := by
  rw [uliftSingularHomologyIso_hom, uliftSingularHomologyIso_hom, TopPair.singularHomologyMap,
    TopPair.singularHomologyMap, Category.assoc,
    SSetPair.map_homologyMap_comp_uliftHomologyIso_hom_assoc, ← SSetPair.homologyMap_comp,
    ← SSetPair.homologyMap_comp, uliftFunctor_map_toSSetPair_map_comp_toSSetPairUliftIso_inv]

end TopPair

namespace TopCat

variable {k : Type w} [Ring k]

/-- **Singular homology across universes.** The universe lift of the singular homology of a space
`X : TopCat.{v}` with coefficients in `M : ModuleCat.{v} k` is the singular homology of the
universe lift of `X` with coefficients in the universe lift of `M`. -/
def uliftSingularHomologyIso (X : TopCat.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj ((toSSet.obj X).homology M n) ≅
      (toSSet.obj (uliftFunctor.{u}.obj X)).homology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (toSSet.obj X).uliftHomologyIso M n ≪≫
    (SSet.homologyFunctor ((ModuleCat.uliftFunctor.{u} k).obj M) n).mapIso
      (toSSetUliftIso X).symm

/-- The comparison `TopCat.uliftSingularHomologyIso` is the comparison `SSet.uliftHomologyIso` for
the singular simplicial set of `X`, followed by the map on homology of the inverse of
`TopCat.toSSetUliftIso`. -/
lemma uliftSingularHomologyIso_hom (X : TopCat.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (X.uliftSingularHomologyIso M n).hom =
      ((toSSet.obj X).uliftHomologyIso M n).hom ≫
        SSet.homologyMap (toSSetUliftIso X).inv ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (rfl)

/-- The comparison `TopCat.uliftSingularHomologyIso` is natural in the space. -/
@[reassoc]
lemma map_homologyMap_comp_uliftSingularHomologyIso_hom {X Y : TopCat.{v}} (f : X ⟶ Y)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (SSet.homologyMap (toSSet.map f) M n) ≫
        (Y.uliftSingularHomologyIso M n).hom =
      (X.uliftSingularHomologyIso M n).hom ≫
        SSet.homologyMap (toSSet.map (uliftFunctor.{u}.map f)) _ n := by
  rw [uliftSingularHomologyIso_hom, uliftSingularHomologyIso_hom, Category.assoc,
    SSet.map_homologyMap_comp_uliftHomologyIso_hom_assoc, ← SSet.homologyMap_comp,
    ← SSet.homologyMap_comp, uliftFunctor_map_toSSet_map_comp_toSSetUliftIso_inv]

/-- The comparison `TopCat.uliftSingularHomologyIso` sends the universe lift of the class of a
point `x` of `X` to the class of the corresponding point of the lift of `X`. -/
lemma map_singularHomology₀Section_comp_uliftSingularHomologyIso_hom (X : TopCat.{v})
    (M : ModuleCat.{v} k) (x : X) :
    (ModuleCat.uliftFunctor.{u} k).map (TauCeti.singularHomology₀Section M x) ≫
        (X.uliftSingularHomologyIso M 0).hom =
      TauCeti.singularHomology₀Section ((ModuleCat.uliftFunctor.{u} k).obj M)
        (X.uliftFunctorObjHomeo.{u} x) := by
  rw [uliftSingularHomologyIso_hom, TauCeti.singularHomology₀Section_def,
    TauCeti.singularHomology₀Section_def]
  -- Singular homology is the homology of the singular simplicial set only up to unfolding, so the
  -- simplicial statements are composed as terms.
  refine (SSet.map_ιHomology₀_comp_uliftHomologyIso_hom_assoc (toSSet.obj X) M _ _).trans
    ((SSet.ιHomology₀_homologyMap _ _ _).trans (congrArg _ (toSSetObj₀Equiv.injective ?_)))
  simp [toSSetObj₀Equiv_apply, toSSetObj₀Equiv_symm_apply]

/-- `TopCat.map_singularHomology₀Section_comp_uliftSingularHomologyIso_hom` followed by a
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
lemma map_singularHomology₀Section_comp_uliftSingularHomologyIso_hom_assoc (X : TopCat.{v})
    (M : ModuleCat.{v} k) (x : X) {Z : ModuleCat.{max v u} k} (h : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} k).map (TauCeti.singularHomology₀Section M x) ≫
        (X.uliftSingularHomologyIso M 0).hom ≫ h =
      TauCeti.singularHomology₀Section ((ModuleCat.uliftFunctor.{u} k).obj M)
        (X.uliftFunctorObjHomeo.{u} x) ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    eq_whisker (map_singularHomology₀Section_comp_uliftSingularHomologyIso_hom X M x) h

section ULiftCoefficients

variable {k : Type} [Ring k] {X X' : TopCat.{v}} {Y Y' : TopCat.{max v u}}

/-- The map on singular homology with coefficients `ULift k` of a map `f : uliftFunctor.obj X ⟶ Y`
out of the universe lift of a space `X : TopCat.{v}`: from the universe lift of
`Hₙ(X; ULift.{v} k)` to `Hₙ(Y; ULift.{max v u} k)`, it is the comparison
`TopCat.uliftSingularHomologyIso`, the map of `f`, and the change of coefficients
`ModuleCat.uliftFunctorObjULiftIso` from `ULift.{u} (ULift.{v} k)` to `ULift.{max v u} k`. For
`f` the map of `TopCat.uliftFunctorObjULiftIso`, it compares the singular homology of
`ULift.{v} Z` and of `ULift.{max v u} Z` for a space `Z : Type`. -/
def uliftSingularHomologyMap (f : uliftFunctor.{u}.obj X ⟶ Y) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj ((toSSet.obj X).homology (ModuleCat.of k (ULift.{v} k)) n) ⟶
      (toSSet.obj Y).homology (ModuleCat.of k (ULift.{max v u} k)) n :=
  (X.uliftSingularHomologyIso (ModuleCat.of k (ULift.{v} k)) n).hom ≫
    SSet.homologyMap (toSSet.map f) _ n ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} k) n).map
        (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom).app Y

/-- The definition of `TopCat.uliftSingularHomologyMap`. -/
lemma uliftSingularHomologyMap_def (f : uliftFunctor.{u}.obj X ⟶ Y) (n : ℕ) :
    uliftSingularHomologyMap f n =
      (X.uliftSingularHomologyIso (ModuleCat.of k (ULift.{v} k)) n).hom ≫
        SSet.homologyMap (toSSet.map f) _ n ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} k) n).map
            (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom).app Y :=
  (rfl)

/-- `TopCat.uliftSingularHomologyMap` after the universe lift of the map in homology of a map
`g : X ⟶ X'` is the map of the universe lift of `g` followed by `f`. -/
@[reassoc]
lemma map_homologyMap_comp_uliftSingularHomologyMap (g : X ⟶ X')
    (f : uliftFunctor.{u}.obj X' ⟶ Y) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map
        (SSet.homologyMap (toSSet.map g) (ModuleCat.of k (ULift.{v} k)) n) ≫
      uliftSingularHomologyMap f n =
        uliftSingularHomologyMap (uliftFunctor.{u}.map g ≫ f) n := by
  rw [uliftSingularHomologyMap_def, uliftSingularHomologyMap_def, Functor.map_comp,
    SSet.homologyMap_comp]
  -- The homology of the singular simplicial set of the lift of `X'` is spelled in two ways in
  -- the composite, so the naturality square is composed as a term.
  exact (map_homologyMap_comp_uliftSingularHomologyIso_hom_assoc g _ n _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

/-- `TopCat.uliftSingularHomologyMap` followed by the map in homology of a map `h : Y ⟶ Y'` is
the map of `f` followed by `h`. -/
@[reassoc]
lemma uliftSingularHomologyMap_comp_homologyMap (f : uliftFunctor.{u}.obj X ⟶ Y) (h : Y ⟶ Y')
    (n : ℕ) :
    uliftSingularHomologyMap f n ≫
        SSet.homologyMap (toSSet.map h) (ModuleCat.of k (ULift.{max v u} k)) n =
      uliftSingularHomologyMap (f ≫ h) n := by
  rw [uliftSingularHomologyMap_def, uliftSingularHomologyMap_def, Functor.map_comp,
    SSet.homologyMap_comp]
  -- The homology of the singular simplicial set of `Y` is spelled in two ways in the composite,
  -- as the target of the map of `f` and as the source of the change of coefficients, so the
  -- naturality square of the latter is composed as a term.
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (NatTrans.naturality _ h).symm

end ULiftCoefficients

end TopCat

namespace TopPair

variable {k : Type w} [Ring k]

/-- The comparison `TopPair.uliftSingularHomologyIso` commutes with the connecting morphisms of
the long exact sequences of the pairs, the singular homology of the subspaces being compared by
`TopCat.uliftSingularHomologyIso`. -/
lemma map_singularHomologyδ_comp_uliftSingularHomologyIso_hom (P : TopPair.{v})
    (M : ModuleCat.{v} k) (n m : ℕ) (h : m + 1 = n) :
    (ModuleCat.uliftFunctor.{u} k).map (P.singularHomologyδ M n m h) ≫
        (TopCat.uliftSingularHomologyIso.{w, v, u} P.snd M m).hom =
      (P.uliftSingularHomologyIso M n).hom ≫
        (uliftFunctor.{v, u}.obj P).singularHomologyδ _ n m h := by
  rw [TopCat.uliftSingularHomologyIso_hom, uliftSingularHomologyIso_hom, Category.assoc,
    ← SSetPair.homologyδ_naturality (h := h)]
  exact SSetPair.map_homologyδ_comp_uliftHomologyIso_hom_assoc _ M n m h _

/-- `TopPair.map_singularHomologyδ_comp_uliftSingularHomologyIso_hom` followed by a
morphism `h'`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h'`.
lemma map_singularHomologyδ_comp_uliftSingularHomologyIso_hom_assoc (P : TopPair.{v})
    (M : ModuleCat.{v} k) (n m : ℕ) (h : m + 1 = n) {Z : ModuleCat.{max v u} k} (h' : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} k).map (P.singularHomologyδ M n m h) ≫
        (TopCat.uliftSingularHomologyIso.{w, v, u} P.snd M m).hom ≫ h' =
      (P.uliftSingularHomologyIso M n).hom ≫
        (uliftFunctor.{v, u}.obj P).singularHomologyδ _ n m h ≫ h' := by
  apply reassoc_of% @map_singularHomologyδ_comp_uliftSingularHomologyIso_hom

/-- The comparison `TopPair.uliftSingularHomologyIso` commutes with the maps from the singular
homology of the ambient space to relative singular homology, the former being compared by
`TopCat.uliftSingularHomologyIso`. -/
lemma map_singularHomologyπ_comp_uliftSingularHomologyIso_hom (P : TopPair.{v})
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (P.singularHomologyπ M n) ≫
        (P.uliftSingularHomologyIso M n).hom =
      (TopCat.uliftSingularHomologyIso.{w, v, u} P.fst M n).hom ≫
        (uliftFunctor.{v, u}.obj P).singularHomologyπ _ n := by
  rw [uliftSingularHomologyIso_hom, TopCat.uliftSingularHomologyIso_hom,
    SSetPair.map_homologyπ_comp_uliftHomologyIso_hom_assoc]
  -- The homology of the singular simplicial set of the lifted ambient space is its singular
  -- homology only up to unfolding, so the naturality square is composed as a term.
  exact (congrArg (_ ≫ ·)
    (SSetPair.homologyπ_naturality (toSSetPairUliftIso P).inv _ n).symm).trans
    (Category.assoc _ _ _).symm

/-- `map_singularHomologyπ_comp_uliftSingularHomologyIso_hom` followed by a
further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma map_singularHomologyπ_comp_uliftSingularHomologyIso_hom_assoc (P : TopPair.{v})
    (M : ModuleCat.{v} k) (n : ℕ) {Z : _} (g' : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} k).map (P.singularHomologyπ M n) ≫
        (P.uliftSingularHomologyIso M n).hom ≫ g' =
      (TopCat.uliftSingularHomologyIso.{w, v, u} P.fst M n).hom ≫
        (uliftFunctor.{v, u}.obj P).singularHomologyπ _ n ≫ g' := by
  apply reassoc_of% @map_singularHomologyπ_comp_uliftSingularHomologyIso_hom

/-- The comparison `TopPair.uliftSingularHomologyIso` carries the universe lift of the class in
`H₀(P; M)` of a point `x` of the ambient space to the class in `H₀(P'; M')` of the point of the
lifted ambient space that corresponds to `x`, where `P'` is the lifted pair and `M'` the lifted
module. -/
lemma map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom
    (P : TopPair.{v}) (M : ModuleCat.{v} k) (x : P.fst) :
    (ModuleCat.uliftFunctor.{u} k).map
        (TauCeti.singularHomology₀Section M x ≫ P.singularHomologyπ M 0) ≫
        (P.uliftSingularHomologyIso M 0).hom =
      TauCeti.singularHomology₀Section ((ModuleCat.uliftFunctor.{u} k).obj M)
          (P.fst.uliftFunctorObjHomeo.{u} x) ≫
        (uliftFunctor.{v, u}.obj P).singularHomologyπ _ 0 := by
  -- The singular homology of the ambient space is the source of `P.singularHomologyπ` only up to
  -- unfolding, so the two steps are composed as terms.
  refine (Functor.map_comp_assoc (ModuleCat.uliftFunctor.{u} k)
    (TauCeti.singularHomology₀Section M x) (P.singularHomologyπ M 0) _).trans
    (((congrArg (_ ≫ ·)
      (map_singularHomologyπ_comp_uliftSingularHomologyIso_hom P M 0)).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (TopCat.map_singularHomology₀Section_comp_uliftSingularHomologyIso_hom.{w, v, u} P.fst M x))

/-- `map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom` followed by a
further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom_assoc
    (P : TopPair.{v}) (M : ModuleCat.{v} k) (x : P.fst) {Z : _} (g' : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} k).map
        (TauCeti.singularHomology₀Section M x ≫ P.singularHomologyπ M 0) ≫
        (P.uliftSingularHomologyIso M 0).hom ≫ g' =
      TauCeti.singularHomology₀Section ((ModuleCat.uliftFunctor.{u} k).obj M)
          (P.fst.uliftFunctorObjHomeo.{u} x) ≫
        (uliftFunctor.{v, u}.obj P).singularHomologyπ _ 0 ≫ g' := by
  apply reassoc_of%
    @map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom

section ULiftCoefficients

variable {k : Type} [Ring k] {P P' : TopPair.{v}} {Q Q' : TopPair.{max v u}}

/-- The map on relative singular homology with coefficients `ULift k` of a map of pairs
`f : TopPair.uliftFunctor.obj P ⟶ Q` out of the universe lift of `P : TopPair.{v}`: from the
universe lift of `Hₙ(P; ULift.{v} k)` to `Hₙ(Q; ULift.{max v u} k)`, it is the comparison
`TopPair.uliftSingularHomologyIso`, the map of `f`, and the change of coefficients
`ModuleCat.uliftFunctorObjULiftIso` from `ULift.{u} (ULift.{v} k)` to `ULift.{max v u} k`. -/
def uliftSingularHomologyMap (f : uliftFunctor.{v, u}.obj P ⟶ Q) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj (P.singularHomology (ModuleCat.of k (ULift.{v} k)) n) ⟶
      Q.singularHomology (ModuleCat.of k (ULift.{max v u} k)) n :=
  (P.uliftSingularHomologyIso (ModuleCat.of k (ULift.{v} k)) n).hom ≫
    TopPair.singularHomologyMap f _ n ≫
      Q.singularHomologyCoefficientMap (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom n

/-- The definition of `TopPair.uliftSingularHomologyMap`. -/
lemma uliftSingularHomologyMap_def (f : uliftFunctor.{v, u}.obj P ⟶ Q) (n : ℕ) :
    uliftSingularHomologyMap f n =
      (P.uliftSingularHomologyIso (ModuleCat.of k (ULift.{v} k)) n).hom ≫
        TopPair.singularHomologyMap f _ n ≫
          Q.singularHomologyCoefficientMap (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom n :=
  (rfl)

/-- `TopPair.uliftSingularHomologyMap` after the universe lift of the map in homology of a map of
pairs `g : P ⟶ P'` is the map of the universe lift of `g` followed by `f`. -/
@[reassoc]
lemma map_singularHomologyMap_comp_uliftSingularHomologyMap (g : P ⟶ P')
    (f : uliftFunctor.{v, u}.obj P' ⟶ Q) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map
        (TopPair.singularHomologyMap g (ModuleCat.of k (ULift.{v} k)) n) ≫
      uliftSingularHomologyMap f n =
        uliftSingularHomologyMap (uliftFunctor.{v, u}.map g ≫ f) n := by
  rw [uliftSingularHomologyMap_def, uliftSingularHomologyMap_def,
    map_singularHomologyMap_comp_uliftSingularHomologyIso_hom_assoc,
    TopPair.singularHomologyMap_comp_assoc]

/-- `TopPair.uliftSingularHomologyMap` followed by the map in homology of a map of pairs
`h : Q ⟶ Q'` is the map of `f` followed by `h`. -/
@[reassoc]
lemma uliftSingularHomologyMap_comp_singularHomologyMap (f : uliftFunctor.{v, u}.obj P ⟶ Q)
    (h : Q ⟶ Q') (n : ℕ) :
    uliftSingularHomologyMap f n ≫
        TopPair.singularHomologyMap h (ModuleCat.of k (ULift.{max v u} k)) n =
      uliftSingularHomologyMap (f ≫ h) n := by
  rw [uliftSingularHomologyMap_def, uliftSingularHomologyMap_def, Category.assoc, Category.assoc,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    TopPair.singularHomologyMap_comp_assoc]

/-- `TopPair.uliftSingularHomologyMap` on classes of the ambient space: after the universe lift of
the map from `Hₙ(P.fst; ULift.{v} k)` to `Hₙ(P; ULift.{v} k)`, it is the comparison
`TopCat.uliftSingularHomologyIso` of the ambient space, the map in homology of the ambient map of
`f`, the change of coefficients `ModuleCat.uliftFunctorObjULiftIso`, and the map from
`Hₙ(Q.fst; ULift.{max v u} k)` to `Hₙ(Q; ULift.{max v u} k)`. -/
lemma map_singularHomologyπ_comp_uliftSingularHomologyMap (f : uliftFunctor.{v, u}.obj P ⟶ Q)
    (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (P.singularHomologyπ (ModuleCat.of k (ULift.{v} k)) n) ≫
        uliftSingularHomologyMap f n =
      (TopCat.uliftSingularHomologyIso.{0, v, u} P.fst (ModuleCat.of k (ULift.{v} k)) n).hom ≫
        SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) _ n ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} k) n).map
            (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom).app Q.fst ≫
            Q.singularHomologyπ (ModuleCat.of k (ULift.{max v u} k)) n := by
  rw [uliftSingularHomologyMap_def, map_singularHomologyπ_comp_uliftSingularHomologyIso_hom_assoc]
  -- The singular homology of the lifted ambient space is the source of `singularHomologyπ` only up
  -- to unfolding, so the two naturality squares are composed as terms.
  exact congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
    (TopPair.singularHomologyπ_naturality_assoc f _ n _).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (singularHomologyπFst_coefficient_naturality Q
        (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom n).symm)))

/-- `map_singularHomologyπ_comp_uliftSingularHomologyMap` followed by a further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma map_singularHomologyπ_comp_uliftSingularHomologyMap_assoc (f : uliftFunctor.{v, u}.obj P ⟶ Q)
    (n : ℕ) {Z : _} (g' : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} k).map (P.singularHomologyπ (ModuleCat.of k (ULift.{v} k)) n) ≫
        uliftSingularHomologyMap f n ≫ g' =
      (TopCat.uliftSingularHomologyIso.{0, v, u} P.fst (ModuleCat.of k (ULift.{v} k)) n).hom ≫
        SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) _ n ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} k) n).map
            (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom).app Q.fst ≫
            Q.singularHomologyπ (ModuleCat.of k (ULift.{max v u} k)) n ≫ g' := by
  apply reassoc_of% @map_singularHomologyπ_comp_uliftSingularHomologyMap

/-- `TopPair.uliftSingularHomologyMap` followed by the connecting map of `Q`: it is the universe
lift of the connecting map of `P`, from `Hₙ(P; ULift.{v} k)` to `Hₘ(P.snd; ULift.{v} k)`, followed
by the comparison `TopCat.uliftSingularHomologyIso` of the subspace, the map in homology of the
subspace map of `f`, and the change of coefficients `ModuleCat.uliftFunctorObjULiftIso`. -/
lemma uliftSingularHomologyMap_comp_singularHomologyδ (f : uliftFunctor.{v, u}.obj P ⟶ Q)
    (n m : ℕ) (h : m + 1 = n) :
    uliftSingularHomologyMap f n ≫ Q.singularHomologyδ (ModuleCat.of k (ULift.{max v u} k)) n m h =
      (ModuleCat.uliftFunctor.{u} k).map
          (P.singularHomologyδ (ModuleCat.of k (ULift.{v} k)) n m h) ≫
        (TopCat.uliftSingularHomologyIso.{0, v, u} P.snd (ModuleCat.of k (ULift.{v} k)) m).hom ≫
          SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) _ m ≫
            ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} k) m).map
              (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom).app Q.snd := by
  rw [uliftSingularHomologyMap_def, Category.assoc, Category.assoc,
    ← TopPair.singularHomologyδ_coefficient_naturality]
  -- The connecting maps land in the singular homology of the subspaces, which is the homology of
  -- their singular simplicial sets only up to unfolding, so the naturality squares are composed
  -- as terms. Tau Ceti's generated `singularHomologyδ_naturality_assoc` keeps both sides as
  -- `(_ ≫ _) ≫ _` for the same reason, hence the two reassociations around it.
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((TopPair.singularHomologyδ_naturality_assoc _ f n m h _).symm.trans
      (Category.assoc _ _ _)))).trans ?_
  exact (map_singularHomologyδ_comp_uliftSingularHomologyIso_hom_assoc.{0, v, u}
    P (ModuleCat.of k (ULift.{v} k)) n m h _).symm

/-- `uliftSingularHomologyMap_comp_singularHomologyδ` followed by a further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma uliftSingularHomologyMap_comp_singularHomologyδ_assoc (f : uliftFunctor.{v, u}.obj P ⟶ Q)
    (n m : ℕ) (h : m + 1 = n) {Z : _} (g' : _ ⟶ Z) :
    uliftSingularHomologyMap f n ≫
        Q.singularHomologyδ (ModuleCat.of k (ULift.{max v u} k)) n m h ≫ g' =
      (ModuleCat.uliftFunctor.{u} k).map
          (P.singularHomologyδ (ModuleCat.of k (ULift.{v} k)) n m h) ≫
        (TopCat.uliftSingularHomologyIso.{0, v, u} P.snd (ModuleCat.of k (ULift.{v} k)) m).hom ≫
          SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) _ m ≫
            ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} k) m).map
              (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom).app Q.snd ≫ g' := by
  apply reassoc_of% @uliftSingularHomologyMap_comp_singularHomologyδ

/-- `TopPair.uliftSingularHomologyMap` carries the universe lift of the class in
`H₀(P; ULift.{v} k)` of a point `x` of the ambient space of `P` to the class in
`H₀(Q; ULift.{max v u} k)` of the image under `f` of the point of the lifted space that
corresponds to `x`, after the change of coefficients `ModuleCat.uliftFunctorObjULiftIso`. -/
lemma map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyMap
    (f : uliftFunctor.{v, u}.obj P ⟶ Q) (x : P.fst) :
    (ModuleCat.uliftFunctor.{u} k).map
        (TauCeti.singularHomology₀Section (ModuleCat.of k (ULift.{v} k)) x ≫
          P.singularHomologyπ _ 0) ≫ uliftSingularHomologyMap f 0 =
      (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom ≫
        TauCeti.singularHomology₀Section _ (Hom.fst f (P.fst.uliftFunctorObjHomeo.{u} x)) ≫
          Q.singularHomologyπ _ 0 := by
  rw [uliftSingularHomologyMap_def]
  -- The section and the quotient maps are typed on objects that agree only up to unfolding, so
  -- the composites are reassociated by unification rather than by `rw`.
  refine (map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom_assoc
    P (ModuleCat.of k (ULift.{v} k)) x _).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (TopPair.singularHomology₀Section_singularHomologyMap _ _ f _ _ rfl)).trans ?_)
  exact (Category.assoc _ _ _).trans
    (singularHomology₀Section_singularHomologyπ_coefficient_naturality _ Q _)

/-- `map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyMap` followed by a
further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyMap_assoc
    (f : uliftFunctor.{v, u}.obj P ⟶ Q) (x : P.fst) {Z : _} (g' : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} k).map
        (TauCeti.singularHomology₀Section (ModuleCat.of k (ULift.{v} k)) x ≫
          P.singularHomologyπ _ 0) ≫ uliftSingularHomologyMap f 0 ≫ g' =
      (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom ≫
        TauCeti.singularHomology₀Section _ (Hom.fst f (P.fst.uliftFunctorObjHomeo.{u} x)) ≫
          Q.singularHomologyπ _ 0 ≫ g' := by
  apply reassoc_of% @map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyMap

/-- `TopPair.uliftSingularHomologyMap` carries the universe lift of the class in
`H₀(P; ULift.{v} k)` of a point `x` with coefficient `r` to the class in
`H₀(Q; ULift.{max v u} k)`, with coefficient `r`, of the image under `f` of the point of the
lifted space that corresponds to `x`. -/
lemma uliftSingularHomologyMap_up_singularHomology₀Section_singularHomologyπ_apply
    (f : uliftFunctor.{v, u}.obj P ⟶ Q) (x : P.fst) (r : k) :
    uliftSingularHomologyMap f 0 (ULift.up.{u}
        ((TauCeti.singularHomology₀Section (ModuleCat.of k (ULift.{v} k)) x ≫
          P.singularHomologyπ _ 0) (ULift.up r))) =
      (TauCeti.singularHomology₀Section (ModuleCat.of k (ULift.{max v u} k))
          (Hom.fst f (P.fst.uliftFunctorObjHomeo.{u} x)) ≫ Q.singularHomologyπ _ 0)
        (ULift.up r) := by
  -- The universe lift of a linear map acts on `ULift.up y` as the map on `y`, by definition, and
  -- the two sides meet the lifted module in two definitionally equal forms, which `rw` does not
  -- identify, so the first step is composed as a term.
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
    (map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyMap f x)
    (ULift.up (ULift.up r))).trans ?_)
  simp

end ULiftCoefficients

end TopPair

end
