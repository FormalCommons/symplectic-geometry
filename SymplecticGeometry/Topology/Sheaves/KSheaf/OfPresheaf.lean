/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.KPresheaf
public import TauCeti.Topology.Sheaves.KSheaf.OfPresheaf
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import SymplecticGeometry.CategoryTheory.Limits.Final

/-!
# The values of the K-presheaf of a presheaf: local isomorphisms and germs

The value of the K-presheaf `P.toKPresheaf` of a presheaf `P` on a compact set `K` is the colimit
of the values of `P` on the open neighbourhoods of `K`. When `K` lies in an open set `V`, the
neighbourhoods inside `V` suffice, as `W ⊓ V` is one for every neighbourhood `W`: they form a
final subdiagram. So a morphism of presheaves that is an isomorphism on every open subset of `V`
is an isomorphism on the values of the K-presheaves on every compact subset of `V`
(`TopCat.Presheaf.isIso_toKPresheafFunctorMapApp_of_le`), by
`CategoryTheory.Functor.Final.isIso_of_isColimit`.

The colimit is filtered, so for values in a concrete category whose forgetful functor preserves
filtered colimits its elements are described by germs, as Tau Ceti's
`TopCat.Presheaf.exists_kGerm_apply_eq` and `TopCat.Presheaf.kGerm_apply_eq_kGerm_apply_iff` do
for presheaves of types; the proofs here are theirs, with Mathlib's
`CategoryTheory.Limits.Concrete.isColimit_exists_rep` and
`CategoryTheory.Limits.Concrete.isColimit_rep_eq_iff_exists` in place of their lemmas on colimits
of types.

The file also states the functoriality of the map of K-presheaves induced by a morphism of
presheaves in terms of `TopCat.Presheaf.toKPresheafFunctorMap` and its components, rather
than through `Functor.map_comp` and `Functor.map_id` for the functor
`TopCat.Presheaf.toKPresheafFunctor`, so that `rw` applies them to goals stated with
`toKPresheafFunctorMap`.

## Main results

* `TopCat.Presheaf.toKPresheafFunctorMap_comp`, `TopCat.Presheaf.toKPresheafFunctorMap_id` and
  their components `TopCat.Presheaf.toKPresheafFunctorMapApp_comp`,
  `TopCat.Presheaf.toKPresheafFunctorMapApp_id`: the induced map of K-presheaves preserves
  composites and identities.
* `TopCat.Presheaf.isIso_toKPresheafFunctorMapApp_of_le`: a morphism of presheaves that is an
  isomorphism on the open subsets of `V` induces isomorphisms on the values on compact subsets of
  `V`.
* `TopCat.Presheaf.exists_kGerm_apply_eq_of_concreteCategory`,
  `TopCat.Presheaf.kGerm_apply_eq_kGerm_apply_iff_of_concreteCategory`: for a presheaf with values
  in a concrete category whose forgetful functor preserves filtered colimits, such as modules over
  a ring, every element of the value on `K` of its K-presheaf is a germ along `K`, and two germs
  agree exactly when the sections agree on an open neighbourhood of `K`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Definition A.1.6.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.Presheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}}

section Functoriality

variable [HasFilteredColimitsOfSize.{w, w} C]

/-- The map of K-presheaves induced by a composite of morphisms of presheaves is the composite of
the maps they induce. -/
@[simp, reassoc]
theorem toKPresheafFunctorMap_comp {P Q R : Presheaf C X} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    toKPresheafFunctorMap (φ ≫ ψ) = toKPresheafFunctorMap φ ≫ toKPresheafFunctorMap ψ :=
  toKPresheafFunctor.map_comp φ ψ

/-- The identity of a presheaf induces the identity of its K-presheaf. -/
@[simp]
theorem toKPresheafFunctorMap_id (P : Presheaf C X) :
    toKPresheafFunctorMap (𝟙 P) = 𝟙 P.toKPresheaf :=
  toKPresheafFunctor.map_id P

/-- On the value on `K`, the map of K-presheaves induced by a composite of morphisms of presheaves
is the composite of the maps they induce. -/
@[simp, reassoc]
theorem toKPresheafFunctorMapApp_comp {P Q R : Presheaf C X} (φ : P ⟶ Q) (ψ : Q ⟶ R)
    (K : Compacts X) :
    toKPresheafFunctorMapApp (φ ≫ ψ) K =
      toKPresheafFunctorMapApp φ K ≫ toKPresheafFunctorMapApp ψ K :=
  congr_app (toKPresheafFunctorMap_comp φ ψ) (op K)

/-- On the value on `K`, the identity of a presheaf induces the identity. -/
@[simp]
theorem toKPresheafFunctorMapApp_id (P : Presheaf C X) (K : Compacts X) :
    toKPresheafFunctorMapApp (𝟙 P) K = 𝟙 _ :=
  congr_app (toKPresheafFunctorMap_id P) (op K)

end Functoriality

variable [HasColimitsOfSize.{w, w} C]

/-- A morphism of presheaves `φ : P ⟶ Q` that is an isomorphism on every open subset of an open set
`V` is an isomorphism on the values of the K-presheaves on every compact subset of `V`. -/
theorem isIso_toKPresheafFunctorMapApp_of_le {P Q : Presheaf C X} (φ : P ⟶ Q) {V : Opens X}
    (hφ : ∀ W : Opens X, W ≤ V → IsIso (φ.app (op W))) {K : Compacts X}
    (hK : (K : Set X) ⊆ V) : IsIso (toKPresheafFunctorMapApp φ K) := by
  -- the open neighbourhoods of `K` inside `V` are final among all of them, as `W ⊓ V` is one
  let S : ObjectProperty (K.openNhds)ᵒᵖ := fun W ↦ W.unop.val ≤ V
  have : S.ι.Final := by
    rw [ObjectProperty.final_ι_iff_of_isFilteredOrEmpty]
    intro W
    exact ⟨op ⟨W.unop.val ⊓ V, Set.subset_inter W.unop.property hK⟩, inf_le_right,
      ⟨(homOfLE (show (⟨W.unop.val ⊓ V, Set.subset_inter W.unop.property hK⟩ : K.openNhds) ≤
        W.unop from Subtype.coe_le_coe.mp inf_le_left)).op⟩⟩
  refine Functor.Final.isIso_of_isColimit S.ι (P.isColimitToKPresheafObjCocone K)
    (Q.isColimitToKPresheafObjCocone K)
    (Functor.whiskerLeft (Set.subtypeVal_monotone K.openNhds).functor.op φ) _ (fun W ↦ ?_)
    fun W ↦ hφ _ W.property
  rw [toKPresheafObjCocone_ι_app, toKPresheafObjCocone_ι_app, Functor.whiskerLeft_app]
  exact ι_toKPresheafFunctorMapApp φ W.unop

section ConcreteCategory

variable {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [PreservesFilteredColimitsOfSize.{w, w} (forget C)] (P : Presheaf C X)

/-- Every element of the value on `K` of the K-presheaf of a presheaf with values in a concrete
category whose forgetful functor preserves filtered colimits is the germ of a section over an
open neighbourhood of `K`. -/
theorem exists_kGerm_apply_eq_of_concreteCategory {K : Compacts X}
    (x : ToType (P.toKPresheaf.obj (op K))) :
    ∃ (U : Opens X) (hU : (K : Set X) ⊆ U) (s : ToType (P.obj (op U))),
      P.kGerm K U hU s = x := by
  obtain ⟨⟨U⟩, s, rfl⟩ := Concrete.isColimit_exists_rep _ (P.isColimitToKPresheafObjCocone K) x
  -- `kGerm` is the colimit insertion `ιToKPresheafObj`, with the neighbourhood unbundled
  exact ⟨U.val, U.property, s, rfl⟩

/-- Two sections of a presheaf with values in a concrete category whose forgetful functor
preserves filtered colimits have the same germ along `K` exactly when they agree on an open
neighbourhood of `K`. -/
theorem kGerm_apply_eq_kGerm_apply_iff_of_concreteCategory {K : Compacts X} {U V : Opens X}
    (hU : (K : Set X) ⊆ U) (hV : (K : Set X) ⊆ V) (s : ToType (P.obj (op U)))
    (t : ToType (P.obj (op V))) :
    P.kGerm K U hU s = P.kGerm K V hV t ↔
      ∃ (W : Opens X) (_ : (K : Set X) ⊆ W) (iU : W ⟶ U) (iV : W ⟶ V),
        P.map iU.op s = P.map iV.op t := by
  refine (Concrete.isColimit_rep_eq_iff_exists _ (P.isColimitToKPresheafObjCocone K)
    (i := op ⟨U, hU⟩) (j := op ⟨V, hV⟩) s t).trans ⟨?_, ?_⟩
  · rintro ⟨⟨W⟩, iU, iV, h⟩
    exact ⟨W.val, W.property, homOfLE iU.unop.le, homOfLE iV.unop.le, h⟩
  · rintro ⟨W, hW, iU, iV, h⟩
    exact ⟨op ⟨W, hW⟩, (homOfLE iU.le).op, (homOfLE iV.le).op, h⟩

end ConcreteCategory

end TopCat.Presheaf
