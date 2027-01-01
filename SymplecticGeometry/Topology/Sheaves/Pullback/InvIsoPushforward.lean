/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange.Iso

/-!
# Factoring a pullback through a homeomorphism, read by adjunction

Let `H : X ≅ Y` be an isomorphism of topological spaces and let `s : X ⟶ Z` and `ι : Y ⟶ Z` be
continuous maps with `H.hom ≫ ι = s`, so that `ι = H.inv ≫ s`. For a sheaf `F` on `Z`, the
identification `ι^* F ≅ H.inv^* s^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` at `s^* F`, is a morphism `ι^* F ⟶ H.hom_* s^* F`.
This file shows that its adjoint transpose for `H.hom^* ⊣ H.hom_*` is the identification
`H.hom^* ι^* F ≅ s^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq` for the equality `H.hom ≫ ι = s`
(`homEquiv_symm_pullbackCompIsoOfEq_inv_app_comp_pullbackInvIsoPushforwardHom_hom_app`, in the
namespace `TopCat.Sheaf`).

For a commutative square `f ≫ g = H.hom ≫ ι`, with `f : X ⟶ W` and `g : W ⟶ Z`, the pushforward
along `H.hom` of `f^* g^* ≅ (f ≫ g)^*` followed by these identifications, read backwards, is a
natural isomorphism `H.hom_* f^* g^* ≅ ι^*` (`TopCat.Sheaf.pullbackCompPushforwardIsoOfComm`). The
adjoint transpose of its inverse is the inverse of the identification `f^* g^* F ≅ H.hom^* ι^* F`
of `TopCat.Sheaf.pullbackCompIsoOfComm`
(`TopCat.Sheaf.homEquiv_symm_pullbackCompPushforwardIsoOfComm_inv_app`).

The proof of the first lemma compares the two sides on stalks, where each of the maps is an
identification of stalks of `F` at equal points.
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits Topology

universe u v

namespace TopCat.Sheaf

variable {A : Type u} [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X Y Z : TopCat.{v}}

/-- For an isomorphism `H : X ≅ Y` and maps `s : X ⟶ Z`, `ι : Y ⟶ Z` with `H.hom ≫ ι = s`, and a
sheaf `F` on `Z`, the adjoint transpose for `TopCat.Sheaf.pullbackPushforwardAdjunction` along
`H.hom` of the identification `ι^* F ≅ H.inv^* s^* F` (`TopCat.Sheaf.pullbackCompIsoOfEq` for
`H.inv ≫ s = ι`) followed by `H.inv^* s^* F ≅ H.hom_* s^* F`
(`TopCat.Sheaf.pullbackInvIsoPushforwardHom`) is the identification `H.hom^* ι^* F ≅ s^* F` of
`TopCat.Sheaf.pullbackCompIsoOfEq` for `H.hom ≫ ι = s`. -/
theorem homEquiv_symm_pullbackCompIsoOfEq_inv_app_comp_pullbackInvIsoPushforwardHom_hom_app
    (H : X ≅ Y) {s : X ⟶ Z} {ι : Y ⟶ Z} (hs : H.hom ≫ ι = s) (F : Z.Sheaf A) :
    ((pullbackPushforwardAdjunction A H.hom).homEquiv _ _).symm
        ((pullbackCompIsoOfEq A ((Iso.eq_inv_comp H).2 hs).symm).inv.app F ≫
          (pullbackInvIsoPushforwardHom A H).hom.app ((pullback A s).obj F)) =
      (pullbackCompIsoOfEq A hs).hom.app F := by
  refine hom_ext_of_stalkFunctor_map fun x ↦ ?_
  have h2 := stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app
    A H ((pullback A s).obj F) x
  have h3 := stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_stalkPullbackIso_inv_of_comp_eq
    H.hom ι hs F x
  rw [stalkFunctor_map_homEquiv_symm_eq_stalkPushforward]
  refine Eq.trans ?_ ((Iso.comp_inv_eq _).1 h3).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ((cancel_epi (stalkPullbackIso _ ι F (H.hom x)).hom).1 ?_)
  conv_rhs => rw [Category.assoc, Iso.hom_inv_id_assoc]
  refine (whisker_eq _ ((eq_whisker (congrArg (Presheaf.stalkFunctor A _).map
    (ObjectProperty.FullSubcategory.comp_hom ..)) _).trans
      (Functor.map_comp_assoc _ _ _ _))).trans ?_
  refine (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc
    H.inv s ((Iso.eq_inv_comp H).2 hs).symm F (H.hom x) _).trans ?_
  refine (whisker_eq _ (whisker_eq _ h2)).trans ?_
  -- what is left is the passage between the stalks of `F` at points that are equal
  have key : ∀ (x' : X), x' = x → ∀ (r : x ⤳ x')
      (h₁ : F.presheaf.stalk (ι (H.hom x)) = F.presheaf.stalk (s x'))
      (h₂ : F.presheaf.stalk (ι (H.hom x)) = F.presheaf.stalk (s x)),
      eqToHom h₁ ≫ (stalkPullbackIso _ s F x').hom ≫
          ((pullback A s).obj F).presheaf.stalkSpecializes r =
        eqToHom h₂ ≫ (stalkPullbackIso _ s F x).hom := by
    rintro x' rfl r h₁ h₂
    rw [Presheaf.stalkSpecializes_refl, Category.comp_id]
  exact key _ (by simp) _ _ _

variable (A) {W : TopCat.{v}}

/-- For an isomorphism `H : X ≅ Y` and a commutative square `f ≫ g = H.hom ≫ ι`, with
`f : X ⟶ W`, `g : W ⟶ Z` and `ι : Y ⟶ Z`, the natural isomorphism `H.hom_* f^* g^* ≅ ι^*` of
functors from sheaves on `Z` to sheaves on `Y`. It is the pushforward along `H.hom` of
`f^* g^* ≅ (f ≫ g)^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`), then the inverse of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom : H.inv^* ≅ H.hom_*`, then
`H.inv^* (f ≫ g)^* ≅ ι^*` (`TopCat.Sheaf.pullbackCompIsoOfEq` for `H.inv ≫ f ≫ g = ι`). -/
noncomputable def pullbackCompPushforwardIsoOfComm (H : X ≅ Y) {f : X ⟶ W} {g : W ⟶ Z}
    {ι : Y ⟶ Z} (w : f ≫ g = H.hom ≫ ι) :
    pullback A g ⋙ pullback A f ⋙ pushforward A H.hom ≅ pullback A ι :=
  Functor.isoWhiskerRight (pullbackCompIsoOfEq A rfl) (pushforward A H.hom) ≪≫
    Functor.isoWhiskerLeft (pullback A (f ≫ g)) (pullbackInvIsoPushforwardHom A H).symm ≪≫
    pullbackCompIsoOfEq A ((Iso.inv_comp_eq H).2 w)

theorem pullbackCompPushforwardIsoOfComm_def (H : X ≅ Y) {f : X ⟶ W} {g : W ⟶ Z}
    {ι : Y ⟶ Z} (w : f ≫ g = H.hom ≫ ι) :
    pullbackCompPushforwardIsoOfComm A H w =
      Functor.isoWhiskerRight (pullbackCompIsoOfEq A rfl) (pushforward A H.hom) ≪≫
        Functor.isoWhiskerLeft (pullback A (f ≫ g)) (pullbackInvIsoPushforwardHom A H).symm ≪≫
        pullbackCompIsoOfEq A ((Iso.inv_comp_eq H).2 w) :=
  (rfl)

/-- The component at a sheaf `F` of `TopCat.Sheaf.pullbackCompPushforwardIsoOfComm`, as the
composite of the components of its three steps. -/
theorem pullbackCompPushforwardIsoOfComm_hom_app (H : X ≅ Y) {f : X ⟶ W} {g : W ⟶ Z}
    {ι : Y ⟶ Z} (w : f ≫ g = H.hom ≫ ι) (F : Z.Sheaf A) :
    (pullbackCompPushforwardIsoOfComm A H w).hom.app F =
      (pushforward A H.hom).map ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).hom.app F) ≫
        (pullbackInvIsoPushforwardHom A H).inv.app ((pullback A (f ≫ g)).obj F) ≫
        (pullbackCompIsoOfEq A ((Iso.inv_comp_eq H).2 w)).hom.app F :=
  (rfl)

/-- The inverse form of `TopCat.Sheaf.pullbackCompPushforwardIsoOfComm_hom_app`. -/
theorem pullbackCompPushforwardIsoOfComm_inv_app (H : X ≅ Y) {f : X ⟶ W} {g : W ⟶ Z}
    {ι : Y ⟶ Z} (w : f ≫ g = H.hom ≫ ι) (F : Z.Sheaf A) :
    (pullbackCompPushforwardIsoOfComm A H w).inv.app F =
      (pullbackCompIsoOfEq A ((Iso.inv_comp_eq H).2 w)).inv.app F ≫
        (pullbackInvIsoPushforwardHom A H).hom.app ((pullback A (f ≫ g)).obj F) ≫
        (pushforward A H.hom).map ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).inv.app F) := by
  rw [pullbackCompPushforwardIsoOfComm_def]
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Iso.symm_inv,
    Category.assoc]

/-- The adjoint transpose for `H.hom^* ⊣ H.hom_*` of the inverse of the isomorphism
`H.hom_* f^* g^* F ≅ ι^* F` of `TopCat.Sheaf.pullbackCompPushforwardIsoOfComm` is the inverse of
the identification `f^* g^* F ≅ H.hom^* ι^* F` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the
same square. -/
theorem homEquiv_symm_pullbackCompPushforwardIsoOfComm_inv_app (H : X ≅ Y) {f : X ⟶ W}
    {g : W ⟶ Z} {ι : Y ⟶ Z} (w : f ≫ g = H.hom ≫ ι) (F : Z.Sheaf A) :
    ((pullbackPushforwardAdjunction A H.hom).homEquiv _ _).symm
        ((pullbackCompPushforwardIsoOfComm A H w).inv.app F) =
      (pullbackCompIsoOfComm A w).inv.app F := by
  rw [pullbackCompPushforwardIsoOfComm_inv_app, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_pullbackCompIsoOfEq_inv_app_comp_pullbackInvIsoPushforwardHom_hom_app _ w.symm,
    ← pullbackCompIsoOfComm_hom_app, ← Iso.app_hom, ← pullbackCompIsoOfComm_symm_app, Iso.app_hom,
    Iso.symm_hom]

end TopCat.Sheaf

end
