/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.CatCommSq
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Equivalence
public import SymplecticGeometry.Topology.Sets.Compacts
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
public import TauCeti.Topology.Sheaves.KSheaf.Pushforward
import SymplecticGeometry.CategoryTheory.Equivalence

/-!
# Pushforward of K-presheaves, and pushforward of the sheaf of a K-sheaf

For a proper map `f : X ⟶ Y` of locally compact Hausdorff spaces, Tau Ceti compares pushforward
of sheaves with pushforward of K-sheaves on the side of the functor of the equivalence
`TopCat.sheafEquivKSheaf`: `TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso` identifies the
K-sheaf of `f_* P` with `f_*` of the K-sheaf of `P`, for a sheaf `P` on `X`. This file gives the
same comparison on the side of the inverse equivalence, which builds a sheaf from a K-sheaf:
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso` identifies `f_*` of the sheaf of a K-sheaf
`F` on `X` with the sheaf of the K-sheaf `f_* F` on `Y`, naturally in `F`.

It is the vertical inverse (Mathlib's `CategoryTheory.CatCommSq.vInv`) of the square of functors
that Tau Ceti's comparison makes commute. Applying the functor of the equivalence on `Y` to its
components gives Tau Ceti's comparison followed by the counits of the two equivalences
(`TopCat.Sheaf.sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app`), and
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app` states this on germs along a compact
set `K ⊆ Y`. On sections, the comparison and its inverse match the component on `K` of a section
of the sheaf of `f_* F` with the component on `f⁻¹(K)` of a section of the sheaf of `F`
(`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_app_kRestrict` and its `_inv_`
form). A section of `f_*` of the sheaf of `F` over `U` is read there as a section of the sheaf of
`F` over `f⁻¹(U)` through the `eqToHom` of `TopCat.Sheaf.pushforward_obj_obj_obj`, so that both
sides have the same objects without unfolding the pushforward, and `reassoc` gives their `_assoc`
forms. Followed by the sheaf map of a morphism of K-sheaves `φ : f_* F ⟶ G`, the comparison sends
the component on any compact `L ⊇ f⁻¹(K)` to the component on `K` of the image, through `φ`
(`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_comp_map_app_kRestrict`).

Both comparisons are compatible with composition and identities:
`TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso_hom_app_comp` and
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_comp` write the comparison for
`f ≫ g` through those for `f` and `g`, and the lemmas `_hom_app_id` say that the comparisons for
the identity are identities. Tau Ceti's comparison is checked on germs along compact sets
(`TopCat.Presheaf.kGerm_toKPresheafPushforwardIso_hom_app`); the library's follows by the
naturality of Tau Ceti's.

For a sheaf `F`, Tau Ceti's `TopCat.Presheaf.toKPresheafPushforwardIso` at the presheaf of `F` has
as source the K-presheaf of the presheaf pushforward of that presheaf, which is the presheaf of
the sheaf `f_* F` only after unfolding the pushforward of sheaves. Its sheaf form
`TopCat.Sheaf.toKPresheafPushforwardIso`, which needs no hypothesis on the spaces, has as source
the K-presheaf of the presheaf of `f_* F`, so that it composes with the maps that morphisms of
sheaves on `Y` induce, and `reassoc` gives the `_assoc` forms of such composites. It is natural in
the sheaf
(`TopCat.Sheaf.toKPresheafFunctorMap_pushforward_map_comp_toKPresheafPushforwardIso_hom`).

**Pushforward of K-presheaves.** Mathlib's `TopCat.KSheaf.pushforwardComp` compares pushforward
along a composite with the composite of pushforwards for K-sheaves only. This file gives the same
for K-presheaves, `TopCat.KPresheaf.pushforwardComp`, whose components are identities, together
with `TopCat.KPresheaf.pushforwardEq`, which identifies the pushforwards along two equal proper
maps. For a homeomorphism `e : X ≃ₜ Y`, the value of the pushforward along `e` at a compact
`K ⊆ Y` is that at `e⁻¹(K)`, and the value of Tau Ceti's pullback `TopCat.KPresheaf.pullback`
along `e.symm` is that at `e.symm(K)`; these compact sets are equal
(`TopologicalSpace.Compacts.properPreimage_eq_map_symm`), and
`TopCat.KPresheaf.pushforwardIsoPullbackSymm` is the resulting natural isomorphism. Its components,
and those of `pushforwardEq`, are maps of the K-presheaf along equalities of compact sets.
In a linear category, pushforward commutes with scalar multiplication of maps
(`TopCat.KPresheaf.pushforward_map_smul`), as Tau Ceti's `TopCat.KPresheaf.pullback_map_smul`
says for pullback; its proof is the same.

## Main definitions

* `TopCat.KPresheaf.pushforwardComp`, `TopCat.KPresheaf.pushforwardEq`: pushforward of
  K-presheaves along a composite and along equal maps.
* `TopCat.KPresheaf.pushforwardIsoPullbackSymm`: pushforward of K-presheaves along a homeomorphism
  is pullback along its inverse.
* `TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`: pushing forward along a proper map the
  sheaf of a K-sheaf is, naturally, taking the sheaf of its pushforward.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.3, Definition A.3.4.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.KPresheaf

variable {A : Type u} [Category.{v} A] {X Y Z : TopCat.{w}}

/-- The pushforward of K-presheaves along a proper map commutes with scalar multiplication of
maps, in a linear category. -/
@[simp]
theorem pushforward_map_smul {R : Type*} [Semiring R] [Preadditive A] [Linear R A] {f : X ⟶ Y}
    (pf : IsProperMap f) {P Q : KPresheaf A X} (r : R) (φ : P ⟶ Q) :
    (pushforward f pf).map (r • φ) = r • (pushforward f pf).map φ :=
  NatTrans.ext (funext fun _ ↦ rfl)

/-- **Pushforward of K-presheaves along a composite.** For proper maps `f : X ⟶ Y` and
`g : Y ⟶ Z`, pushing a K-presheaf forward along `f` and then along `g` is pushing it forward along
`f ≫ g`: both take the value of `P` at `f⁻¹(g⁻¹(K))` on a compact `K ⊆ Z`. -/
def pushforwardComp {f : X ⟶ Y} (pf : IsProperMap f) {g : Y ⟶ Z} (pg : IsProperMap g) :
    pushforward (A := A) f pf ⋙ pushforward g pg ≅ pushforward (f ≫ g) (pg.comp pf) :=
  Iso.refl _

/-- The components of `pushforwardComp` are identities. -/
@[simp]
theorem pushforwardComp_hom_app_app {f : X ⟶ Y} (pf : IsProperMap f) {g : Y ⟶ Z}
    (pg : IsProperMap g) (P : KPresheaf A X) (K : (Compacts Z)ᵒᵖ) :
    ((pushforwardComp pf pg).hom.app P).app K = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `pushforwardComp` are identities. -/
@[simp]
theorem pushforwardComp_inv_app_app {f : X ⟶ Y} (pf : IsProperMap f) {g : Y ⟶ Z}
    (pg : IsProperMap g) (P : KPresheaf A X) (K : (Compacts Z)ᵒᵖ) :
    ((pushforwardComp pf pg).inv.app P).app K = 𝟙 _ :=
  (rfl)

/-- **Pushforward of K-presheaves along equal maps.** For equal proper maps `f = f'`, the
pushforwards along `f` and along `f'` agree, through the maps of `P` between its values at the
equal compact sets `f⁻¹(K) = f'⁻¹(K)`. -/
def pushforwardEq {f f' : X ⟶ Y} (h : f = f') (pf : IsProperMap f) (pf' : IsProperMap f') :
    pushforward (A := A) f pf ≅ pushforward f' pf' :=
  -- both pushforwards are precomposition, so an isomorphism of the functors on compact sets,
  -- whose morphisms are unique, gives this one
  (Functor.whiskeringLeft _ _ A).mapIso
    (NatIso.ofComponents (fun _ ↦ eqToIso (by subst h; rfl)) fun _ ↦ Subsingleton.elim _ _)

/-- The component of `pushforwardEq` at `P` and `K` is the map of `P` from its value at
`f⁻¹(K)` to its value at `f'⁻¹(K)`. -/
@[simp]
theorem pushforwardEq_hom_app_app {f f' : X ⟶ Y} (h : f = f') (pf : IsProperMap f)
    (pf' : IsProperMap f') (P : KPresheaf A X) (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardEq h pf pf').hom.app P).app K = P.map (eqToHom (by subst h; rfl)) :=
  (rfl)

/-- The component of the inverse of `pushforwardEq` at `P` and `K` is the map of `P` from its
value at `f'⁻¹(K)` to its value at `f⁻¹(K)`. -/
@[simp]
theorem pushforwardEq_inv_app_app {f f' : X ⟶ Y} (h : f = f') (pf : IsProperMap f)
    (pf' : IsProperMap f') (P : KPresheaf A X) (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardEq h pf pf').inv.app P).app K = P.map (eqToHom (by subst h; rfl)) :=
  (rfl)

/-- `pushforwardEq` for the equality `f = f` is the identity. -/
@[simp]
theorem pushforwardEq_rfl {f : X ⟶ Y} (pf pf' : IsProperMap f) :
    pushforwardEq (A := A) rfl pf pf' = Iso.refl _ := by
  refine Iso.ext (NatTrans.ext (funext fun P ↦ NatTrans.ext (funext fun K ↦ ?_)))
  simp

/-- **Pushforward along a homeomorphism is pullback along its inverse.** For a homeomorphism
`e : X ≃ₜ Y`, pushing a K-presheaf `P` on `X` forward along `e` is, naturally in `P`, pulling it
back along `e.symm`: on a compact `K ⊆ Y` the two take the values of `P` at the equal compact sets
`e⁻¹(K)` and `e.symm(K)`, and the components are the maps of `P` between them. -/
def pushforwardIsoPullbackSymm (e : X ≃ₜ Y) :
    pushforward (A := A) (ofHom e.toContinuousMap) e.isProperMap ≅
      pullback (ofHom e.symm.toContinuousMap) :=
  -- as for `pushforwardEq`, both sides are precomposition with functors on compact sets
  (Functor.whiskeringLeft _ _ A).mapIso
    (NatIso.ofComponents
      (fun K ↦ eqToIso (congrArg op (Compacts.properPreimage_eq_map_symm e K.unop)))
      fun _ ↦ Subsingleton.elim _ _)

/-- The component of `pushforwardIsoPullbackSymm e` at `P` and `K` is the map of `P` from its
value at `e⁻¹(K)` to its value at `e.symm(K)`. -/
@[simp]
theorem pushforwardIsoPullbackSymm_hom_app_app (e : X ≃ₜ Y) (P : KPresheaf A X)
    (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardIsoPullbackSymm e).hom.app P).app K =
      P.map (eqToHom (congrArg op (Compacts.properPreimage_eq_map_symm e K.unop))) :=
  (rfl)

/-- The component of the inverse of `pushforwardIsoPullbackSymm e` at `P` and `K` is the map of
`P` from its value at `e.symm(K)` to its value at `e⁻¹(K)`. -/
@[simp]
theorem pushforwardIsoPullbackSymm_inv_app_app (e : X ≃ₜ Y) (P : KPresheaf A X)
    (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardIsoPullbackSymm e).inv.app P).app K =
      P.map (eqToHom (congrArg op (Compacts.properPreimage_eq_map_symm e K.unop)).symm) :=
  (rfl)

end TopCat.KPresheaf

namespace TopCat.Sheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] [HasColimitsOfSize.{w, w} C]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(CategoryTheory.forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (CategoryTheory.forget C)]
  [PreservesFilteredColimitsOfSize.{w, w} (CategoryTheory.forget C)] {X Y : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  (f : X ⟶ Y) (hf : IsProperMap f)

/-- **Pushforward commutes with the inverse of the equivalence of sheaves and K-sheaves.** For a
proper map `f : X ⟶ Y` of locally compact Hausdorff spaces, pushing forward along `f` the sheaf
of a K-sheaf `F` on `X` gives, naturally in `F`, the sheaf of the K-sheaf `f_* F` on `Y`. -/
noncomputable def sheafEquivKSheafInversePushforwardIso :
    (sheafEquivKSheaf C X).inverse ⋙ pushforward C f ≅
      KSheaf.pushforward f hf ⋙ (sheafEquivKSheaf C Y).inverse :=
  (CatCommSq.vInv (pushforward C f) (sheafEquivKSheaf C X) (sheafEquivKSheaf C Y)
    (KSheaf.pushforward f hf) ⟨pushforwardSheafEquivKSheafFunctorIso f hf⟩).iso.symm

/-- `sheafEquivKSheafInversePushforwardIso` is the inverse of the vertical inverse of the square
that Tau Ceti's `pushforwardSheafEquivKSheafFunctorIso` makes commute. -/
theorem sheafEquivKSheafInversePushforwardIso_def :
    sheafEquivKSheafInversePushforwardIso (C := C) f hf =
      (CatCommSq.vInv (pushforward C f) (sheafEquivKSheaf C X) (sheafEquivKSheaf C Y)
        (KSheaf.pushforward f hf) ⟨pushforwardSheafEquivKSheafFunctorIso f hf⟩).iso.symm :=
  (rfl)

/-- The K-sheaf map of a component of `sheafEquivKSheafInversePushforwardIso`, at a K-sheaf `F`
on `X`: Tau Ceti's comparison `pushforwardSheafEquivKSheafFunctorIso` at the sheaf of `F`, then
`f_*` of the counit of the equivalence on `X` at `F`, then the inverse of the counit of the
equivalence on `Y` at `f_* F`. -/
theorem sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app
    (F : KSheaf C X) :
    (sheafEquivKSheaf C Y).functor.map ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F) =
      (pushforwardSheafEquivKSheafFunctorIso f hf).hom.app ((sheafEquivKSheaf C X).inverse.obj F) ≫
        (KSheaf.pushforward f hf).map ((sheafEquivKSheaf C X).counitIso.hom.app F) ≫
        (sheafEquivKSheaf C Y).counitIso.inv.app ((KSheaf.pushforward f hf).obj F) := by
  rw [sheafEquivKSheafInversePushforwardIso_def, Iso.symm_hom, CatCommSq.vInv_iso_inv_app,
    ← Functor.map_comp, Equivalence.functor_map_unit_app_comp_inverse_map, Category.assoc]
  -- the square's isomorphism is Tau Ceti's comparison, by the anonymous constructor above, and
  -- `counitInv` is `counitIso.inv` by definition
  rfl

/-- At a compact set `K ⊆ Y`, the map of germs along `K` that a component of
`sheafEquivKSheafInversePushforwardIso` induces, at a K-sheaf `F` on `X`: the germs of `f_*` of
the sheaf of `F` along `K` are the germs of the sheaf of `F` along `f⁻¹(K)`
(`TopCat.Presheaf.toKPresheafPushforwardIso`), which the counit on `X` maps to `F(f⁻¹(K))`, and
the inverse of the counit on `Y` maps this to the germs along `K` of the sheaf of `f_* F`. -/
theorem sheafEquivKSheafInversePushforwardIso_hom_app (F : KSheaf C X) (K : Compacts Y) :
    Presheaf.toKPresheafFunctorMapApp ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F).hom
        K =
      (Presheaf.toKPresheafPushforwardIso f hf ((sheafEquivKSheaf C X).inverse.obj F).obj).hom.app
          (op K) ≫
        ((sheafEquivKSheaf C X).counitIso.hom.app F).hom.app
          (op (Compacts.properPreimage hf K)) ≫
        ((sheafEquivKSheaf C Y).counitIso.inv.app ((KSheaf.pushforward f hf).obj F)).hom.app
          (op K) := by
  rw [← Presheaf.toKPresheafFunctorMap_app _ (op K), ← sheafEquivKSheaf_functor_map_hom,
    sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    pushforwardSheafEquivKSheafFunctorIso_hom_app_hom]
  -- `erw`: these compositions are of the natural transformations underlying morphisms of
  -- K-sheaves, which `rw` does not see as compositions in the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app, KSheaf.pushforward_map_hom_app]
  -- the two sides differ only in writing `K` as `unop (op K)`
  rfl

/-- A component of `sheafEquivKSheafInversePushforwardIso`, at a K-sheaf `F` on `X`, sends a
section of `f_*` of the sheaf of `F` over an open `U ⊆ Y`, that is a section of the sheaf of `F`
over `f⁻¹(U)`, to the section of the sheaf of `f_* F` over `U` whose component on a compact
`K ⊆ U` is the component of the given section on `f⁻¹(K)`. The sections of the sheaves of `F`
and of `f_* F` are read as sections of their presheaves by
`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`, and a section of `f_*` of the sheaf of `F` over
`U` as one of the sheaf of `F` over `f⁻¹(U)` by `TopCat.Sheaf.pushforward_obj_obj_obj`. -/
@[reassoc]
theorem sheafEquivKSheafInversePushforwardIso_hom_app_app_kRestrict (F : KSheaf C X)
    (U : Opens Y) (K : Compacts Y) (h : (K : Set Y) ⊆ U) :
    ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F).hom.app (op U) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C Y ((KSheaf.pushforward f hf).obj F) U) ≫
        ((KSheaf.pushforward f hf).obj F).obj.kRestrict U K h =
      eqToHom (pushforward_obj_obj_obj f ((sheafEquivKSheaf C X).inverse.obj F) U) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X F ((Opens.map f).obj U)) ≫
        F.obj.kRestrict ((Opens.map f).obj U) (Compacts.properPreimage hf K)
          (Set.preimage_mono h) := by
  rw [eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  -- the `eqToHom` of `pushforward_obj_obj_obj` is an identity
  refine Eq.trans ?_ (eqToHom_pushforward_obj_obj_obj_comp _ _ _ _).symm
  -- the component on `K` is the germ along `K` followed by the counit on `Y`
  refine (whisker_eq _ (KPresheaf.kGerm_toPresheafCounit_app _ K U h).symm).trans ?_
  refine (Presheaf.kGerm_toKPresheafFunctorMapApp_assoc
    ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F).hom K U h _).symm.trans ?_
  rw [sheafEquivKSheafInversePushforwardIso_hom_app]
  have h₁ : ((sheafEquivKSheaf C Y).counitIso.inv.app ((KSheaf.pushforward f hf).obj F)).hom.app
      (op K) ≫ ((KSheaf.pushforward f hf).obj F).obj.toPresheafCounit.app (op K) = 𝟙 _ := by
    exact ((ObjectProperty.ι _).mapIso
      ((sheafEquivKSheaf C Y).counitIso.app ((KSheaf.pushforward f hf).obj F))).inv_hom_id_app
        (op K)
  -- the composites are well typed only up to unfolding the pushforwards, which `rw` and `simp` do
  -- not do, so they are reassociated by hand
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  refine (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ h₁))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (Category.comp_id _))).trans ?_
  refine (Presheaf.kGerm_toKPresheafPushforwardIso_hom_app_assoc f hf _ K U h _).trans ?_
  rw [sheafEquivKSheaf_counitIso_hom_app_hom]
  exact KPresheaf.kGerm_toPresheafCounit_app _ _ _ _

/-- The inverse of a component of `sheafEquivKSheafInversePushforwardIso`, at a K-sheaf `F` on
`X`, sends a section of the sheaf of `f_* F` over an open `U ⊆ Y` to a section of the sheaf of
`F` over `f⁻¹(U)`, that is, by `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`, of the presheaf of
`F`, whose component on `f⁻¹(K)`, for a compact `K ⊆ U`, is the component of the given section on
`K`, read through `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj` for `f_* F`. The image under the
inverse, a section of `f_*` of the sheaf of `F` over `U`, is read as a section of the sheaf of
`F` over `f⁻¹(U)` by `TopCat.Sheaf.pushforward_obj_obj_obj`. -/
@[reassoc]
theorem sheafEquivKSheafInversePushforwardIso_inv_app_app_kRestrict (F : KSheaf C X)
    (U : Opens Y) (K : Compacts Y) (h : (K : Set Y) ⊆ U) :
    ((sheafEquivKSheafInversePushforwardIso f hf).inv.app F).hom.app (op U) ≫
        eqToHom (pushforward_obj_obj_obj f ((sheafEquivKSheaf C X).inverse.obj F) U) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X F ((Opens.map f).obj U)) ≫
        F.obj.kRestrict ((Opens.map f).obj U) (Compacts.properPreimage hf K)
          (Set.preimage_mono h) =
      eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C Y ((KSheaf.pushforward f hf).obj F) U) ≫
        ((KSheaf.pushforward f hf).obj F).obj.kRestrict U K h := by
  refine (whisker_eq _ (sheafEquivKSheafInversePushforwardIso_hom_app_app_kRestrict f hf F U K
    h).symm).trans ?_
  exact ((ObjectProperty.ι _).mapIso
    ((sheafEquivKSheafInversePushforwardIso f hf).app F)).inv_hom_id_app_assoc (op U) _

/-- Let `φ : f_* F ⟶ G` be a morphism of K-sheaves on `Y`. For a section of `f_*` of the sheaf of
`F` over an open `U ⊆ Y`, that is a section of the sheaf of `F` over `f⁻¹(U)`, its image under
`sheafEquivKSheafInversePushforwardIso` followed by the morphism of sheaves that `φ` gives has as
component on a compact `K ⊆ U` the component of the given section on any compact `L ⊆ f⁻¹(U)`
that contains `f⁻¹(K)`, restricted to `f⁻¹(K)` and followed by `φ` on `K`. The sections are read
as in `sheafEquivKSheafInversePushforwardIso_hom_app_app_kRestrict`. -/
@[reassoc]
theorem sheafEquivKSheafInversePushforwardIso_hom_app_comp_map_app_kRestrict {F : KSheaf C X}
    {G : KSheaf C Y} (φ : (KSheaf.pushforward f hf).obj F ⟶ G) (U : Opens Y) (K : Compacts Y)
    (hK : (K : Set Y) ⊆ U) (L : Compacts X) (hL : (L : Set X) ⊆ (Opens.map f).obj U)
    (hKL : Compacts.properPreimage hf K ≤ L) :
    ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F ≫
        (sheafEquivKSheaf C Y).inverse.map φ).hom.app (op U) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C Y G U) ≫ G.obj.kRestrict U K hK =
      eqToHom (pushforward_obj_obj_obj f ((sheafEquivKSheaf C X).inverse.obj F) U) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X F ((Opens.map f).obj U)) ≫
        F.obj.kRestrict ((Opens.map f).obj U) L hL ≫ F.obj.map (homOfLE hKL).op ≫
        φ.hom.app (op K) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    sheafEquivKSheaf_inverse_map_hom_app_comp_kRestrict,
    sheafEquivKSheafInversePushforwardIso_hom_app_app_kRestrict_assoc,
    ← KPresheaf.kRestrict_map _ _ (homOfLE hKL).op hL, Category.assoc]

section Comp

variable {Z : TopCat.{w}} [T2Space Z] [LocallyCompactSpace Z] (g : Y ⟶ Z) (hg : IsProperMap g)

/-- Tau Ceti's comparison `pushforwardSheafEquivKSheafFunctorIso` for a composite `f ≫ g` is the
comparison for `g` at `f_* P` followed by `g_*` of the comparison for `f` at `P`. -/
theorem pushforwardSheafEquivKSheafFunctorIso_hom_app_comp (P : Sheaf C X) :
    (pushforwardSheafEquivKSheafFunctorIso (f ≫ g) (hg.comp hf)).hom.app P =
      (pushforwardSheafEquivKSheafFunctorIso g hg).hom.app ((pushforward C f).obj P) ≫
        (KSheaf.pushforward g hg).map ((pushforwardSheafEquivKSheafFunctorIso f hf).hom.app P) := by
  refine ObjectProperty.hom_ext _ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    pushforwardSheafEquivKSheafFunctorIso_hom_app_hom]
  ext ⟨K⟩ : 2
  -- `erw`: this composition is of the natural transformations underlying morphisms of K-sheaves
  erw [NatTrans.comp_app, KSheaf.pushforward_map_hom_app]
  rw [pushforwardSheafEquivKSheafFunctorIso_hom_app_hom]
  -- on germs along `K`, both sides take the germ of a section over `U` to its germ along
  -- `(f ≫ g)⁻¹(K)` as a section over `(f ≫ g)⁻¹(U)`
  refine Presheaf.toKPresheaf_hom_ext _ fun U hU ↦ ?_
  exact (Presheaf.kGerm_toKPresheafPushforwardIso_hom_app (f ≫ g) (hg.comp hf) P.obj K U hU).trans
    ((Presheaf.kGerm_toKPresheafPushforwardIso_hom_app f hf P.obj _ _ _).symm.trans
      (Presheaf.kGerm_toKPresheafPushforwardIso_hom_app_assoc g hg _ K U hU _).symm)

-- The target of the composite on the right is `g_*` of a pushforward along `f`, which agrees
-- with the target of the left side only by unfolding the pushforwards. So `reassoc` cannot
-- reassociate the right side, and the `_assoc` form is stated by hand.
theorem pushforwardSheafEquivKSheafFunctorIso_hom_app_comp_assoc (P : Sheaf C X)
    {W : KSheaf C Z}
    (h : (KSheaf.pushforward (f ≫ g) (hg.comp hf)).obj ((sheafEquivKSheaf C X).functor.obj P) ⟶
      W) :
    (pushforwardSheafEquivKSheafFunctorIso (f ≫ g) (hg.comp hf)).hom.app P ≫ h =
      (pushforwardSheafEquivKSheafFunctorIso g hg).hom.app ((pushforward C f).obj P) ≫
        (KSheaf.pushforward g hg).map ((pushforwardSheafEquivKSheafFunctorIso f hf).hom.app P) ≫
          h :=
  (congrArg (· ≫ h) (pushforwardSheafEquivKSheafFunctorIso_hom_app_comp f hf g hg P)).trans
    (Category.assoc _ _ _)

/-- `sheafEquivKSheafInversePushforwardIso` for a composite `f ≫ g`, at a K-sheaf `F` on `X`, is
`g_*` of the comparison for `f` at `F` followed by the comparison for `g` at `f_* F`. -/
theorem sheafEquivKSheafInversePushforwardIso_hom_app_comp (F : KSheaf C X) :
    (sheafEquivKSheafInversePushforwardIso (f ≫ g) (hg.comp hf)).hom.app F =
      (pushforward C g).map ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F) ≫
        (sheafEquivKSheafInversePushforwardIso g hg).hom.app ((KSheaf.pushforward f hf).obj F) := by
  -- the image of the right side under the functor of the equivalence on `Z`, computed with the
  -- naturality of Tau Ceti's comparison for `g`
  have hR : (sheafEquivKSheaf C Z).functor.map
      ((pushforward C g).map ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F) ≫
        (sheafEquivKSheafInversePushforwardIso g hg).hom.app ((KSheaf.pushforward f hf).obj F)) =
      (pushforwardSheafEquivKSheafFunctorIso g hg).hom.app
          ((pushforward C f).obj ((sheafEquivKSheaf C X).inverse.obj F)) ≫
        (KSheaf.pushforward g hg).map ((pushforwardSheafEquivKSheafFunctorIso f hf).hom.app
          ((sheafEquivKSheaf C X).inverse.obj F)) ≫
        (KSheaf.pushforward g hg).map ((KSheaf.pushforward f hf).map
          ((sheafEquivKSheaf C X).counitIso.hom.app F)) ≫
        (sheafEquivKSheaf C Z).counitIso.inv.app
          ((KSheaf.pushforward g hg).obj ((KSheaf.pushforward f hf).obj F)) := by
    rw [Functor.map_comp,
      sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app,
      ← Functor.comp_map]
    -- `erw`: the naturality square is stated with the objects written through composite functors
    erw [(pushforwardSheafEquivKSheafFunctorIso g hg).hom.naturality_assoc]
    rw [Functor.comp_map,
      sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app,
      ← Functor.map_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    -- `erw`: the identity is that of `(𝟭 _).obj (f_* F)`
    erw [Category.comp_id]
    rw [Functor.map_comp]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  refine (sheafEquivKSheaf C Z).functor.map_injective (Eq.trans ?_ hR.symm)
  rw [sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app,
    pushforwardSheafEquivKSheafFunctorIso_hom_app_comp f hf g hg]
  exact Category.assoc _ _ _

-- As for `pushforwardSheafEquivKSheafFunctorIso_hom_app_comp_assoc`, the objects of the composite
-- on the right agree with those of the left side only by unfolding the pushforwards, so the
-- `_assoc` form is stated by hand.
theorem sheafEquivKSheafInversePushforwardIso_hom_app_comp_assoc (F : KSheaf C X)
    {W : Sheaf C Z}
    (h : (sheafEquivKSheaf C Z).inverse.obj ((KSheaf.pushforward (f ≫ g) (hg.comp hf)).obj F) ⟶
      W) :
    (sheafEquivKSheafInversePushforwardIso (f ≫ g) (hg.comp hf)).hom.app F ≫ h =
      (pushforward C g).map ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F) ≫
        (sheafEquivKSheafInversePushforwardIso g hg).hom.app ((KSheaf.pushforward f hf).obj F) ≫
          h :=
  (congrArg (· ≫ h) (sheafEquivKSheafInversePushforwardIso_hom_app_comp f hf g hg F)).trans
    (Category.assoc _ _ _)

end Comp

/-- Tau Ceti's comparison `pushforwardSheafEquivKSheafFunctorIso` for the identity of `X` is the
identity. -/
-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `𝟙 _ ≫ x = x`, for the left side `x`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side, which is that of the left side only up to unfolding, so
-- that `simp only` with this lemma proves its statement. A goal stated in the type of the left
-- side is left at `b = b` after the rewrite, since `simp` closes that only in the type of `b`;
-- `rw` closes it.
theorem pushforwardSheafEquivKSheafFunctorIso_hom_app_id (P : Sheaf C X) :
    Eq (α := (sheafEquivKSheaf C X).functor.obj ((pushforward C (𝟙 X)).obj P) ⟶
        (sheafEquivKSheaf C X).functor.obj ((pushforward C (𝟙 X)).obj P))
      ((pushforwardSheafEquivKSheafFunctorIso (𝟙 X) isProperMap_id).hom.app P) (𝟙 _) := by
  refine ObjectProperty.hom_ext _ ?_
  refine (pushforwardSheafEquivKSheafFunctorIso_hom_app_hom (𝟙 X) isProperMap_id P).trans ?_
  ext ⟨K⟩ : 2
  refine Presheaf.toKPresheaf_hom_ext _ fun U hU ↦ ?_
  -- the germ along `K` of a section over `U` is sent to its germ along the preimage of `K` under
  -- the identity, which is that germ
  exact (Presheaf.kGerm_toKPresheafPushforwardIso_hom_app (𝟙 X) isProperMap_id P.obj K U hU).trans
    (Category.comp_id _).symm

/-- `sheafEquivKSheafInversePushforwardIso` for the identity of `X` is the identity. -/
-- Not `@[simp]`, for the reason given at `pushforwardSheafEquivKSheafFunctorIso_hom_app_id`.
-- Stated in the type of the right side, as `pushforwardSheafEquivKSheafFunctorIso_hom_app_id` is.
theorem sheafEquivKSheafInversePushforwardIso_hom_app_id (F : KSheaf C X) :
    Eq (α := (pushforward C (𝟙 X)).obj ((sheafEquivKSheaf C X).inverse.obj F) ⟶
        (pushforward C (𝟙 X)).obj ((sheafEquivKSheaf C X).inverse.obj F))
      ((sheafEquivKSheafInversePushforwardIso (𝟙 X) isProperMap_id).hom.app F) (𝟙 _) := by
  refine (sheafEquivKSheaf C X).functor.map_injective
    (((sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app _ _ F).trans
      ?_).trans ((sheafEquivKSheaf C X).functor.map_id _).symm)
  -- the pushforward along the identity of the counit on `X` is that counit
  exact (congrArg (· ≫ _) (pushforwardSheafEquivKSheafFunctorIso_hom_app_id
      ((sheafEquivKSheaf C X).inverse.obj F))).trans
    ((Category.id_comp _).trans ((sheafEquivKSheaf C X).counitIso.hom_inv_id_app F))

end TopCat.Sheaf

namespace TopCat.Sheaf

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C] {X Y : TopCat.{w}}
  (f : X ⟶ Y) (hf : IsProperMap f)

/-- **Germs of the pushforward of a sheaf along a proper map.** For a sheaf `F` on `X` and a
proper map `f : X ⟶ Y`, the germs of `f_* F` along a compact `K ⊆ Y` are the germs of `F` along
`f⁻¹(K)`. It is Tau Ceti's `TopCat.Presheaf.toKPresheafPushforwardIso` for the presheaf of `F`,
with its source written as the K-presheaf of the presheaf of the sheaf `f_* F`. -/
noncomputable def toKPresheafPushforwardIso (F : Sheaf C X) :
    Presheaf.toKPresheaf ((pushforward C f).obj F).obj ≅
      (KPresheaf.pushforward f hf).obj (Presheaf.toKPresheaf F.obj) :=
  Presheaf.toKPresheafPushforwardIso f hf F.obj

theorem toKPresheafPushforwardIso_def (F : Sheaf C X) :
    toKPresheafPushforwardIso f hf F = Presheaf.toKPresheafPushforwardIso f hf F.obj :=
  (rfl)

/-- `toKPresheafPushforwardIso` sends the germ along `K` of a section of `f_* F` over `U` to the
germ along `f⁻¹(K)` of the same section of `F` over `f⁻¹(U)`. -/
-- Not `@[simp]`: `simp` rewrites the presheaf of `f_* F` on the left to a presheaf pushforward
-- (Mathlib's `TopCat.Sheaf.pushforward_obj_val`); the simp form is
-- `kGerm_presheafPushforward_toKPresheafPushforwardIso_hom_app`.
@[reassoc]
theorem kGerm_toKPresheafPushforwardIso_hom_app (F : Sheaf C X) (K : Compacts Y) (U : Opens Y)
    (h : (K : Set Y) ⊆ U) :
    Presheaf.kGerm ((pushforward C f).obj F).obj K U h ≫
        (toKPresheafPushforwardIso f hf F).hom.app (op K) =
      Presheaf.kGerm F.obj (Compacts.properPreimage hf K) ((Opens.map f).obj U)
        (Set.preimage_mono h) :=
  Presheaf.kGerm_toKPresheafPushforwardIso_hom_app f hf F.obj K U h

/-- `kGerm_toKPresheafPushforwardIso_hom_app` with the germ taken in the presheaf pushforward of
the presheaf of `F`, the form to which `simp` rewrites the presheaf of `f_* F`. -/
@[simp, reassoc]
theorem kGerm_presheafPushforward_toKPresheafPushforwardIso_hom_app (F : Sheaf C X)
    (K : Compacts Y) (U : Opens Y) (h : (K : Set Y) ⊆ U) :
    Presheaf.kGerm ((Presheaf.pushforward C f).obj F.obj) K U h ≫
        (toKPresheafPushforwardIso f hf F).hom.app (op K) =
      Presheaf.kGerm F.obj (Compacts.properPreimage hf K) ((Opens.map f).obj U)
        (Set.preimage_mono h) :=
  Presheaf.kGerm_toKPresheafPushforwardIso_hom_app f hf F.obj K U h

/-- `toKPresheafPushforwardIso` is natural in the sheaf: for `φ : F₁ ⟶ F₂`, the map of
K-presheaves induced by `f_* φ`, followed by the comparison for `F₂`, is the comparison for `F₁`
followed by the pushforward of the map of K-presheaves induced by `φ`. -/
@[reassoc]
theorem toKPresheafFunctorMap_pushforward_map_comp_toKPresheafPushforwardIso_hom
    {F₁ F₂ : Sheaf C X} (φ : F₁ ⟶ F₂) :
    Presheaf.toKPresheafFunctorMap ((pushforward C f).map φ).hom ≫
        (toKPresheafPushforwardIso f hf F₂).hom =
      (toKPresheafPushforwardIso f hf F₁).hom ≫
        (KPresheaf.pushforward f hf).map (Presheaf.toKPresheafFunctorMap φ.hom) := by
  have h := (Presheaf.pushforwardToKPresheafFunctorIso (C := C) f hf).hom.naturality φ.hom
  rw [Functor.comp_map, Functor.comp_map, Presheaf.toKPresheafFunctor_map,
    Presheaf.toKPresheafFunctor_map, Presheaf.pushforwardToKPresheafFunctorIso_hom_app,
    Presheaf.pushforwardToKPresheafFunctorIso_hom_app, ← pushforward_map] at h
  rw [toKPresheafPushforwardIso_def, toKPresheafPushforwardIso_def]
  simpa only [pushforward_obj_val] using h

end TopCat.Sheaf

end
