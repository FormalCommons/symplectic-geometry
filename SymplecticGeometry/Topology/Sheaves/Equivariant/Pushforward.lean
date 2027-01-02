/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange.Basic
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom

/-!
# Pushforward of an equivariant sheaf along an equivariant map

Let a monoid `G` act on spaces `Y₁` and `Y` through `σ : G →* (Y₁ ≃ₜ Y₁)` and
`ρ : G →* (Y ≃ₜ Y)`, let `j : Y₁ ⟶ Y` be a continuous map with `j ∘ σ(g) = ρ(g) ∘ j` for all `g`,
and let `e` be a `G`-equivariant structure on a sheaf `F` on `Y₁`, as in
`SymplecticGeometry/Topology/Sheaves/Equivariant/Basic.lean`. Then the pushforward `j_* F` is
`G`-equivariant: the isomorphism of `g` is
`ρ(g)_* j_* F = (j ≫ ρ(g))_* F = (σ(g) ≫ j)_* F = j_* σ(g)_* F ≅ j_* F`, the pushforward along `j`
of the isomorphism of `g` of `e`, read through the square `σ(g) ≫ j = j ≫ ρ(g)`. On sections over
`V`, it is the isomorphism of `g` of `e` over `j⁻¹ V`, after the restriction along
`j⁻¹ (ρ(g)⁻¹ V) = σ(g)⁻¹ (j⁻¹ V)`. The pushforward along `j` of an equivariant morphism is
equivariant for these structures. For `G`-invariant maps `p₁ : Y₁ ⟶ X₁` and `p : Y ⟶ X` and a
map `i : X₁ ⟶ X` with `p₁ ≫ i = j ≫ p`, the pushforward along `i` of the invariant sections of
`p₁_* F` is the sheaf of invariant sections of `p_* j_* F`.

For a group `G` and a commutative square `f' ≫ j = j' ≫ f` of equivariant maps, the base change
morphism `f^* j_* F ⟶ j'_* f'^* F` (`TopCat.Sheaf.pullbackPushforwardBaseChange`) is equivariant,
from the pullback along `f` of the structure of `j_* F` to the pushforward along `j'` of the
pullback of `e` along `f'`. The proof checks this on the images of sections under the unit of the
pullback adjunction (`EquivariantStructure.IsHom.of_pullbackPushforwardUnit_app`), where the base
change morphism is the unit along `f'` followed by a restriction
(`TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app`).
For a subset `Z` of `Y` that each `ρ g` maps into itself, the square of the inclusions
`i : Z → Y`, `i₁ : j ⁻¹' Z → Y₁` with `j` and its restriction `j_Z : j ⁻¹' Z → Z` gives the case
of the restriction to `Z` of the structure of `j_* F` and the pushforward along `j_Z` of the
restriction of `e`; for an open `W`, the same square with the inclusions written
`Opens.ofHomVal` gives it for `restrictOpen`.

## Main declarations

* `SymplecticGeometry.EquivariantStructure.pushforward`: the equivariant structure of `j_* F`,
  with its isomorphisms on sections (`EquivariantStructure.pushforward_iso_hom_app` and
  `EquivariantStructure.pushforward_iso_inv_app`), and its restriction along a monoid hom
  `π : H →* G` (`EquivariantStructure.comap_pushforward`).
* `SymplecticGeometry.EquivariantStructure.pushforwardAction_pushforward`: for a `G`-invariant map
  `p : Y ⟶ X`, the action of `g` on `p_* j_* F` for this structure is that of `g` on
  `(j ≫ p)_* F` for `e`.
* `SymplecticGeometry.EquivariantStructure.IsHom.pushforward`: the pushforward along `j` of an
  equivariant morphism is equivariant; for an isomorphism `j`, a morphism whose pushforward is
  equivariant is equivariant (`EquivariantStructure.IsHom.of_pushforward`).
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardCompIso`: for a `G`-invariant map
  `p : Y ⟶ X`, the invariant sections of `(j ≫ p)_* F` for `e` are those of `p_* j_* F` for the
  pushforward structure, naturally in equivariant morphisms
  (`EquivariantStructure.invariantPushforwardMap_comp_invariantPushforwardCompIso_hom`).
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPushforwardIsoOfComm`: for
  `G`-invariant maps `p₁ : Y₁ ⟶ X₁` and `p : Y ⟶ X` and a map `i : X₁ ⟶ X` with
  `p₁ ≫ i = j ≫ p`, the isomorphism `i_* (p₁_* F)^G ≅ (p_* j_* F)^G`, with its value on sections
  and its naturality in equivariant morphisms.
* `SymplecticGeometry.EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app`: the base
  change morphism of a commutative square of equivariant maps is equivariant;
  `EquivariantStructure.IsHom.restrict_pushforward_pullbackPushforwardBaseChange_app` is the
  case of the restriction to an invariant subset,
  `EquivariantStructure.IsHom.restrictOpen_pushforward_pullbackPushforwardBaseChange_app` that of
  the restriction to an invariant open, and
  `EquivariantStructure.IsHom.comap_pullbackPushforwardBaseChange_app` the case of a square whose
  maps `f`, `f'` are equivariant along a hom of groups `π : G →* G'`, for the restrictions
  along `π`.

## Implementation notes

The isomorphism of `g` is a composite of Mathlib's comparisons `TopCat.Presheaf.Pushforward.comp`
and `TopCat.Presheaf.pushforwardEq`, so that it is natural without a proof; its components are
then stated through `TopCat.Sheaf.pushforwardObjObjIso`, as in
`SymplecticGeometry/Topology/Sheaves/Equivariant/Pullback.lean`.

## References

* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u v

namespace SymplecticGeometry

namespace EquivariantStructure

section General

variable {G : Type*} [Monoid G] {Y₁ Y : TopCat.{u}} {σ : G →* (Y₁ ≃ₜ Y₁)} {ρ : G →* (Y ≃ₜ Y)}
  {C : Type*} [Category* C] {F : Y₁.Sheaf C} (e : EquivariantStructure σ F) (j : Y₁ ⟶ Y)

/-- The isomorphism `ρ(g)_* j_* F ≅ j_* F` of the equivariant structure on the pushforward: the
comparison `ρ(g)_* j_* F = (j ≫ ρ(g))_* F = (σ(g) ≫ j)_* F = j_* σ(g)_* F`, followed by the
pushforward along `j` of the isomorphism of `g` of `e`. -/
def pushforwardIso (hj : ∀ g y, j (σ g y) = ρ g (j y)) (g : G) :
    (Presheaf.pushforward C (actionHom ρ g)).obj ((Sheaf.pushforward C j).obj F).obj ≅
      ((Sheaf.pushforward C j).obj F).obj :=
  (Presheaf.Pushforward.comp j (actionHom ρ g) F.obj).symm ≪≫
    Presheaf.pushforwardEq (actionHom_comp_eq_comp_actionHom j hj g).symm F.obj ≪≫
    Presheaf.Pushforward.comp (actionHom σ g) j F.obj ≪≫
    (Presheaf.pushforward C j).mapIso (e.iso g)

theorem pushforwardIso_def (hj : ∀ g y, j (σ g y) = ρ g (j y)) (g : G) :
    e.pushforwardIso j hj g =
      (Presheaf.Pushforward.comp j (actionHom ρ g) F.obj).symm ≪≫
        Presheaf.pushforwardEq (actionHom_comp_eq_comp_actionHom j hj g).symm F.obj ≪≫
        Presheaf.Pushforward.comp (actionHom σ g) j F.obj ≪≫
        (Presheaf.pushforward C j).mapIso (e.iso g) := (rfl)

/-- On sections over `V`, read through `TopCat.Sheaf.pushforwardObjObjIso` as sections of `F`,
the isomorphism `pushforwardIso` of `g` restricts along `j⁻¹ (ρ(g)⁻¹ V) = σ(g)⁻¹ (j⁻¹ V)` and
applies the isomorphism of `g` of `e` over `j⁻¹ V`. -/
theorem pushforwardIso_hom_app (hj : ∀ g y, j (σ g y) = ρ g (j y)) (g : G) (V : Opens Y) :
    (e.pushforwardIso j hj g).hom.app (op V) =
      (Sheaf.pushforwardObjObjIso j F ((Opens.map (actionHom ρ g)).obj V)).hom ≫
        F.obj.map (eqToHom (congrArg op (map_map_actionHom_obj j hj g V))) ≫
        (e.iso g).hom.app (op ((Opens.map j).obj V)) ≫ (Sheaf.pushforwardObjObjIso j F V).inv := by
  rw [pushforwardIso_def, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforwardEq_hom_app, Functor.mapIso_hom,
    Presheaf.pushforward_map_app', Sheaf.pushforwardObjObjIso_hom_def,
    Sheaf.pushforwardObjObjIso_inv_def]
  simp

/-- On sections over `V`, read through `TopCat.Sheaf.pushforwardObjObjIso` as sections of `F`,
the inverse of `pushforwardIso` of `g` applies the inverse of the isomorphism of `g` of `e` over
`j⁻¹ V` and restricts along `σ(g)⁻¹ (j⁻¹ V) = j⁻¹ (ρ(g)⁻¹ V)`. -/
theorem pushforwardIso_inv_app (hj : ∀ g y, j (σ g y) = ρ g (j y)) (g : G) (V : Opens Y) :
    (e.pushforwardIso j hj g).inv.app (op V) =
      (Sheaf.pushforwardObjObjIso j F V).hom ≫ (e.iso g).inv.app (op ((Opens.map j).obj V)) ≫
        F.obj.map (eqToHom (congrArg op (map_map_actionHom_obj j hj g V).symm)) ≫
        (Sheaf.pushforwardObjObjIso j F ((Opens.map (actionHom ρ g)).obj V)).inv := by
  rw [← cancel_epi ((e.pushforwardIso j hj g).hom.app (op V)), Iso.hom_inv_id_app,
    pushforwardIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id]

/-- The pushforward `j_* F` of a `G`-equivariant sheaf `F` along a map `j` with
`j ∘ σ(g) = ρ(g) ∘ j` is `G`-equivariant: the isomorphism `ρ(g)_* j_* F ≅ j_* F` of `g` is the
pushforward along `j` of that of `e`, read through `σ(g) ≫ j = j ≫ ρ(g)`. On sections over `V`, it
is the isomorphism of `g` of `e` over `j⁻¹ V` (`pushforward_iso_hom_app`). -/
def pushforward (hj : ∀ g y, j (σ g y) = ρ g (j y)) :
    EquivariantStructure ρ ((Sheaf.pushforward C j).obj F) :=
  mk' ρ (e.pushforwardIso j hj)
    (fun V ↦ by
      rw [pushforwardIso_hom_app, e.iso_one_hom_app, ← Functor.map_comp_assoc, eqToHom_trans,
        ← Category.assoc, Iso.comp_inv_eq, Sheaf.pushforwardObjObjIso_hom_naturality]
      -- both restrictions go between the same two opens
      exact congrArg (_ ≫ F.obj.map ·) (Subsingleton.elim _ _))
    (fun g h V ↦ by
      rw [pushforwardIso_hom_app, pushforwardIso_hom_app, pushforwardIso_hom_app,
        e.iso_mul_hom_app]
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        Sheaf.pushforwardObjObjIso_hom_naturality_assoc]
      rw [← (e.iso h).hom.naturality_assoc, Presheaf.pushforward_obj_map]
      simp only [← Functor.map_comp_assoc]
      -- both restrictions go between the same two opens
      exact congrArg (_ ≫ F.obj.map · ≫ _) (Subsingleton.elim _ _))

@[simp]
theorem pushforward_iso (hj : ∀ g y, j (σ g y) = ρ g (j y)) (g : G) :
    (e.pushforward j hj).iso g = e.pushforwardIso j hj g :=
  mk'_iso _ _ _ g

/-- On sections over `V`, read through `TopCat.Sheaf.pushforwardObjObjIso` as sections of `F`,
the isomorphism of `g` of `pushforward` restricts along `j⁻¹ (ρ(g)⁻¹ V) = σ(g)⁻¹ (j⁻¹ V)` and
applies the isomorphism of `g` of `e` over `j⁻¹ V`. -/
theorem pushforward_iso_hom_app (hj : ∀ g y, j (σ g y) = ρ g (j y)) (g : G) (V : Opens Y) :
    ((e.pushforward j hj).iso g).hom.app (op V) =
      (Sheaf.pushforwardObjObjIso j F ((Opens.map (actionHom ρ g)).obj V)).hom ≫
        F.obj.map (eqToHom (congrArg op (map_map_actionHom_obj j hj g V))) ≫
        (e.iso g).hom.app (op ((Opens.map j).obj V)) ≫ (Sheaf.pushforwardObjObjIso j F V).inv := by
  rw [pushforward_iso, pushforwardIso_hom_app]

/-- On sections over `V`, read through `TopCat.Sheaf.pushforwardObjObjIso` as sections of `F`,
the inverse of the isomorphism of `g` of `pushforward` applies the inverse of the isomorphism of
`g` of `e` over `j⁻¹ V` and restricts along `σ(g)⁻¹ (j⁻¹ V) = j⁻¹ (ρ(g)⁻¹ V)`. -/
theorem pushforward_iso_inv_app (hj : ∀ g y, j (σ g y) = ρ g (j y)) (g : G) (V : Opens Y) :
    ((e.pushforward j hj).iso g).inv.app (op V) =
      (Sheaf.pushforwardObjObjIso j F V).hom ≫ (e.iso g).inv.app (op ((Opens.map j).obj V)) ≫
        F.obj.map (eqToHom (congrArg op (map_map_actionHom_obj j hj g V).symm)) ≫
        (Sheaf.pushforwardObjObjIso j F ((Opens.map (actionHom ρ g)).obj V)).inv := by
  rw [pushforward_iso, pushforwardIso_inv_app]

/-- Restricting the group along a monoid hom `π : H →* G` commutes with the pushforward along
`j`: the restriction along `π` of `j_* e` is the pushforward along `j` of the restriction of
`e`. -/
theorem comap_pushforward {H : Type*} [Monoid H] (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (π : H →* G) :
    (e.pushforward j hj).comap π = (e.comap π).pushforward j (fun g ↦ hj (π g)) :=
  EquivariantStructure.ext (funext fun g ↦ by
    rw [comap_iso, pushforward_iso, pushforward_iso, pushforwardIso_def, pushforwardIso_def,
      comap_iso]
    -- `rfl`: the action of `g` through `ρ.comp π` is, by definition, that of `π g`
    rfl)

variable {F₁ F₂ : Y₁.Sheaf C} {e₁ : EquivariantStructure σ F₁} {e₂ : EquivariantStructure σ F₂}
  {φ : F₁ ⟶ F₂}

/-- The pushforward along an equivariant map `j` of an equivariant morphism is equivariant for the
pushforward structures. -/
theorem IsHom.pushforward (hφ : IsHom e₁ e₂ φ) (hj : ∀ g y, j (σ g y) = ρ g (j y)) :
    IsHom (e₁.pushforward j hj) (e₂.pushforward j hj) ((Sheaf.pushforward C j).map φ) where
  comm g := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app',
      pushforward_iso_hom_app, pushforward_iso_hom_app, ← cancel_mono
        (Sheaf.pushforwardObjObjIso j F₂ V).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
      Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc]
    rw [← φ.hom.naturality_assoc, hφ.comm_app]

/-- A morphism of sheaves on `Y₁` is equivariant if its pushforward along an isomorphism
`H : Y₁ ≅ Y` with `H ∘ σ(g) = ρ(g) ∘ H` is equivariant for the pushforward structures: the
converse of `IsHom.pushforward` for an isomorphism. -/
theorem IsHom.of_pushforward {H : Y₁ ≅ Y} (hH : ∀ g y, H.hom (σ g y) = ρ g (H.hom y))
    (h : IsHom (e₁.pushforward H.hom hH) (e₂.pushforward H.hom hH)
      ((Sheaf.pushforward C H.hom).map φ)) :
    IsHom e₁ e₂ φ where
  comm g := by
    refine NatTrans.ext (funext fun ⟨W⟩ ↦ ?_)
    -- every open of `Y₁` is the preimage of an open of `Y` under `H`
    obtain ⟨V, rfl⟩ : ∃ V, (Opens.map H.hom).obj V = W :=
      ⟨(Opens.map H.inv).obj W, by ext x; simp⟩
    have := NatTrans.congr_app (h.comm g) (op V)
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app',
      pushforward_iso_hom_app, pushforward_iso_hom_app, ← cancel_mono
        (Sheaf.pushforwardObjObjIso H.hom F₂ V).hom] at this
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
      Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc] at this
    rw [← φ.hom.naturality_assoc] at this
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app']
    -- both sides of `this` begin with the same isomorphisms
    simp only [eqToHom_map, cancel_epi] at this
    exact this

end General

section Invariants

variable {G : Type*} [Monoid G] {Y₁ Y : TopCat.{u}} {σ : G →* (Y₁ ≃ₜ Y₁)} {ρ : G →* (Y ≃ₜ Y)}
  {k : Type v} [Ring k] {X : TopCat.{u}} {F : Y₁.Sheaf (ModuleCat.{u} k)}
  (e : EquivariantStructure σ F) (j : Y₁ ⟶ Y) (p : Y ⟶ X)

/-- For a `G`-invariant map `p : Y ⟶ X`, the action of `g` on `p_* j_* F` for the pushforward
structure is the action of `g` on `(j ≫ p)_* F` for `e`, read through the identification
`TopCat.Sheaf.pushforwardComp` of `(j ≫ p)_* F` with `p_* j_* F`. -/
theorem pushforwardAction_pushforward (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hp : ∀ g y, p (ρ g y) = p y) (g : G) :
    (e.pushforward j hj).pushforwardAction p hp g =
      ((Sheaf.pushforwardComp _ j p).inv.app F).hom ≫
        e.pushforwardAction (j ≫ p)
          (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp) g ≫
        ((Sheaf.pushforwardComp _ j p).hom.app F).hom := by
  refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, pushforwardAction_app, pushforwardAction_app,
    pushforward_iso_hom_app, ← cancel_mono (Sheaf.pushforwardObjObjIso p _ U).hom,
    ← cancel_mono (Sheaf.pushforwardObjObjIso j F ((Opens.map p).obj U)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
    Sheaf.pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    Sheaf.pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    Sheaf.pushforwardObjObjIso_hom_naturality_assoc]
  rw [← (e.iso g).hom.naturality, Presheaf.pushforward_obj_map]
  simp only [← Functor.map_comp_assoc]
  -- both restrictions go between the same two opens
  exact congrArg (_ ≫ _ ≫ F.obj.map · ≫ _) (Subsingleton.elim _ _)

/-- The identification `TopCat.Sheaf.pushforwardComp` of `(j ≫ p)_* F` with `p_* j_* F` takes the
action of `g` on `(j ≫ p)_* F` to the action of `g` on `p_* j_* F` for the pushforward
structure: `pushforwardAction_pushforward` as a commuting square of morphisms of sheaves. -/
theorem homMk_pushforwardAction_comp_pushforwardComp_hom_app
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hp : ∀ g y, p (ρ g y) = p y) (g : G) :
    ObjectProperty.homMk (e.pushforwardAction (j ≫ p)
        (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp) g) ≫
        (Sheaf.pushforwardComp _ j p).hom.app F =
      (Sheaf.pushforwardComp _ j p).hom.app F ≫
        ObjectProperty.homMk ((e.pushforward j hj).pushforwardAction p hp g) := by
  ext1
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.homMk_hom, ObjectProperty.homMk_hom, pushforwardAction_pushforward,
    ← ObjectProperty.FullSubcategory.comp_hom_assoc, Iso.hom_inv_id_app,
    ObjectProperty.FullSubcategory.id_hom]
  exact (Category.id_comp _).symm

/-- The identification `TopCat.Sheaf.pushforwardComp` of `(j ≫ p)_* F` with `p_* j_* F` is
natural as a morphism of the functors `SingleObj G ⥤ X.Sheaf (ModuleCat k)` given by the action
of `G` on `(j ≫ p)_* F` and by its action on `p_* j_* F` for the pushforward structure
(`homMk_pushforwardAction_comp_pushforwardComp_hom_app`). -/
theorem singleObjFunctor_map_comp_pushforwardComp_hom_app (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hp : ∀ g y, p (ρ g y) = p y) {a b : SingleObj G} (g : a ⟶ b) :
    (SingleObj.functor (e.pushforwardActionHom (j ≫ p)
        (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp))).map g ≫
        (Sheaf.pushforwardComp _ j p).hom.app F =
      (Sheaf.pushforwardComp _ j p).hom.app F ≫
        (SingleObj.functor ((e.pushforward j hj).pushforwardActionHom p hp)).map g := by
  simpa only [SingleObj.functor_map, pushforwardActionHom_apply_asHom] using
    e.homMk_pushforwardAction_comp_pushforwardComp_hom_app j p hj hp g

/-- For a `G`-invariant map `p : Y ⟶ X`, the sheaf of invariant sections of `(j ≫ p)_* F` for `e`
is that of `p_* j_* F` for the pushforward structure, through the identification
`TopCat.Sheaf.pushforwardComp` of `(j ≫ p)_* F` with `p_* j_* F`, which intertwines the two
actions (`pushforwardAction_pushforward`). -/
noncomputable def invariantPushforwardCompIso (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hp : ∀ g y, p (ρ g y) = p y) :
    e.invariantPushforward (j ≫ p) (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp) ≅
      (e.pushforward j hj).invariantPushforward p hp :=
  Limits.IsLimit.conePointsIsoOfNatIso
    (e.isLimitInvariantPushforwardCone (j ≫ p)
      (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp))
    ((e.pushforward j hj).isLimitInvariantPushforwardCone p hp)
    (NatIso.ofComponents (fun _ ↦ (Sheaf.pushforwardComp _ j p).app F)
      (e.singleObjFunctor_map_comp_pushforwardComp_hom_app j p hj hp))

theorem invariantPushforwardCompIso_def (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hp : ∀ g y, p (ρ g y) = p y) :
    e.invariantPushforwardCompIso j p hj hp =
      Limits.IsLimit.conePointsIsoOfNatIso
        (e.isLimitInvariantPushforwardCone (j ≫ p)
          (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp))
        ((e.pushforward j hj).isLimitInvariantPushforwardCone p hp)
        (NatIso.ofComponents (fun _ ↦ (Sheaf.pushforwardComp _ j p).app F)
          (e.singleObjFunctor_map_comp_pushforwardComp_hom_app j p hj hp)) :=
  (rfl)

/-- The isomorphism `invariantPushforwardCompIso`, followed by the inclusion of the invariant
sections into `p_* j_* F`, is the inclusion into `(j ≫ p)_* F` followed by the identification
`TopCat.Sheaf.pushforwardComp`. -/
@[reassoc]
theorem invariantPushforwardCompIso_hom_comp_invariantPushforwardι
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hp : ∀ g y, p (ρ g y) = p y) :
    (e.invariantPushforwardCompIso j p hj hp).hom ≫
        (e.pushforward j hj).invariantPushforwardι p hp =
      e.invariantPushforwardι (j ≫ p)
          (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp) ≫
        (Sheaf.pushforwardComp _ j p).hom.app F :=
  Limits.IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ (SingleObj.star G)

/-- On sections over `U`, read through `invariantPushforwardObjEquiv` on both sides and as
sections of `F` through `TopCat.Sheaf.pushforwardObjObjIso`, `invariantPushforwardCompIso` takes
an invariant section of `F` over `(j ≫ p)⁻¹ U` to its restriction along the equality of that open
with `j⁻¹ (p⁻¹ U)`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardCompIso_hom_app_apply
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X)
    (s : (e.invariantPushforward (j ≫ p)
      (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp)).obj.obj (op U)) :
    (Sheaf.pushforwardObjObjIso j F ((Opens.map p).obj U)).hom
        ((e.pushforward j hj).invariantPushforwardObjEquiv p hp U
          ((e.invariantPushforwardCompIso j p hj hp).hom.hom.app (op U) s)) =
      F.obj.map (eqToHom (congrArg op (Opens.map_comp_obj j p U)))
        (e.invariantPushforwardObjEquiv (j ≫ p)
          (comp_apply_eq_of_semiconj_of_apply_eq (MonoidHom.id G) hj hp) U s :
          F.obj.obj (op ((Opens.map (j ≫ p)).obj U))) := by
  have key := congrArg (fun φ ↦ φ.hom.app (op U) ≫ (Sheaf.pushforwardObjObjIso p _ U).hom ≫
      (Sheaf.pushforwardObjObjIso j F ((Opens.map p).obj U)).hom)
    (e.invariantPushforwardCompIso_hom_comp_invariantPushforwardι j p hj hp)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    Sheaf.pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom] at key
  rw [coe_invariantPushforwardObjEquiv_apply, coe_invariantPushforwardObjEquiv_apply]
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom key s

section Naturality

variable {F₁ F₂ : Y₁.Sheaf (ModuleCat.{u} k)} {e₁ : EquivariantStructure σ F₁}
  {e₂ : EquivariantStructure σ F₂} {φ : F₁ ⟶ F₂}

/-- The isomorphism `invariantPushforwardCompIso` of `((j ≫ p)_* F)^G` with `(p_* j_* F)^G` is
natural in equivariant morphisms `φ : F₁ ⟶ F₂`: it takes the morphism of invariant sections of
`(j ≫ p)_* F₁` and `(j ≫ p)_* F₂` that `φ` induces to the one of `p_* j_* F₁` and `p_* j_* F₂`
that the pushforward `j_* φ` induces. -/
@[reassoc]
theorem invariantPushforwardMap_comp_invariantPushforwardCompIso_hom (hφ : IsHom e₁ e₂ φ)
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hp : ∀ g y, p (ρ g y) = p y) :
    invariantPushforwardMap (j ≫ p) (fun g y ↦ by simp [hj, hp]) φ hφ ≫
        (e₂.invariantPushforwardCompIso j p hj hp).hom =
      (e₁.invariantPushforwardCompIso j p hj hp).hom ≫
        invariantPushforwardMap p hp ((Sheaf.pushforward _ j).map φ) (hφ.pushforward j hj) := by
  rw [← Iso.inv_comp_eq]
  refine invariantPushforwardMap_unique _ _ (hφ.pushforward j hj) _ ?_
  rw [Category.assoc, Category.assoc, invariantPushforwardCompIso_hom_comp_invariantPushforwardι,
    invariantPushforwardMap_comp_invariantPushforwardι_assoc,
    Sheaf.pushforwardComp_hom_naturality j p φ,
    ← invariantPushforwardCompIso_hom_comp_invariantPushforwardι_assoc, Iso.inv_hom_id_assoc]

end Naturality

variable {X₁ : TopCat.{u}} (p₁ : Y₁ ⟶ X₁) (i : X₁ ⟶ X)

/-- For `G`-invariant maps `p₁ : Y₁ ⟶ X₁` and `p : Y ⟶ X` and a continuous map `i : X₁ ⟶ X` with
`p₁ ≫ i = j ≫ p`, the pushforward along `i` of the sheaf of invariant sections of `p₁_* F` for
`e` is the sheaf of invariant sections of `p_* j_* F` for the pushforward structure: the
isomorphism `invariantPushforwardPushforwardIso` for `p₁ ≫ i = j ≫ p`, followed by
`invariantPushforwardCompIso`. -/
noncomputable def invariantPushforwardPushforwardIsoOfComm (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hp₁ : ∀ g y, p₁ (σ g y) = p₁ y) (hp : ∀ g y, p (ρ g y) = p y) (h : p₁ ≫ i = j ≫ p) :
    (Sheaf.pushforward _ i).obj (e.invariantPushforward p₁ hp₁) ≅
      (e.pushforward j hj).invariantPushforward p hp :=
  e.invariantPushforwardPushforwardIso p₁ hp₁ h ≪≫
    e.invariantPushforwardCompIso j p hj hp

theorem invariantPushforwardPushforwardIsoOfComm_def (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hp₁ : ∀ g y, p₁ (σ g y) = p₁ y) (hp : ∀ g y, p (ρ g y) = p y) (h : p₁ ≫ i = j ≫ p) :
    e.invariantPushforwardPushforwardIsoOfComm j p p₁ i hj hp₁ hp h =
      e.invariantPushforwardPushforwardIso p₁ hp₁ h ≪≫
        e.invariantPushforwardCompIso j p hj hp :=
  (rfl)

/-- On sections over an open `U` of `X`, read through `invariantPushforwardObjEquiv` on both
sides, `invariantPushforwardPushforwardIsoOfComm` takes an invariant section of `F` over
`p₁⁻¹ (i⁻¹ U)`, read as a section over `U` of the pushforward along `i` through
`TopCat.Sheaf.pushforwardObjObjIso`, to its restriction along the equality of that open with
`j⁻¹ (p⁻¹ U)`, read as a section of `j_* F` over `p⁻¹ U`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIsoOfComm_hom_app_apply
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hp₁ : ∀ g y, p₁ (σ g y) = p₁ y)
    (hp : ∀ g y, p (ρ g y) = p y) (h : p₁ ≫ i = j ≫ p) (U : Opens X)
    (s : (e.invariantPushforward p₁ hp₁).obj.obj (op ((Opens.map i).obj U))) :
    (Sheaf.pushforwardObjObjIso j F ((Opens.map p).obj U)).hom
        ((e.pushforward j hj).invariantPushforwardObjEquiv p hp U
          ((e.invariantPushforwardPushforwardIsoOfComm j p p₁ i hj hp₁ hp h).hom.hom.app (op U)
            ((Sheaf.pushforwardObjObjIso i (e.invariantPushforward p₁ hp₁) U).inv s))) =
      F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h]))
        (e.invariantPushforwardObjEquiv p₁ hp₁ ((Opens.map i).obj U) s :
          F.obj.obj (op ((Opens.map p₁).obj ((Opens.map i).obj U)))) := by
  rw [invariantPushforwardPushforwardIsoOfComm_def, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardCompIso_hom_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_hom_app_apply,
    ← ConcreteCategory.comp_apply, ← F.obj.map_comp, eqToHom_trans]

variable {F₁ F₂ : Y₁.Sheaf (ModuleCat.{u} k)} {e₁ : EquivariantStructure σ F₁}
  {e₂ : EquivariantStructure σ F₂} {φ : F₁ ⟶ F₂}

/-- The isomorphism `invariantPushforwardPushforwardIsoOfComm` is natural in equivariant
morphisms `φ : F₁ ⟶ F₂`: it takes the pushforward along `i` of the morphism of invariant sections
of `p₁_* F₁` and `p₁_* F₂` that `φ` induces to the one of `p_* j_* F₁` and `p_* j_* F₂` that the
pushforward `j_* φ` induces. -/
@[reassoc]
theorem pushforward_map_invariantPushforwardMap_comp_invariantPushforwardPushforwardIsoOfComm_hom
    (hφ : IsHom e₁ e₂ φ) (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hp₁ : ∀ g y, p₁ (σ g y) = p₁ y)
    (hp : ∀ g y, p (ρ g y) = p y) (h : p₁ ≫ i = j ≫ p) :
    (Sheaf.pushforward _ i).map (invariantPushforwardMap p₁ hp₁ φ hφ) ≫
        (e₂.invariantPushforwardPushforwardIsoOfComm j p p₁ i hj hp₁ hp h).hom =
      (e₁.invariantPushforwardPushforwardIsoOfComm j p p₁ i hj hp₁ hp h).hom ≫
        invariantPushforwardMap p hp ((Sheaf.pushforward _ j).map φ) (hφ.pushforward j hj) := by
  rw [invariantPushforwardPushforwardIsoOfComm_def, invariantPushforwardPushforwardIsoOfComm_def,
    Iso.trans_hom, Iso.trans_hom,
    pushforward_map_invariantPushforwardMap_comp_invariantPushforwardPushforwardIso_hom_assoc,
    Category.assoc, invariantPushforwardMap_comp_invariantPushforwardCompIso_hom]

end Invariants

section BaseChange

variable {G : Type*} [Group G] {A : Type*} [Category.{u} A] {FA : A → A → Type*}
  {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [Limits.HasColimits A] [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

section Square

variable {X' X Y₁ Y : TopCat.{u}} {τ' : G →* (X' ≃ₜ X')} {τ : G →* (X ≃ₜ X)}
  {σ : G →* (Y₁ ≃ₜ Y₁)} {ρ : G →* (Y ≃ₜ Y)} {F : Y₁.Sheaf A} (e : EquivariantStructure σ F)
  {f' : X' ⟶ Y₁} {j : Y₁ ⟶ Y} {j' : X' ⟶ X} {f : X ⟶ Y}

/-- **Equivariance of the base change morphism of a pushforward.** For a commutative square
`f' ≫ j = j' ≫ f` of equivariant maps, the base change morphism `f^* j_* F ⟶ j'_* f'^* F` is
equivariant, from the pullback along `f` of the pushforward structure of `j_* F` to the
pushforward along `j'` of the pullback of `e` along `f'`. -/
theorem IsHom.pullbackPushforwardBaseChange_app (h : f' ≫ j = j' ≫ f)
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hf : ∀ g x, f (τ g x) = ρ g (f x))
    (hf' : ∀ g x, f' (τ' g x) = σ g (f' x)) (hj' : ∀ g x, j' (τ' g x) = τ g (j' x)) :
    IsHom ((e.pushforward j hj).pullback f hf) ((e.pullback f' hf').pushforward j' hj')
      ((Sheaf.pullbackPushforwardBaseChange A h).app F) := by
  -- checked on the images of sections of `j_* F` over `U` under the unit of `f^* ⊣ f_*`
  refine IsHom.of_pullbackPushforwardUnit_app _ _ _ fun g U ↦ ?_
  rw [pushforward_iso_inv_app, pushforward_iso_inv_app, pullback_iso_inv, NatTrans.comp_app,
    Sheaf.pushforwardObjIso_hom_app, ← cancel_mono (Sheaf.pushforwardObjObjIso j' _
      ((Opens.map (actionHom τ g)).obj ((Opens.map f).obj U))).hom]
  -- on both sides, the unit followed by the base change morphism is the unit of `f'^* ⊣ f'_*`
  -- over `j⁻¹ U` and a restriction
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
    Sheaf.pushforwardObjObjIso_hom_naturality,
    Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app_assoc]
  refine congrArg (_ ≫ ·) ?_
  -- the action of `g` on `f'^* F`, moved before the restriction, against the unit over `j⁻¹ U`
  rw [(e.pullbackAction f' hf' g).hom.naturality_assoc,
    Sheaf.pushforwardObjObjIso_hom_naturality_assoc]
  -- `naturality` names the open `f'⁻¹ (j⁻¹ U)` as `(Opens.map f').op.obj (op _)`
  dsimp only [Functor.op_obj]
  -- the unit of `f'^* ⊣ f'_*` commutes with the restriction of `F`
  rw [e.pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc,
    (Sheaf.pullbackPushforwardUnit f' F).naturality_assoc, Presheaf.pushforward_obj_map]
  simp only [← Functor.map_comp]
  -- both restrictions of `f'^* F` go between the same two opens
  exact congrArg (_ ≫ _ ≫ ((Sheaf.pullback A f').obj F).obj.map ·) (Subsingleton.elim _ _)

end Square

section SquareComap

variable {G' : Type*} [Group G'] {X' X Y₁ Y : TopCat.{u}} {τ' : G →* (X' ≃ₜ X')}
  {τ : G →* (X ≃ₜ X)} {σ : G' →* (Y₁ ≃ₜ Y₁)} {ρ : G' →* (Y ≃ₜ Y)} {F : Y₁.Sheaf A}
  (e : EquivariantStructure σ F) (π : G →* G') {f' : X' ⟶ Y₁} {j : Y₁ ⟶ Y} {j' : X' ⟶ X}
  {f : X ⟶ Y}

/-- **Equivariance of the base change morphism along a hom of groups.** Let `G'` act on `Y₁` and
`Y` through `σ` and `ρ`, and `G` on `X'` and `X` through `τ'` and `τ`, with a hom `π : G →* G'`.
For a commutative square `f' ≫ j = j' ≫ f` where `j` is `G'`-equivariant, `j'` is
`G`-equivariant and `f`, `f'` are equivariant along `π`, the base change morphism
`f^* j_* F ⟶ j'_* f'^* F` is equivariant, from the pullback along `f` of the restriction along
`π` of the pushforward structure of `j_* F` to the pushforward along `j'` of the pullback along
`f'` of the restriction of `e` along `π`. -/
theorem IsHom.comap_pullbackPushforwardBaseChange_app (h : f' ≫ j = j' ≫ f)
    (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hf : ∀ g x, f (τ g x) = (ρ.comp π) g (f x)) (hf' : ∀ g x, f' (τ' g x) = (σ.comp π) g (f' x))
    (hj' : ∀ g x, j' (τ' g x) = τ g (j' x)) :
    IsHom (((e.pushforward j hj).comap π).pullback f hf)
      (((e.comap π).pullback f' hf').pushforward j' hj')
      ((Sheaf.pullbackPushforwardBaseChange A h).app F) := by
  rw [comap_pushforward]
  exact IsHom.pullbackPushforwardBaseChange_app (e.comap π) h _ hf hf' hj'

end SquareComap

variable {Y₁ Y : TopCat.{u}} {σ : G →* (Y₁ ≃ₜ Y₁)} {ρ : G →* (Y ≃ₜ Y)} {F : Y₁.Sheaf A}
  (e : EquivariantStructure σ F) (j : Y₁ ⟶ Y)

/-- Let `Z` be a subset of `Y` that each `ρ g` maps into itself. The base change morphism
`i^* j_* F ⟶ (j_Z)_* i₁^* F` of the square of the inclusions `i : Z → Y` and `i₁ : j ⁻¹' Z → Y₁`
with `j` and its restriction `j_Z : j ⁻¹' Z → Z` is equivariant, from the restriction to `Z` of
the pushforward structure of `j_* F` to the pushforward along `j_Z` of the restriction of `e` to
`j ⁻¹' Z`. It is the case of that square of `IsHom.pullbackPushforwardBaseChange_app`. -/
theorem IsHom.restrict_pushforward_pullbackPushforwardBaseChange_app
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    IsHom ((e.pushforward j hj).restrict Z hZ)
      ((e.restrict (j ⁻¹' Z) fun g ↦ Function.Semiconj.mapsTo_preimage (hj g) (hZ g)).pushforward
        (ofHom (j.hom.restrictPreimage Z))
        (restrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj Z hZ))
      ((Sheaf.pullbackPushforwardBaseChange A
        (ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z))).app F) := by
  rw [restrict_def, restrict_def]
  exact IsHom.pullbackPushforwardBaseChange_app e _ _ _ _ _

/-- Let `W` be an open of `Y` that each `ρ g` maps into itself. The base change morphism
`i^* j_* F ⟶ (j_W)_* i₁^* F` of the square
`TopologicalSpace.Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp j W`, of the inclusions
`i = W.ofHomVal` and `i₁` of the open `j⁻¹ W` with `j` and its restriction
`j_W = W.ofHomRestrictPreimage j`, is equivariant, from the restriction to `W` of the pushforward
structure of `j_* F` to the pushforward along `j_W` of the restriction of `e` to `j⁻¹ W`. It is
`IsHom.restrict_pushforward_pullbackPushforwardBaseChange_app` with `restrictOpen` in place of
`restrict`. -/
theorem IsHom.restrictOpen_pushforward_pullbackPushforwardBaseChange_app
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (W : Opens Y) (hW : ∀ g, Set.MapsTo (ρ g) W W) :
    IsHom ((e.pushforward j hj).restrictOpen W hW)
      ((e.restrictOpen ((Opens.map j).obj W) fun g ↦
          Function.Semiconj.mapsTo_preimage (hj g) (hW g)).pushforward
        (W.ofHomRestrictPreimage j)
        (Opens.ofHomRestrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj W hW))
      ((Sheaf.pullbackPushforwardBaseChange A
        (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp j W)).app F) := by
  have h := IsHom.pullbackPushforwardBaseChange_app e
    (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp j W) hj
    (Opens.ofHomVal_restrictAction ρ W hW)
    (Opens.ofHomVal_restrictAction σ ((Opens.map j).obj W) fun g ↦
      Function.Semiconj.mapsTo_preimage (hj g) (hW g))
    (Opens.ofHomRestrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj W hW)
  rw [← restrictOpen_def] at h
  exact (restrictOpen_def e ((Opens.map j).obj W) _) ▸ h

end BaseChange

end EquivariantStructure

end SymplecticGeometry

end
