/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant

/-!
# Morphisms of equivariant sheaves and the maps they induce on invariant sections

Let a monoid `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, and let `F₁`, `F₂` be sheaves on
`Y` with `G`-equivariant structures `e₁`, `e₂`. A morphism `φ : F₁ ⟶ F₂` is equivariant when it
commutes with the isomorphisms `ρ(g)_* Fᵢ ≅ Fᵢ` of the two structures, for every `g`. Equivariant
morphisms contain the identities and are closed under composition and inverses, and they stay
equivariant when the structures are restricted along a monoid hom (`EquivariantStructure.comap`)
or pulled back along an equivariant map (`EquivariantStructure.pullback`).

For a map `p : Y → X` with `p ∘ ρ g = p`, the pushforward `p_* φ` intertwines the actions of `G`
on `p_* F₁` and `p_* F₂`, so it maps invariant sections to invariant sections. This is the
general fact `TopCat.Sheaf.fixedPointsMap` about subsheaves of fixed sections, applied to the
sheaves of invariant sections `EquivariantStructure.invariantPushforward`; the construction is
functorial in `φ`.

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.IsHom`: a morphism of sheaves is equivariant for two
  equivariant structures, with `IsHom.id`, `IsHom.comp`, `IsHom.inv`, `IsHom.comap` and
  `IsHom.pullback`.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardMap`: the morphism of sheaves of
  invariant sections that an equivariant morphism induces, characterized by its composite with
  the inclusions into the pushforwards
  (`EquivariantStructure.invariantPushforwardMap_comp_invariantPushforwardι`) and on sections
  (`EquivariantStructure.invariantPushforwardMap_hom_app_invariantPushforwardObjEquiv_symm_apply`),
  with the identity and composition laws, and the isomorphism
  `EquivariantStructure.invariantPushforwardMapIso` that an equivariant isomorphism induces.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u v

namespace SymplecticGeometry

namespace EquivariantStructure

section General

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {C : Type*} [Category* C]
  {F₁ F₂ F₃ : Y.Sheaf C}

/-- A morphism `φ : F₁ ⟶ F₂` of sheaves with `G`-equivariant structures `e₁` and `e₂` is
equivariant if, for every `g`, the pushforward of `φ` along `ρ g` followed by the isomorphism of
`g` of `e₂` is the isomorphism of `g` of `e₁` followed by `φ`. -/
structure IsHom (e₁ : EquivariantStructure ρ F₁) (e₂ : EquivariantStructure ρ F₂)
    (φ : F₁ ⟶ F₂) : Prop where
  /-- The square of `φ` with the isomorphisms of `g` commutes. -/
  comm (g : G) :
    (Presheaf.pushforward C (actionHom ρ g)).map φ.hom ≫ (e₂.iso g).hom = (e₁.iso g).hom ≫ φ.hom

variable {e₁ : EquivariantStructure ρ F₁} {e₂ : EquivariantStructure ρ F₂}
  {e₃ : EquivariantStructure ρ F₃} {φ : F₁ ⟶ F₂}

/-- On sections over `V`, an equivariant morphism commutes with the isomorphisms of `g`, which
map sections over `ρ(g)⁻¹ V` to sections over `V`. -/
@[reassoc]
theorem IsHom.comm_app (hφ : IsHom e₁ e₂ φ) (g : G) (V : Opens Y) :
    φ.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫ (e₂.iso g).hom.app (op V) =
      (e₁.iso g).hom.app (op V) ≫ φ.hom.app (op V) := by
  have := NatTrans.congr_app (hφ.comm g) (op V)
  rwa [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app] at this

/-- An equivariant morphism commutes with the inverses of the isomorphisms of `g`. -/
@[reassoc]
theorem IsHom.comm_inv (hφ : IsHom e₁ e₂ φ) (g : G) :
    φ.hom ≫ (e₂.iso g).inv = (e₁.iso g).inv ≫ (Presheaf.pushforward C (actionHom ρ g)).map φ.hom :=
  by rw [Iso.eq_inv_comp, ← Category.assoc, ← hφ.comm g, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- On sections over `V`, an equivariant morphism commutes with the inverses of the isomorphisms
of `g`. -/
@[reassoc]
theorem IsHom.comm_inv_app (hφ : IsHom e₁ e₂ φ) (g : G) (V : Opens Y) :
    φ.hom.app (op V) ≫ (e₂.iso g).inv.app (op V) =
      (e₁.iso g).inv.app (op V) ≫ φ.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) := by
  have := NatTrans.congr_app (hφ.comm_inv g) (op V)
  rwa [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app] at this

/-- A morphism that commutes with the inverses of the isomorphisms of every `g` is
equivariant. -/
theorem IsHom.of_comm_inv
    (h : ∀ g, φ.hom ≫ (e₂.iso g).inv =
      (e₁.iso g).inv ≫ (Presheaf.pushforward C (actionHom ρ g)).map φ.hom) :
    IsHom e₁ e₂ φ where
  comm g := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← h g, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

variable (e₁) in
/-- The identity is equivariant. -/
theorem IsHom.id : IsHom e₁ e₁ (𝟙 F₁) where
  comm g := by
    rw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]

/-- A composite of equivariant morphisms is equivariant. -/
theorem IsHom.comp {ψ : F₂ ⟶ F₃} (hφ : IsHom e₁ e₂ φ) (hψ : IsHom e₂ e₃ ψ) :
    IsHom e₁ e₃ (φ ≫ ψ) where
  comm g := by
    rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc, hψ.comm g,
      ← Category.assoc, hφ.comm g, Category.assoc]

/-- The inverse of an equivariant isomorphism is equivariant. -/
theorem IsHom.inv {φ : F₁ ≅ F₂} (hφ : IsHom e₁ e₂ φ.hom) : IsHom e₂ e₁ φ.inv := .of_comm_inv
  fun g ↦ by
    have h₁ : φ.inv.hom ≫ φ.hom.hom = 𝟙 _ := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, φ.inv_hom_id,
        ObjectProperty.FullSubcategory.id_hom]
    have h₂ : (Presheaf.pushforward C (actionHom ρ g)).map φ.hom.hom ≫
        (Presheaf.pushforward C (actionHom ρ g)).map φ.inv.hom = 𝟙 _ := by
      rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, φ.hom_inv_id,
        ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id]
    conv_lhs => rw [← Category.comp_id (φ.inv.hom ≫ _), ← h₂]
    rw [Category.assoc, ← Category.assoc (e₁.iso g).inv, ← hφ.comm_inv g, ← Category.assoc,
      ← Category.assoc, h₁, Category.id_comp]

variable {H : Type*} [Monoid H]

/-- An equivariant morphism stays equivariant for the structures restricted along a monoid hom
`π : H →* G`. -/
theorem IsHom.comap (hφ : IsHom e₁ e₂ φ) (π : H →* G) : IsHom (e₁.comap π) (e₂.comap π) φ where
  comm h := by
    rw [comap_iso, comap_iso]
    exact hφ.comm (π h)

end General

section Pullback

variable {G : Type*} [Group G] {X Y : TopCat.{u}} {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F₁ F₂ : Y.Sheaf A} {e₁ : EquivariantStructure ρ F₁} {e₂ : EquivariantStructure ρ F₂}
  {φ : F₁ ⟶ F₂} (f : X ⟶ Y)

/-- The pullback of an equivariant morphism commutes with the actions `pullbackAction` of `g` on
the two pullbacks. -/
theorem IsHom.pullback_map_comp_pullbackAction (hφ : IsHom e₁ e₂ φ)
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (Sheaf.pullback A f).map φ ≫ e₂.pullbackAction f hf g =
      e₁.pullbackAction f hf g ≫
        (Sheaf.pushforward A (actionHom σ g)).map ((Sheaf.pullback A f).map φ) := by
  refine Sheaf.pullback_hom_ext f (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
    Presheaf.pushforward_map_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    ← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom σ g) _ ((Opens.map f).obj U)).hom]
  simp only [Category.assoc]
  have hunit (W : Opens Y) : φ.hom.app (op W) ≫ (Sheaf.pullbackPushforwardUnit f F₂).app (op W) =
      (Sheaf.pullbackPushforwardUnit f F₁).app (op W) ≫
        ((Sheaf.pullback A f).map φ).hom.app (op ((Opens.map f).obj W)) := by
    have := NatTrans.congr_app (Sheaf.pullbackPushforwardUnit_naturality f φ) (op W)
    rwa [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app] at this
  rw [Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc, ← reassoc_of% (hunit U),
    pullbackPushforwardUnit_app_comp_pullbackAction_app, NatTrans.naturality]
  -- the naturality square names the open `f⁻¹ (ρ(g)⁻¹ U)` as `(Opens.map f).op.obj _`
  simp only [Functor.op_obj, Opposite.unop_op]
  rw [← reassoc_of% (hunit ((Opens.map (actionHom ρ g)).obj U)), hφ.comm_inv_app_assoc]

/-- The pullback of an equivariant morphism along an equivariant map is equivariant for the
pulled-back structures. -/
theorem IsHom.pullback (hφ : IsHom e₁ e₂ φ) (hf : ∀ g x, f (σ g x) = ρ g (f x)) :
    IsHom (e₁.pullback f hf) (e₂.pullback f hf) ((Sheaf.pullback A f).map φ) :=
  .of_comm_inv fun g ↦ NatTrans.ext (funext fun ⟨V⟩ ↦ by
    have := NatTrans.congr_app
      (congrArg (fun α ↦ α.hom) (hφ.pullback_map_comp_pullbackAction f hf g)) (op V)
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app, NatTrans.comp_app] at this
    rw [pullback_iso_inv, pullback_iso_inv, NatTrans.comp_app, NatTrans.comp_app,
      NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
      Sheaf.pushforwardObjIso_hom_app, Sheaf.pushforwardObjIso_hom_app, ← Category.assoc,
      this, Category.assoc, Category.assoc,
      Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom])

end Pullback

section Invariants

variable {G : Type*} [Monoid G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type v} [Ring k]
  {F₁ F₂ F₃ : Y.Sheaf (ModuleCat.{u} k)} {e₁ : EquivariantStructure ρ F₁}
  {e₂ : EquivariantStructure ρ F₂} {e₃ : EquivariantStructure ρ F₃}
  (p : Y ⟶ X) (hp : ∀ g y, p (ρ g y) = p y) {φ : F₁ ⟶ F₂}

/-- The pushforward of an equivariant morphism intertwines the actions of `g` on the two
pushforwards. -/
theorem IsHom.pushforwardAction_comp (hφ : IsHom e₁ e₂ φ) (g : G) :
    e₁.pushforwardAction p hp g ≫ ((Sheaf.pushforward _ p).map φ).hom =
      ((Sheaf.pushforward _ p).map φ).hom ≫ e₂.pushforwardAction p hp g := by
  refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
  rw [← cancel_mono (Sheaf.pushforwardObjObjIso p F₂ U).hom, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, Category.assoc, Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    pushforwardAction_app, pushforwardAction_app]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc, ← hφ.comm_app,
    NatTrans.naturality_assoc]

variable (φ) in
/-- The morphism of sheaves of invariant sections that an equivariant morphism `φ : F₁ ⟶ F₂`
induces: the pushforward `p_* φ`, which maps invariant sections to invariant sections. -/
def invariantPushforwardMap (hφ : IsHom e₁ e₂ φ) :
    e₁.invariantPushforward p hp ⟶ e₂.invariantPushforward p hp :=
  Sheaf.fixedPointsMap ((Sheaf.pushforward _ p).map φ) (hφ.pushforwardAction_comp p hp)

theorem invariantPushforwardMap_def (hφ : IsHom e₁ e₂ φ) :
    invariantPushforwardMap p hp φ hφ =
      Sheaf.fixedPointsMap ((Sheaf.pushforward _ p).map φ) (hφ.pushforwardAction_comp p hp) :=
  (rfl)

/-- Followed by the inclusion of the invariant sections, the induced morphism is the inclusion
followed by the pushforward of `φ`. -/
@[reassoc (attr := simp)]
theorem invariantPushforwardMap_comp_invariantPushforwardι (hφ : IsHom e₁ e₂ φ) :
    invariantPushforwardMap p hp φ hφ ≫ e₂.invariantPushforwardι p hp =
      e₁.invariantPushforwardι p hp ≫ (Sheaf.pushforward _ p).map φ := by
  simp only [invariantPushforwardMap_def, invariantPushforwardι_def]
  exact Sheaf.fixedPointsMap_comp_fixedPointsι _ _

/-- The induced morphism is the only morphism of sheaves of invariant sections that, followed by
the inclusion, is the inclusion followed by the pushforward of `φ`. -/
theorem invariantPushforwardMap_unique (hφ : IsHom e₁ e₂ φ)
    (ψ : e₁.invariantPushforward p hp ⟶ e₂.invariantPushforward p hp)
    (hψ : ψ ≫ e₂.invariantPushforwardι p hp =
      e₁.invariantPushforwardι p hp ≫ (Sheaf.pushforward _ p).map φ) :
    ψ = invariantPushforwardMap p hp φ hφ := by
  rw [← cancel_mono (e₂.invariantPushforwardι p hp), hψ,
    invariantPushforwardMap_comp_invariantPushforwardι]

/-- An equivariant morphism maps invariant sections of `F₁` over `p⁻¹ U` to invariant sections of
`F₂`. -/
theorem IsHom.apply_mem_invariantSubmodule (hφ : IsHom e₁ e₂ φ) {U : Opens X}
    {s : F₁.obj.obj (op ((Opens.map p).obj U))} (hs : s ∈ e₁.invariantSubmodule p hp U) :
    φ.hom.app (op ((Opens.map p).obj U)) s ∈ e₂.invariantSubmodule p hp U := by
  have := (e₂.invariantPushforwardObjEquiv p hp U
    ((invariantPushforwardMap p hp φ hφ).hom.app (op U)
      ((e₁.invariantPushforwardObjEquiv p hp U).symm ⟨s, hs⟩))).property
  rwa [coe_invariantPushforwardObjEquiv_apply, ← NatTrans.comp_app_apply,
    ← ObjectProperty.FullSubcategory.comp_hom, invariantPushforwardMap_comp_invariantPushforwardι,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app_apply,
    ← ConcreteCategory.comp_apply, Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    ConcreteCategory.comp_apply,
    pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_invariantPushforwardObjEquiv_symm_apply]
    at this

/-- On sections, read in `invariantSubmodule`, the induced morphism maps an invariant section `s`
of `F₁` over `p⁻¹ U` to its image under `φ`. -/
@[simp]
theorem invariantPushforwardMap_hom_app_invariantPushforwardObjEquiv_symm_apply
    (hφ : IsHom e₁ e₂ φ) (U : Opens X) (s : e₁.invariantSubmodule p hp U) :
    (invariantPushforwardMap p hp φ hφ).hom.app (op U)
        ((e₁.invariantPushforwardObjEquiv p hp U).symm s) =
      (e₂.invariantPushforwardObjEquiv p hp U).symm
        ⟨φ.hom.app (op ((Opens.map p).obj U)) s, hφ.apply_mem_invariantSubmodule p hp s.property⟩ :=
  by
  apply (e₂.invariantPushforwardObjEquiv p hp U).injective
  ext1
  rw [LinearEquiv.apply_symm_apply, coe_invariantPushforwardObjEquiv_apply,
    ← NatTrans.comp_app_apply, ← ObjectProperty.FullSubcategory.comp_hom,
    invariantPushforwardMap_comp_invariantPushforwardι, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app_apply, ← ConcreteCategory.comp_apply,
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom, ConcreteCategory.comp_apply,
    pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_invariantPushforwardObjEquiv_symm_apply]

/-- Read in `invariantSubmodule`, the image of an invariant section under the induced morphism
is the image under `φ` of the section of `F₁` over `p⁻¹ U`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply
    (hφ : IsHom e₁ e₂ φ) (U : Opens X) (s : (e₁.invariantPushforward p hp).obj.obj (op U)) :
    (e₂.invariantPushforwardObjEquiv p hp U ((invariantPushforwardMap p hp φ hφ).hom.app (op U) s) :
        F₂.obj.obj (op ((Opens.map p).obj U))) =
      φ.hom.app (op ((Opens.map p).obj U)) (e₁.invariantPushforwardObjEquiv p hp U s) := by
  conv_lhs => rw [← (e₁.invariantPushforwardObjEquiv p hp U).symm_apply_apply s]
  rw [invariantPushforwardMap_hom_app_invariantPushforwardObjEquiv_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The identity induces the identity of the sheaf of invariant sections. -/
@[simp]
theorem invariantPushforwardMap_id :
    invariantPushforwardMap p hp (𝟙 F₁) (IsHom.id e₁) = 𝟙 (e₁.invariantPushforward p hp) := by
  rw [← cancel_mono (e₁.invariantPushforwardι p hp),
    invariantPushforwardMap_comp_invariantPushforwardι, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp]

/-- A composite of equivariant morphisms induces the composite of the induced morphisms. -/
theorem invariantPushforwardMap_comp {ψ : F₂ ⟶ F₃} (hφ : IsHom e₁ e₂ φ) (hψ : IsHom e₂ e₃ ψ) :
    invariantPushforwardMap p hp (φ ≫ ψ) (hφ.comp hψ) =
      invariantPushforwardMap p hp φ hφ ≫ invariantPushforwardMap p hp ψ hψ := by
  rw [← cancel_mono (e₃.invariantPushforwardι p hp),
    invariantPushforwardMap_comp_invariantPushforwardι, Category.assoc,
    invariantPushforwardMap_comp_invariantPushforwardι,
    invariantPushforwardMap_comp_invariantPushforwardι_assoc, Functor.map_comp]

/-- An equivariant isomorphism `φ : F₁ ≅ F₂` induces an isomorphism of the sheaves of invariant
sections, whose forward map is `invariantPushforwardMap` of `φ.hom` and whose inverse is that of
`φ.inv`. -/
def invariantPushforwardMapIso (φ : F₁ ≅ F₂) (hφ : IsHom e₁ e₂ φ.hom) :
    e₁.invariantPushforward p hp ≅ e₂.invariantPushforward p hp where
  hom := invariantPushforwardMap p hp φ.hom hφ
  inv := invariantPushforwardMap p hp φ.inv hφ.inv
  hom_inv_id := by
    rw [← invariantPushforwardMap_comp, ← invariantPushforwardMap_id]
    congr 1
    exact φ.hom_inv_id
  inv_hom_id := by
    rw [← invariantPushforwardMap_comp, ← invariantPushforwardMap_id]
    congr 1
    exact φ.inv_hom_id

@[simp]
theorem invariantPushforwardMapIso_hom (φ : F₁ ≅ F₂) (hφ : IsHom e₁ e₂ φ.hom) :
    (invariantPushforwardMapIso p hp φ hφ).hom = invariantPushforwardMap p hp φ.hom hφ := (rfl)

@[simp]
theorem invariantPushforwardMapIso_inv (φ : F₁ ≅ F₂) (hφ : IsHom e₁ e₂ φ.hom) :
    (invariantPushforwardMapIso p hp φ hφ).inv = invariantPushforwardMap p hp φ.inv hφ.inv :=
  (rfl)

end Invariants

end EquivariantStructure

end SymplecticGeometry

end
