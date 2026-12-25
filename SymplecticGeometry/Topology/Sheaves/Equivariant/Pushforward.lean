/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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

## Main declarations

* `SymplecticGeometry.EquivariantStructure.pushforward`: the equivariant structure of `j_* F`,
  with its isomorphisms on sections (`EquivariantStructure.pushforward_iso_hom_app` and
  `EquivariantStructure.pushforward_iso_inv_app`).
* `SymplecticGeometry.EquivariantStructure.pushforwardAction_pushforward`: for a `G`-invariant map
  `p : Y ⟶ X`, the action of `g` on `p_* j_* F` for this structure is that of `g` on
  `(j ≫ p)_* F` for `e`.
* `SymplecticGeometry.EquivariantStructure.IsHom.pushforward`: the pushforward along `j` of an
  equivariant morphism is equivariant.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardCompIso`: for a `G`-invariant map
  `p : Y ⟶ X`, the invariant sections of `(j ≫ p)_* F` for `e` are those of `p_* j_* F` for the
  pushforward structure.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPushforwardIsoOfComm`: for
  `G`-invariant maps `p₁ : Y₁ ⟶ X₁` and `p : Y ⟶ X` and a map `i : X₁ ⟶ X` with
  `p₁ ≫ i = j ≫ p`, the isomorphism `i_* (p₁_* F)^G ≅ (p_* j_* F)^G`, with its value on sections
  and its naturality in equivariant morphisms.

## Implementation notes

The isomorphism of `g` is a composite of Mathlib's comparisons `TopCat.Presheaf.Pushforward.comp`
and `TopCat.Presheaf.pushforwardEq`, so that it is natural without a proof; its components are
then stated through `TopCat.Sheaf.pushforwardObjObjIso`, as in
`SymplecticGeometry/Topology/Sheaves/Equivariant/Pullback.lean`.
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
        e.pushforwardAction (j ≫ p) (fun g y ↦ by simp [hj, hp]) g ≫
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

/-- For a `G`-invariant map `p : Y ⟶ X`, the sheaf of invariant sections of `(j ≫ p)_* F` for `e`
is that of `p_* j_* F` for the pushforward structure, through the identification
`TopCat.Sheaf.pushforwardComp` of `(j ≫ p)_* F` with `p_* j_* F`, which intertwines the two
actions (`pushforwardAction_pushforward`). -/
noncomputable def invariantPushforwardCompIso (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hp : ∀ g y, p (ρ g y) = p y) :
    e.invariantPushforward (j ≫ p) (fun g y ↦ by simp [hj, hp]) ≅
      (e.pushforward j hj).invariantPushforward p hp :=
  Limits.IsLimit.conePointsIsoOfNatIso
    (e.isLimitInvariantPushforwardCone (j ≫ p) (fun g y ↦ by simp [hj, hp]))
    ((e.pushforward j hj).isLimitInvariantPushforwardCone p hp)
    (NatIso.ofComponents (fun _ ↦ (Sheaf.pushforwardComp _ j p).app F) fun g ↦ by
      simp only [SingleObj.functor_map, pushforwardActionHom_apply_asHom, Iso.app_hom]
      ext1
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.homMk_hom, ObjectProperty.homMk_hom, pushforwardAction_pushforward,
        ← ObjectProperty.FullSubcategory.comp_hom_assoc, Iso.hom_inv_id_app,
        ObjectProperty.FullSubcategory.id_hom]
      exact (Category.id_comp _).symm)

/-- The isomorphism `invariantPushforwardCompIso`, followed by the inclusion of the invariant
sections into `p_* j_* F`, is the inclusion into `(j ≫ p)_* F` followed by the identification
`TopCat.Sheaf.pushforwardComp`. -/
theorem invariantPushforwardCompIso_hom_comp_invariantPushforwardι
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hp : ∀ g y, p (ρ g y) = p y) :
    (e.invariantPushforwardCompIso j p hj hp).hom ≫
        (e.pushforward j hj).invariantPushforwardι p hp =
      e.invariantPushforwardι (j ≫ p) (fun g y ↦ by simp [hj, hp]) ≫
        (Sheaf.pushforwardComp _ j p).hom.app F :=
  Limits.IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ (SingleObj.star G)

/-- On sections over `U`, read through `invariantPushforwardObjEquiv` on both sides and as
sections of `F` through `TopCat.Sheaf.pushforwardObjObjIso`, `invariantPushforwardCompIso` takes
an invariant section of `F` over `(j ≫ p)⁻¹ U` to its restriction along the equality of that open
with `j⁻¹ (p⁻¹ U)`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardCompIso_hom_app_apply
    (hj : ∀ g y, j (σ g y) = ρ g (j y)) (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X)
    (s : (e.invariantPushforward (j ≫ p) (fun g y ↦ by simp [hj, hp])).obj.obj (op U)) :
    (Sheaf.pushforwardObjObjIso j F ((Opens.map p).obj U)).hom
        ((e.pushforward j hj).invariantPushforwardObjEquiv p hp U
          ((e.invariantPushforwardCompIso j p hj hp).hom.hom.app (op U) s)) =
      F.obj.map (eqToHom (congrArg op (Opens.map_comp_obj j p U)))
        (e.invariantPushforwardObjEquiv (j ≫ p) (fun g y ↦ by simp [hj, hp]) U s :
          F.obj.obj (op ((Opens.map (j ≫ p)).obj U))) := by
  have key := congrArg (fun φ ↦ φ.hom.app (op U) ≫ (Sheaf.pushforwardObjObjIso p _ U).hom ≫
      (Sheaf.pushforwardObjObjIso j F ((Opens.map p).obj U)).hom)
    (e.invariantPushforwardCompIso_hom_comp_invariantPushforwardι j p hj hp)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    Sheaf.pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom] at key
  rw [coe_invariantPushforwardObjEquiv_apply, coe_invariantPushforwardObjEquiv_apply]
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom key s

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
  e.invariantPushforwardPushforwardIso p₁ hp₁ (fun g y ↦ by simp [hj, hp]) h ≪≫
    e.invariantPushforwardCompIso j p hj hp

theorem invariantPushforwardPushforwardIsoOfComm_def (hj : ∀ g y, j (σ g y) = ρ g (j y))
    (hp₁ : ∀ g y, p₁ (σ g y) = p₁ y) (hp : ∀ g y, p (ρ g y) = p y) (h : p₁ ≫ i = j ≫ p) :
    e.invariantPushforwardPushforwardIsoOfComm j p p₁ i hj hp₁ hp h =
      e.invariantPushforwardPushforwardIso p₁ hp₁ (fun g y ↦ by simp [hj, hp]) h ≪≫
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
  ext ⟨U⟩ : 3
  ext s
  obtain ⟨t, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso
      (Sheaf.pushforwardObjObjIso i (e₁.invariantPushforward p₁ hp₁) U).inv).2 s
  have hL : ((Sheaf.pushforward _ i).map (invariantPushforwardMap p₁ hp₁ φ hφ)).hom.app (op U)
      ((Sheaf.pushforwardObjObjIso i (e₁.invariantPushforward p₁ hp₁) U).inv t) =
      (Sheaf.pushforwardObjObjIso i (e₂.invariantPushforward p₁ hp₁) U).inv
        ((invariantPushforwardMap p₁ hp₁ φ hφ).hom.app _ t) := by
    apply (ConcreteCategory.bijective_of_isIso
      (Sheaf.pushforwardObjObjIso i (e₂.invariantPushforward p₁ hp₁) U).hom).1
    rw [Iso.inv_hom_id_apply, ← ConcreteCategory.comp_apply,
      Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom, ConcreteCategory.comp_apply,
      Iso.inv_hom_id_apply]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  rw [hL]
  refine ((e₂.pushforward j hj).invariantPushforwardObjEquiv p hp U).injective
    (Subtype.val_injective ((ConcreteCategory.bijective_of_isIso
      (Sheaf.pushforwardObjObjIso j F₂ ((Opens.map p).obj U)).hom).1 ?_))
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIsoOfComm_hom_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    ← ConcreteCategory.comp_apply (((Sheaf.pushforward _ j).map φ).hom.app _),
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom, ConcreteCategory.comp_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIsoOfComm_hom_app_apply,
    NatTrans.naturality_apply]

end Invariants

end EquivariantStructure

end SymplecticGeometry

end
