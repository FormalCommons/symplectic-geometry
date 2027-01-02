/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pullback
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
public import TauCeti.Topology.Category.TopCat.Subspace
public import Mathlib.RepresentationTheory.Intertwining
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.InternalCurrying
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.ModuleCat

/-!
# Morphisms of equivariant sheaves and the maps they induce on invariant sections

Let a monoid `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, and let `F₁`, `F₂` be sheaves on
`Y` with `G`-equivariant structures `e₁`, `e₂`. A morphism `φ : F₁ ⟶ F₂` is equivariant when it
commutes with the isomorphisms `ρ(g)_* Fᵢ ≅ Fᵢ` of the two structures, for every `g`. Equivariant
morphisms contain the identities and are closed under composition and inverses, and they stay
equivariant when the structures are restricted along a monoid hom (`EquivariantStructure.comap`)
or pulled back along an equivariant map (`EquivariantStructure.pullback`). For groups, and maps
`p : Y ⟶ Y'` and `p' : Y' ⟶ Y''` equivariant along `π : G →* G'` and `π' : G' →* G''`, the
identification `(p ≫ p')^* F'' ≅ p^* p'^* F''` of the two pullbacks of a `G''`-equivariant sheaf,
given by `TopCat.Sheaf.pullbackCompIsoOfEq`, is equivariant; the proof checks
this on the images of sections under the units of the pullback adjunctions, through
`TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app`. So is the
identification `f^* g^* F'' ≅ f'^* g'^* F''` of `TopCat.Sheaf.pullbackCompIsoOfComm` for a
commutative square `f ≫ g = f' ≫ g'` of equivariant maps, when the two composites of the homs
of groups agree, since it is built from two such identifications. In particular, for an
equivariant `p : Y ⟶ Y'`, invariant subsets `Z ⊆ Y` and `Z' ⊆ Y'`, and an equivariant
`q : Z ⟶ Z'` that commutes with `p` and the inclusions, the restriction to `Z` of `p^* F'` is
identified equivariantly with the pullback along `q` of the restriction of `F'` to `Z'`; for
instance, with `Z = p ⁻¹' Z'` and `q` the restriction `p ⁻¹' Z' → Z'` of `p`.

For a group `G`, a commutative ring `k` and sheaves of `k`-modules, the twists
`EquivariantStructure.twist` by modules with linear actions of `G` are functorial: in the sheaf,
along an equivariant morphism; in the module, along an intertwining map of representations,
which acts on `Hom(L, F)` by precomposition; and they are compatible with currying
`Hom(L₁ ⊗ L₂, F) ≅ Hom(L₂, Hom(L₁, F))` (`CategoryTheory.Sheaf.sheafComposeIhomTensorIso`). Each
of these maps is equivariant; on sections, the last is the naturality of internal currying along
`σ₁(g⁻¹) ⊗ σ₂(g⁻¹)`, `CategoryTheory.MonoidalClosed.pre_tensorHom_app_comp_ihomCurry`. Twisting
by a module with the trivial action and an isomorphism to `k` changes nothing: the evaluation at
the preimage of `1` is equivariant.

For a map `p : Y → X` with `p ∘ ρ g = p`, the pushforward `p_* φ` intertwines the actions of `G`
on `p_* F₁` and `p_* F₂`, so it maps invariant sections to invariant sections. This is the
general fact `TopCat.Sheaf.fixedPointsMap` about subsheaves of fixed sections, applied to the
sheaves of invariant sections `EquivariantStructure.invariantPushforward`; the construction is
functorial in `φ`.

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.IsHom`: a morphism of sheaves is equivariant for two
  equivariant structures, with `IsHom.id`, `IsHom.zero`, `IsHom.comp`, `IsHom.inv`,
  `IsHom.comap`, `IsHom.pullback`, its cases `IsHom.restrict` for the restriction to an
  invariant subset and `IsHom.restrictOpen` for the restriction to an invariant open, the
  criterion `IsHom.of_pullbackAction_comp` for a morphism out of a pullback, and its case
  `IsHom.of_comp_pullbackAction` for a morphism between two pullbacks; the criterion
  `IsHom.of_pullbackPushforwardUnit_app` for a morphism from a pullback, checked on the
  images of sections under the unit of the pullback adjunction;
  `EquivariantStructure.isHom_eqToHom_pullback_of_eq` for the transport between the pullbacks
  along two equal maps; and `IsHom.pullbackCompIsoOfEq_inv_app_of_eq` and
  `IsHom.pullbackCompIsoOfEq_hom_app_of_eq` for the identification of the pullbacks along two
  composable equivariant maps `p`, `p'` and an equivariant map `q` equal to `p ≫ p'` (for
  `q = p ≫ p'` itself,
  `TopCat.comp_apply_eq_of_semiconj_of_semiconj` gives the equivariance of `q`), with their case
  `IsHom.pullbackCompIsoOfEq_inv_app_of_eq'` and `IsHom.pullbackCompIsoOfEq_hom_app_of_eq'` for
  actions of a single group, with no `comap`;
  `IsHom.pullbackCompIsoOfComm_hom_app` and `IsHom.pullbackCompIsoOfComm_inv_app` for the
  identification of the two iterated pullbacks around a commutative square, with their case
  `IsHom.pullbackCompIsoOfComm_hom_app'` and `IsHom.pullbackCompIsoOfComm_inv_app'` for actions
  of a single group, and their cases `IsHom.pullbackCompIsoOfComm_hom_app_comap_pullback`,
  `IsHom.pullbackCompIsoOfComm_inv_app_comap_pullback`,
  `IsHom.pullbackCompIsoOfComm_hom_app_pullback_comap` and
  `IsHom.pullbackCompIsoOfComm_inv_app_pullback_comap` for squares with two sides equivariant
  for one group and the other two along a hom `π`, with `comap π` only where it is needed;
  `IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm` and
  `IsHom.restrict_pullbackCompIsoOfComm_inv_app_of_comm` for a commutative square of `p`, the
  inclusions of invariant subsets `Z` and `Z'`, and a map `q : Z ⟶ Z'`; and their case
  `IsHom.restrict_pullbackCompIsoOfComm_hom_app` and `IsHom.restrict_pullbackCompIsoOfComm_inv_app`
  for the square that identifies the restriction to `p ⁻¹' Z` of a pullback along `p` with the
  pullback of the restriction to `Z`. Their open-set forms, for the restrictions
  `EquivariantStructure.restrictOpen` to opens `V` and `V'` and the restriction
  `V.ofHomRestrictPreimage p` of `p` to the preimage of `V`, are
  `IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app_of_comm`,
  `IsHom.restrictOpen_pullbackCompIsoOfComm_inv_app_of_comm`,
  `IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app` and
  `IsHom.restrictOpen_pullbackCompIsoOfComm_inv_app`.
* `SymplecticGeometry.EquivariantStructure.isHom_id_iff`: the identity is equivariant from one
  structure to another exactly when they are equal.
* `SymplecticGeometry.EquivariantStructure.isHom_of_subsingleton`: for a subsingleton monoid,
  every morphism is equivariant for any two structures.
* For trivial actions: `SymplecticGeometry.EquivariantStructure.isHom_trivial`, every morphism is
  equivariant for the trivial structures; `EquivariantStructure.pullback_trivial`, the
  structure pulled back from a trivial one is trivial; and
  `EquivariantStructure.isHom_pullbackCompIsoOfEq_inv_app_pullback_trivial`, for a map `p`
  constant on the orbits, any map `r` and a map `q` equal to `p ≫ r`, the identification
  `q^* F'' ≅ p^* r^* F''` is equivariant for the structures pulled back from the trivial ones,
  and so is its inverse
  (`EquivariantStructure.isHom_pullbackCompIsoOfEq_hom_app_pullback_trivial`).
* `SymplecticGeometry.EquivariantStructure.IsHom.twist`,
  `SymplecticGeometry.EquivariantStructure.isHom_twist_sheafCompose_map_pre_app` and
  `SymplecticGeometry.EquivariantStructure.isHom_twist_sheafComposeIhomTensorIso_hom_app`: the
  maps of twists induced by an equivariant morphism of sheaves and by an intertwining map of
  representations, and currying, are equivariant; for the trivial representations, any linear
  map induces an equivariant map of twists
  (`EquivariantStructure.isHom_twist_trivial_sheafCompose_map_pre_app`).
* `EquivariantStructure.isHom_twist_trivial_sheafComposeIhomIsoOfIsoUnit_hom_app`:
  for a module `L` with the trivial action and `i : L ≅ k`, the evaluation `Hom(L, F) ≅ F` at
  `i⁻¹ 1` is equivariant from the twist to the structure of `F`.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardMap`: the morphism of sheaves of
  invariant sections that an equivariant morphism induces, characterized by its composite with
  the inclusions into the pushforwards
  (`EquivariantStructure.invariantPushforwardMap_comp_invariantPushforwardι`) and on sections
  (`EquivariantStructure.invariantPushforwardMap_hom_app_invariantPushforwardObjEquiv_symm_apply`),
  with the identity and composition laws, and the isomorphism
  `EquivariantStructure.invariantPushforwardMapIso` that an equivariant isomorphism induces. The
  identification `f_* (p_* F)^G ≅ (q_* F)^G` for `p ≫ f = q`
  (`EquivariantStructure.invariantPushforwardPushforwardIso`) is natural for these morphisms
  (`pushforward_map_invariantPushforwardMap_comp_invariantPushforwardPushforwardIso_hom`). An
  equivariant morphism commutes with translates of sections
  (`EquivariantStructure.IsHom.translate_hom_app_apply`), so where it is injective on sections a
  section is invariant exactly when its image is
  (`EquivariantStructure.IsHom.hom_app_mem_invariantSubmodule_iff`), and where it is bijective on
  the sections over `p⁻¹ U` the induced morphism is bijective on those over `U`
  (`EquivariantStructure.IsHom.bijective_invariantPushforwardMap_hom_app`).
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
  (CommSq.vert_inv ⟨hφ.comm g⟩).w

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
    simpa only [Iso.symm_inv] using
      (CommSq.vert_inv (g := (e₁.iso g).symm) (h := (e₂.iso g).symm)
        ⟨by simpa only [Iso.symm_hom] using h g⟩).w

variable (e₁) in
/-- The identity is equivariant. -/
theorem IsHom.id : IsHom e₁ e₁ (𝟙 F₁) where
  comm g := by
    rw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]

variable (e₁ e₂) in
/-- The zero morphism is equivariant for any two structures. -/
theorem IsHom.zero [Limits.HasZeroMorphisms C] : IsHom e₁ e₂ (0 : F₁ ⟶ F₂) where
  comm g := by ext : 2; simp [ObjectProperty.zero_hom]

/-- A composite of equivariant morphisms is equivariant. -/
theorem IsHom.comp {ψ : F₂ ⟶ F₃} (hφ : IsHom e₁ e₂ φ) (hψ : IsHom e₂ e₃ ψ) :
    IsHom e₁ e₃ (φ ≫ ψ) where
  comm g := by
    rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc, hψ.comm g,
      ← Category.assoc, hφ.comm g, Category.assoc]

/-- The inverse of an equivariant isomorphism is equivariant. -/
theorem IsHom.inv {φ : F₁ ≅ F₂} (hφ : IsHom e₁ e₂ φ.hom) : IsHom e₂ e₁ φ.inv := .of_comm_inv
  fun g ↦ by
    simpa only [Functor.mapIso_inv, ObjectProperty.ι_map] using
      (CommSq.horiz_inv (f := (ObjectProperty.ι _).mapIso φ)
        (i := (Presheaf.pushforward C (actionHom ρ g)).mapIso ((ObjectProperty.ι _).mapIso φ))
        ⟨by simpa only [Functor.mapIso_hom, ObjectProperty.ι_map] using hφ.comm_inv g⟩).w

variable {H : Type*} [Monoid H]

/-- An equivariant morphism stays equivariant for the structures restricted along a monoid hom
`π : H →* G`. -/
theorem IsHom.comap (hφ : IsHom e₁ e₂ φ) (π : H →* G) : IsHom (e₁.comap π) (e₂.comap π) φ where
  comm h := by
    rw [comap_iso, comap_iso]
    exact hφ.comm (π h)

/-- The identity of a sheaf is equivariant from one equivariant structure to another exactly when
the two structures are equal. -/
theorem isHom_id_iff {e e' : EquivariantStructure ρ F₁} : IsHom e e' (𝟙 F₁) ↔ e = e' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsHom.id e⟩
  refine EquivariantStructure.ext (funext fun g ↦ Iso.ext ?_)
  have := h.comm g
  rw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at this
  exact this.symm

/-- For a trivial action, every morphism of sheaves is equivariant for the trivial structures. -/
theorem isHom_trivial (hρ : ∀ g, ρ g = 1) (φ : F₁ ⟶ F₂) :
    IsHom (trivial ρ F₁ hρ) (trivial ρ F₂ hρ) φ where
  comm g := by
    ext ⟨V⟩
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app, trivial_iso_hom_app,
      trivial_iso_hom_app]
    exact (φ.hom.naturality _).symm

variable (e₁ e₂) in
/-- For a subsingleton monoid `G`, every morphism of sheaves is equivariant for any two
`G`-equivariant structures: the only element is `1`, whose isomorphisms identify the sections
over `ρ(1)⁻¹ V = V` with those over `V`. -/
theorem isHom_of_subsingleton [Subsingleton G] (φ : F₁ ⟶ F₂) : IsHom e₁ e₂ φ where
  comm g := by
    obtain rfl := Subsingleton.elim g 1
    ext ⟨V⟩
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app, iso_one_hom_app,
      iso_one_hom_app]
    exact (φ.hom.naturality _).symm

end General

section Pullback

variable {X Y : TopCat.{u}} {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F₁ F₂ : Y.Sheaf A} {φ : F₁ ⟶ F₂} (f : X ⟶ Y)

section Monoid

variable {G : Type*} [Monoid G] {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {e₁ : EquivariantStructure ρ F₁} {e₂ : EquivariantStructure ρ F₂}

/-- The pullback of an equivariant morphism commutes with the actions `pullbackAction` of `g` on
the two pullbacks. -/
theorem IsHom.pullback_map_comp_pullbackAction (hφ : IsHom e₁ e₂ φ)
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (Sheaf.pullback A f).map φ ≫ e₂.pullbackAction f hf g =
      e₁.pullbackAction f hf g ≫
        (Sheaf.pushforward A (actionHom σ g)).map ((Sheaf.pullback A f).map φ) := by
  refine Sheaf.pullback_hom_ext' ?_
  refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
    Presheaf.pushforward_map_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    ← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom σ g) _ ((Opens.map f).obj U)).hom]
  simp only [Category.assoc]
  rw [Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc,
    ← Sheaf.pullbackPushforwardUnit_naturality_app_assoc f φ U,
    pullbackPushforwardUnit_app_comp_pullbackAction_app, NatTrans.naturality]
  -- the naturality square names the open `f⁻¹ (ρ(g)⁻¹ U)` as `(Opens.map f).op.obj _`
  simp only [Functor.op_obj, Opposite.unop_op]
  rw [← Sheaf.pullbackPushforwardUnit_naturality_app_assoc f φ ((Opens.map (actionHom ρ g)).obj U),
    hφ.comm_inv_app_assoc]

end Monoid

section Group

variable {G : Type*} [Group G] {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {e₁ : EquivariantStructure ρ F₁} {e₂ : EquivariantStructure ρ F₂}

/-- A morphism `ψ : f^* F₁ ⟶ F₂`, from the pullback of an equivariant sheaf along an equivariant
map to a sheaf on `X` with an equivariant structure `e₂`, is equivariant for the pulled-back
structure and `e₂` if, for each `g`, it intertwines the action `pullbackAction` of `g` on `f^* F₁`
with the inverse of the isomorphism of `g` of `e₂`. -/
theorem IsHom.of_pullbackAction_comp {Y₁ : TopCat.{u}} {ρ₁ : G →* (Y₁ ≃ₜ Y₁)} {F₁ : Y₁.Sheaf A}
    {F₂ : X.Sheaf A} {e₁ : EquivariantStructure ρ₁ F₁} {e₂ : EquivariantStructure σ F₂}
    {f₁ : X ⟶ Y₁} (hf₁ : ∀ g x, f₁ (σ g x) = ρ₁ g (f₁ x)) (ψ : (Sheaf.pullback A f₁).obj F₁ ⟶ F₂)
    (h : ∀ g, ψ ≫ ObjectProperty.homMk
        ((e₂.iso g).inv ≫ (Sheaf.pushforwardObjIso (actionHom σ g) _).inv) =
      e₁.pullbackAction f₁ hf₁ g ≫ (Sheaf.pushforward A (actionHom σ g)).map ψ) :
    IsHom (e₁.pullback f₁ hf₁) e₂ ψ :=
  .of_comm_inv fun g ↦ NatTrans.ext (funext fun ⟨V⟩ ↦ by
    have := NatTrans.congr_app (congrArg (fun α ↦ α.hom) (h g)) (op V)
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app, NatTrans.comp_app] at this
    rw [NatTrans.comp_app, NatTrans.comp_app, pullback_iso_inv, NatTrans.comp_app,
      Presheaf.pushforward_map_app, Sheaf.pushforwardObjIso_hom_app, Category.assoc]
    have h := congrArg (· ≫ (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom) this
    simp only [Category.assoc] at h
    rw [Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
      Sheaf.homMk_comp_pushforwardObjIso_inv_hom_app_comp_pushforwardObjObjIso_hom] at h
    -- `h` names the open `σ(g)⁻¹ V` as `unop (op _)`
    exact h)

/-- A morphism between the pullbacks of two equivariant sheaves along equivariant maps is
equivariant for the pulled-back structures if it intertwines the actions `pullbackAction` of each
`g` on the two pullbacks. -/
theorem IsHom.of_comp_pullbackAction {Y₁ Y₂ : TopCat.{u}} {ρ₁ : G →* (Y₁ ≃ₜ Y₁)}
    {ρ₂ : G →* (Y₂ ≃ₜ Y₂)} {F₁ : Y₁.Sheaf A} {F₂ : Y₂.Sheaf A} {e₁ : EquivariantStructure ρ₁ F₁}
    {e₂ : EquivariantStructure ρ₂ F₂} {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂}
    (hf₁ : ∀ g x, f₁ (σ g x) = ρ₁ g (f₁ x)) (hf₂ : ∀ g x, f₂ (σ g x) = ρ₂ g (f₂ x))
    (ψ : (Sheaf.pullback A f₁).obj F₁ ⟶ (Sheaf.pullback A f₂).obj F₂)
    (h : ∀ g, ψ ≫ e₂.pullbackAction f₂ hf₂ g =
      e₁.pullbackAction f₁ hf₁ g ≫ (Sheaf.pushforward A (actionHom σ g)).map ψ) :
    IsHom (e₁.pullback f₁ hf₁) (e₂.pullback f₂ hf₂) ψ :=
  .of_pullbackAction_comp hf₁ ψ fun g ↦ by
    convert h g using 2
    ext1
    simp only [ObjectProperty.homMk_hom, pullback_iso_inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- The pullback of an equivariant morphism along an equivariant map is equivariant for the
pulled-back structures. -/
theorem IsHom.pullback (hφ : IsHom e₁ e₂ φ) (hf : ∀ g x, f (σ g x) = ρ g (f x)) :
    IsHom (e₁.pullback f hf) (e₂.pullback f hf) ((Sheaf.pullback A f).map φ) :=
  .of_comp_pullbackAction hf hf _ (hφ.pullback_map_comp_pullbackAction f hf)

omit f in
/-- The restriction of an equivariant morphism to a subset `Z` that every `ρ g` maps into itself,
its pullback along the inclusion `Z → Y`, is equivariant for the restricted structures. -/
theorem IsHom.restrict (hφ : IsHom e₁ e₂ φ) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    IsHom (e₁.restrict Z hZ) (e₂.restrict Z hZ)
      ((Sheaf.pullback A (ofHom (ContinuousMap.subtypeVal Z))).map φ) := by
  rw [restrict_def, restrict_def]
  exact hφ.pullback _ (ofHom_subtypeVal_restrictAction ρ Z hZ)

omit f in
/-- The restriction of an equivariant morphism to an open `V` that every `ρ g` maps into itself,
its pullback along the inclusion `V.ofHomVal`, is equivariant for the restricted structures
`EquivariantStructure.restrictOpen`. -/
theorem IsHom.restrictOpen (hφ : IsHom e₁ e₂ φ) (V : Opens Y) (hV : ∀ g, Set.MapsTo (ρ g) V V) :
    IsHom (e₁.restrictOpen V hV) (e₂.restrictOpen V hV)
      ((Sheaf.pullback A V.ofHomVal).map φ) := by
  rw [restrictOpen_def, restrictOpen_def]
  exact hφ.pullback _ (Opens.ofHomVal_restrictAction ρ V hV)

/-- A morphism `ψ : f^* F ⟶ F₁` from the pullback of a `G`-equivariant sheaf `F` along an
equivariant map `f` to a `G`-equivariant sheaf `F₁` on `X` is equivariant for the pulled-back
structure and `e₁` if it commutes with the inverses of the isomorphisms of each `g` on the images
of sections of `F` under the unit `F ⟶ f_* f^* F`: for a section of `F` over `U`, its image under
the unit, then `ψ`, then the inverse of the isomorphism of `g` of `e₁`, is its image under the
inverse of the isomorphism of `g` of `e`, then the unit over `ρ(g)⁻¹ U`, then `ψ`, read over
`f⁻¹ (ρ(g)⁻¹ U) = σ(g)⁻¹ (f⁻¹ U)`. -/
theorem IsHom.of_pullbackPushforwardUnit_app {F : Y.Sheaf A} {e : EquivariantStructure ρ F}
    {F₁ : X.Sheaf A} {e₁ : EquivariantStructure σ F₁} (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (ψ : (Sheaf.pullback A f).obj F ⟶ F₁)
    (h : ∀ g U, (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
        ψ.hom.app (op ((Opens.map f).obj U)) ≫ (e₁.iso g).inv.app (op ((Opens.map f).obj U)) =
      (e.iso g).inv.app (op U) ≫
        (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
          ψ.hom.app (op ((Opens.map f).obj ((Opens.map (actionHom ρ g)).obj U))) ≫
            F₁.obj.map (eqToHom (congrArg op (map_map_actionHom_obj f hf g U)))) :
    IsHom (e.pullback f hf) e₁ ψ :=
  .of_pullbackAction_comp hf ψ fun g ↦
    Sheaf.pullback_hom_ext' (by
      exact NatTrans.ext (funext fun ⟨U⟩ ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
          Presheaf.pushforward_map_app, ObjectProperty.FullSubcategory.comp_hom,
          ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
          ← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom σ g) _ ((Opens.map f).obj U)).hom]
        simp only [Category.assoc]
        rw [Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
          pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc,
          Sheaf.homMk_comp_pushforwardObjIso_inv_hom_app_comp_pushforwardObjObjIso_hom, h g U]
        simp only [← ψ.hom.naturality]))

/-- For trivial actions on `X` and `Y`, the equivariant structure on `f^* F` pulled back from the
trivial structure of `F` is the trivial structure of `f^* F`. -/
theorem pullback_trivial (F : Y.Sheaf A) (hσ : ∀ g, σ g = 1) (hρ : ∀ g, ρ g = 1) :
    (trivial ρ F hρ).pullback f (fun g x ↦ by rw [hσ, hρ]; rfl) =
      trivial σ ((Sheaf.pullback A f).obj F) hσ :=
  isHom_id_iff.1 <| .of_pullbackPushforwardUnit_app f _ _ fun g U ↦ by
    rw [trivial_iso_inv_app, trivial_iso_inv_app, ObjectProperty.FullSubcategory.id_hom,
      NatTrans.id_app, NatTrans.id_app]
    -- the identities are those of the sections of `f^* F` over `f⁻¹ U`, the target of the unit
    -- only after unfolding the pushforward along `f`, so `rw` does not find them
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ _ ≫ ·) (Category.id_comp _)).symm)
    rw [(Sheaf.pullbackPushforwardUnit f F).naturality_assoc, Presheaf.pushforward_obj_map,
      ← Functor.map_comp]
    exact congrArg (_ ≫ ·) (congrArg _ (Subsingleton.elim _ _))

omit f in
variable (e₁) in
/-- For two equal equivariant maps `f = f'`, the transport `eqToHom` from `f^* F₁` to `f'^* F₁`
is equivariant, from the structure pulled back along `f` to that pulled back along `f'`. -/
theorem isHom_eqToHom_pullback_of_eq {f f' : X ⟶ Y} (h : f = f')
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) (hf' : ∀ g x, f' (σ g x) = ρ g (f' x)) :
    IsHom (e₁.pullback f hf) (e₁.pullback f' hf')
      (eqToHom (congrArg (fun f ↦ (Sheaf.pullback A f).obj F₁) h)) := by
  subst h
  rw [eqToHom_refl]
  exact IsHom.id _

end Group

end Pullback

section PullbackComp

variable {G G' G'' : Type*} {Y Y' Y'' : TopCat.{u}}
variable [Group G] [Group G'] [Group G''] {ρ : G →* (Y ≃ₜ Y)} {ρ' : G' →* (Y' ≃ₜ Y')}
  {ρ'' : G'' →* (Y'' ≃ₜ Y'')} {A : Type*} [Category.{u} A] {FA : A → A → Type*}
  {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [Limits.HasColimits A] [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F'' : Y''.Sheaf A}
  {e'' : EquivariantStructure ρ'' F''} {π : G →* G'} {π' : G' →* G''} {p : Y ⟶ Y'} {p' : Y' ⟶ Y''}
  (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) (hp' : ∀ g y, p' (ρ' g y) = (ρ''.comp π') g (p' y))

/-- A morphism `ψ : (p ≫ p')^* F'' ⟶ p^* p'^* F''` that sends the image of a section under the unit
for `p ≫ p'` to its image under the unit for `p'` and then the unit for `p` intertwines the
actions of `g` on the two pullbacks. -/
private theorem comp_pullbackAction_of_pullbackPushforwardUnit
    (ψ : (Sheaf.pullback A (p ≫ p')).obj F'' ⟶
      (Sheaf.pullback A p).obj ((Sheaf.pullback A p').obj F''))
    (hψ : ∀ W, (Sheaf.pullbackPushforwardUnit (p ≫ p') F'').app (op W) ≫
        ψ.hom.app (op ((Opens.map p).obj ((Opens.map p').obj W))) =
      (Sheaf.pullbackPushforwardUnit p' F'').app (op W) ≫
        (Sheaf.pullbackPushforwardUnit p ((Sheaf.pullback A p').obj F'')).app
          (op ((Opens.map p').obj W))) (g : G) :
    ψ ≫ (((e''.comap π').pullback p' hp').comap π).pullbackAction p hp g =
      (e''.comap (π'.comp π)).pullbackAction (p ≫ p')
          (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') g ≫
        (Sheaf.pushforward A (actionHom ρ g)).map ψ := by
  refine Sheaf.pullback_hom_ext' ?_
  refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
    Presheaf.pushforward_map_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    ← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom ρ g) _ ((Opens.map (p ≫ p')).obj U)).hom]
  simp only [Category.assoc]
  rw [Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc]
  dsimp only [Opens.map_comp_obj]
  -- the objects of the composites below agree only by unfolding `Sheaf.pullback` and
  -- `Presheaf.pushforward`, which `rw` does not do, so the steps are terms
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hψ U)).trans ?_)
  -- the right side: `ψ` commutes with the restriction, then `hψ` over `ρ''(π' (π g))⁻¹ U`
  have hR := congrArg (((e''.comap (π'.comp π)).iso g).inv.app (op U) ≫ ·)
    ((congrArg (_ ≫ ·) (ψ.hom.naturality (eqToHom (congrArg op (map_map_actionHom_obj (p ≫ p')
      (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') g U))))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (hψ ((Opens.map (actionHom (ρ''.comp (π'.comp π)) g)).obj U)))))
  refine Eq.trans ?_ hR.symm
  -- the left side: the action of `g` on `p^* p'^* F''`, then that of `π g` on `p'^* F''`
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·)
    (pullbackPushforwardUnit_app_comp_pullbackAction_app _ p hp g _)).trans ?_
  rw [comap_iso]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (pullbackPushforwardUnit_app_comp_pullback_iso_inv_app (e''.comap π') p' hp' (π g) U)).trans ?_)
  simp only [Category.assoc]
  -- the unit for `p` commutes with the restriction, and the two restrictions combine
  have hn := (Sheaf.pullbackPushforwardUnit p ((Sheaf.pullback A p').obj F'')).naturality
    (eqToHom (congrArg op (map_map_actionHom_obj p' hp' (π g) U)))
  have inner := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((Sheaf.pullback A p).obj
    ((Sheaf.pullback A p').obj F'')).obj.map (eqToHom (congrArg op
      (map_map_actionHom_obj p hp g ((Opens.map p').obj U))))) hn).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (((((Sheaf.pullback A p).obj ((Sheaf.pullback A p').obj F'')).obj.map_comp _ _).symm).trans
        (congrArg ((Sheaf.pullback A p).obj ((Sheaf.pullback A p').obj F'')).obj.map
          (Subsingleton.elim _ (eqToHom (congrArg op (map_map_actionHom_obj (p ≫ p')
            (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') g U)))))))))
  rw [comap_iso, comap_iso]
  exact (congrArg (_ ≫ _ ≫ ·) inner).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

/-- The inverse `q^* F'' ≅ p^* p'^* F''` of the isomorphism of `TopCat.Sheaf.pullbackCompIsoOfEq`,
for a map `q` equal to `p ≫ p'`, is equivariant, from the structure of the pullback along `q` to
that of the pullback along `p` of the pullback along `p'`. -/
theorem IsHom.pullbackCompIsoOfEq_inv_app_of_eq {q : Y ⟶ Y''}
    (hq : ∀ g y, q (ρ g y) = (ρ''.comp (π'.comp π)) g (q y)) (h : p ≫ p' = q) :
    IsHom ((e''.comap (π'.comp π)).pullback q hq)
      (((e''.comap π').pullback p' hp').comap π |>.pullback p hp)
      ((Sheaf.pullbackCompIsoOfEq A h).inv.app F'') := by
  subst h
  exact .of_comp_pullbackAction _ hp _ (comp_pullbackAction_of_pullbackPushforwardUnit hp hp' _
    (Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app p p' F''))

/-- The isomorphism `p^* p'^* F'' ≅ q^* F''` of `TopCat.Sheaf.pullbackCompIsoOfEq`, for a map `q`
equal to `p ≫ p'`, is equivariant: from the structure of the pullback along `p` of the pullback
along `p'`, restricted along `π`, to that of the pullback along `q`, equivariant along `π' ∘ π`. -/
theorem IsHom.pullbackCompIsoOfEq_hom_app_of_eq {q : Y ⟶ Y''}
    (hq : ∀ g y, q (ρ g y) = (ρ''.comp (π'.comp π)) g (q y)) (h : p ≫ p' = q) :
    IsHom (((e''.comap π').pullback p' hp').comap π |>.pullback p hp)
      ((e''.comap (π'.comp π)).pullback q hq) ((Sheaf.pullbackCompIsoOfEq A h).hom.app F'') :=
  IsHom.inv (φ := ((Sheaf.pullbackCompIsoOfEq A h).app F'').symm)
    (IsHom.pullbackCompIsoOfEq_inv_app_of_eq hp hp' hq h)

end PullbackComp

section PullbackCompSelf

variable {G : Type*} [Group G] {Y Y' Y'' : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {ρ' : G →* (Y' ≃ₜ Y')} {ρ'' : G →* (Y'' ≃ₜ Y'')} {A : Type*} [Category.{u} A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [Limits.HasColimits A] [Limits.HasLimits A]
  [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F'' : Y''.Sheaf A}
  {e'' : EquivariantStructure ρ'' F''} {p : Y ⟶ Y'} {p' : Y' ⟶ Y''}
  (hp : ∀ g y, p (ρ g y) = ρ' g (p y)) (hp' : ∀ g y, p' (ρ' g y) = ρ'' g (p' y))

/-- The inverse `q^* F'' ≅ p^* p'^* F''` of the isomorphism of `TopCat.Sheaf.pullbackCompIsoOfEq`,
for a map `q` equal to `p ≫ p'` and actions of one group `G` on the three spaces, is equivariant,
from the structure of the pullback along `q` to that of the pullback along `p` of the pullback
along `p'`. This is `IsHom.pullbackCompIsoOfEq_inv_app_of_eq` for identity group homs. -/
theorem IsHom.pullbackCompIsoOfEq_inv_app_of_eq' {q : Y ⟶ Y''}
    (hq : ∀ g y, q (ρ g y) = ρ'' g (q y)) (h : p ≫ p' = q) :
    IsHom (e''.pullback q hq) ((e''.pullback p' hp').pullback p hp)
      ((Sheaf.pullbackCompIsoOfEq A h).inv.app F'') := by
  have h' := IsHom.pullbackCompIsoOfEq_inv_app_of_eq (e'' := e'') (π := MonoidHom.id G)
    (π' := MonoidHom.id G) hp hp' hq h
  simp only [MonoidHom.comp_id, comap_id] at h'
  exact h'

/-- The isomorphism `p^* p'^* F'' ≅ q^* F''` of `TopCat.Sheaf.pullbackCompIsoOfEq`, for a map `q`
equal to `p ≫ p'` and actions of one group `G` on the three spaces, is equivariant, from the
structure of the pullback along `p` of the pullback along `p'` to that of the pullback along `q`.
This is `IsHom.pullbackCompIsoOfEq_hom_app_of_eq` for identity group homs. -/
theorem IsHom.pullbackCompIsoOfEq_hom_app_of_eq' {q : Y ⟶ Y''}
    (hq : ∀ g y, q (ρ g y) = ρ'' g (q y)) (h : p ≫ p' = q) :
    IsHom ((e''.pullback p' hp').pullback p hp) (e''.pullback q hq)
      ((Sheaf.pullbackCompIsoOfEq A h).hom.app F'') :=
  IsHom.inv (φ := ((Sheaf.pullbackCompIsoOfEq A h).app F'').symm)
    (IsHom.pullbackCompIsoOfEq_inv_app_of_eq' hp hp' hq h)

end PullbackCompSelf

section PullbackTrivial

variable {G : Type*} [Group G] {Y Y' Y'' : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] (F'' : Y''.Sheaf A) {p : Y ⟶ Y'}
  (r : Y' ⟶ Y'') (hp : ∀ g y, p (ρ g y) = p y)

/-- For a map `p : Y ⟶ Y'` with `p ∘ ρ g = p` for all `g`, any map `r : Y' ⟶ Y''` and a
map `q` equal to `p ≫ r`, the identification `q^* F'' ≅ p^* r^* F''` of
`TopCat.Sheaf.pullbackCompIsoOfEq` is equivariant for the structures pulled back from the trivial
ones of `F''` on `Y''` and of `r^* F''` on `Y'`. -/
theorem isHom_pullbackCompIsoOfEq_inv_app_pullback_trivial {q : Y ⟶ Y''} (hq : p ≫ r = q) :
    IsHom ((trivial (1 : G →* (Y'' ≃ₜ Y'')) F'' fun _ ↦ rfl).pullback q
        (apply_eq_one_apply_of_apply_eq q (hq ▸ TopCat.comp_apply_eq_of_apply_eq hp r)))
      ((trivial (1 : G →* (Y' ≃ₜ Y')) ((Sheaf.pullback A r).obj F'') fun _ ↦ rfl).pullback p
        (apply_eq_one_apply_of_apply_eq p hp))
      ((Sheaf.pullbackCompIsoOfEq A hq).inv.app F'') := by
  subst hq
  -- the case of `IsHom.pullbackCompIsoOfEq_inv_app_of_eq'` for the trivial actions on `Y'` and
  -- `Y''`, where the structure pulled back along `r` is the trivial one by `pullback_trivial`
  have hr : ∀ (g : G) (y : Y'), r ((1 : G →* (Y' ≃ₜ Y')) g y) = (1 : G →* (Y'' ≃ₜ Y'')) g (r y) :=
    fun _ _ ↦ by simp
  have h := IsHom.pullbackCompIsoOfEq_inv_app_of_eq' (e'' := trivial (1 : G →* (Y'' ≃ₜ Y'')) F''
    fun _ ↦ rfl) (ρ' := 1) (p := p) (p' := r) (apply_eq_one_apply_of_apply_eq p hp) hr
    (apply_eq_one_apply_of_apply_eq (p ≫ r) (TopCat.comp_apply_eq_of_apply_eq hp r)) rfl
  rwa [pullback_trivial r F'' (σ := 1) (ρ := 1) (fun _ ↦ rfl) (fun _ ↦ rfl)] at h

/-- For a map `p : Y ⟶ Y'` with `p ∘ ρ g = p` for all `g`, any map `r : Y' ⟶ Y''` and a
map `q` equal to `p ≫ r`, the identification `p^* r^* F'' ≅ q^* F''` of
`TopCat.Sheaf.pullbackCompIsoOfEq` is equivariant for the structures pulled back from the trivial
ones of `r^* F''` on `Y'` and of `F''` on `Y''`. -/
theorem isHom_pullbackCompIsoOfEq_hom_app_pullback_trivial {q : Y ⟶ Y''} (hq : p ≫ r = q) :
    IsHom ((trivial (1 : G →* (Y' ≃ₜ Y')) ((Sheaf.pullback A r).obj F'') fun _ ↦ rfl).pullback p
        (apply_eq_one_apply_of_apply_eq p hp))
      ((trivial (1 : G →* (Y'' ≃ₜ Y'')) F'' fun _ ↦ rfl).pullback q
        (apply_eq_one_apply_of_apply_eq q (hq ▸ TopCat.comp_apply_eq_of_apply_eq hp r)))
      ((Sheaf.pullbackCompIsoOfEq A hq).hom.app F'') :=
  IsHom.inv (φ := ((Sheaf.pullbackCompIsoOfEq A hq).app F'').symm)
    (isHom_pullbackCompIsoOfEq_inv_app_pullback_trivial F'' r hp hq)

end PullbackTrivial

section PullbackSquare

variable {G Gₓ G' G'' : Type*} [Group G] [Group Gₓ] [Group G'] [Group G'']
  {W X Y Z : TopCat.{u}} {ρ : G →* (W ≃ₜ W)} {ρₓ : Gₓ →* (X ≃ₜ X)} {ρ' : G' →* (Y ≃ₜ Y)}
  {ρ'' : G'' →* (Z ≃ₜ Z)} {A : Type*} [Category.{u} A] {FA : A → A → Type*}
  {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [Limits.HasColimits A] [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F'' : Z.Sheaf A}
  {e'' : EquivariantStructure ρ'' F''} {πf : G →* Gₓ} {πg : Gₓ →* G''} {πf' : G →* G'}
  {πg' : G' →* G''} {f : W ⟶ X} {g : X ⟶ Z} {f' : W ⟶ Y} {g' : Y ⟶ Z}
  (hf : ∀ a w, f (ρ a w) = (ρₓ.comp πf) a (f w)) (hg : ∀ a x, g (ρₓ a x) = (ρ''.comp πg) a (g x))
  (hf' : ∀ a w, f' (ρ a w) = (ρ'.comp πf') a (f' w))
  (hg' : ∀ a y, g' (ρ' a y) = (ρ''.comp πg') a (g' y))

/-- For a commutative square `f ≫ g = f' ≫ g'` of maps, equivariant along homs of groups whose
two composites `πg ∘ πf` and `πg' ∘ πf'` agree, the identification `f^* g^* F'' ≅ f'^* g'^* F''`
of `TopCat.Sheaf.pullbackCompIsoOfComm` is equivariant: from the structure of the pullback along
`f` of the pullback along `g`, restricted along `πf`, to that of the pullback along `f'` of the
pullback along `g'`, restricted along `πf'`. -/
theorem IsHom.pullbackCompIsoOfComm_hom_app (w : f ≫ g = f' ≫ g')
    (hπ : πg.comp πf = πg'.comp πf') :
    IsHom (((e''.comap πg).pullback g hg).comap πf |>.pullback f hf)
      (((e''.comap πg').pullback g' hg').comap πf' |>.pullback f' hf')
      ((Sheaf.pullbackCompIsoOfComm A w).hom.app F'') := by
  rw [Sheaf.pullbackCompIsoOfComm_hom_app]
  -- the middle structure, on `(f' ≫ g')^* F''`, is restricted along `πg ∘ πf` on the left and
  -- along `πg' ∘ πf'` on the right; generalizing it lets `hπ` identify the two
  have key : ∀ (σ : G →* G'') (_ : πg'.comp πf' = σ)
      (hq : ∀ a w, (f' ≫ g') (ρ a w) = (ρ''.comp σ) a ((f' ≫ g') w)),
      IsHom ((e''.comap σ).pullback (f' ≫ g') hq)
        (((e''.comap πg').pullback g' hg').comap πf' |>.pullback f' hf')
        ((Sheaf.pullbackCompIsoOfEq A (f := f') (g := g') rfl).inv.app F'') := by
    rintro _ rfl hq
    exact IsHom.pullbackCompIsoOfEq_inv_app_of_eq hf' hg' hq rfl
  exact (IsHom.pullbackCompIsoOfEq_hom_app_of_eq hf hg
    (hπ ▸ comp_apply_eq_of_semiconj_of_semiconj πf' πg' f' g' hf' hg') w).comp (key _ hπ.symm _)

/-- The inverse `f'^* g'^* F'' ≅ f^* g^* F''` of the identification of
`TopCat.Sheaf.pullbackCompIsoOfComm`, for a commutative square `f ≫ g = f' ≫ g'` of maps
equivariant along homs of groups with `πg ∘ πf = πg' ∘ πf'`, is equivariant. -/
theorem IsHom.pullbackCompIsoOfComm_inv_app (w : f ≫ g = f' ≫ g')
    (hπ : πg.comp πf = πg'.comp πf') :
    IsHom (((e''.comap πg').pullback g' hg').comap πf' |>.pullback f' hf')
      (((e''.comap πg).pullback g hg).comap πf |>.pullback f hf)
      ((Sheaf.pullbackCompIsoOfComm A w).inv.app F'') :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm A w).app F'')
    (IsHom.pullbackCompIsoOfComm_hom_app hf hg hf' hg' w hπ)

end PullbackSquare

section PullbackSquareSelf

variable {G : Type*} [Group G] {W X Y Z : TopCat.{u}} {ρ : G →* (W ≃ₜ W)} {ρₓ : G →* (X ≃ₜ X)}
  {ρ' : G →* (Y ≃ₜ Y)} {ρ'' : G →* (Z ≃ₜ Z)} {A : Type*} [Category.{u} A] {FA : A → A → Type*}
  {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [Limits.HasColimits A] [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F'' : Z.Sheaf A}
  {e'' : EquivariantStructure ρ'' F''} {f : W ⟶ X} {g : X ⟶ Z} {f' : W ⟶ Y} {g' : Y ⟶ Z}
  (hf : ∀ a w, f (ρ a w) = ρₓ a (f w)) (hg : ∀ a x, g (ρₓ a x) = ρ'' a (g x))
  (hf' : ∀ a w, f' (ρ a w) = ρ' a (f' w)) (hg' : ∀ a y, g' (ρ' a y) = ρ'' a (g' y))

/-- For a commutative square `f ≫ g = f' ≫ g'` of maps equivariant for actions of one group `G`
on the four spaces, the identification `f^* g^* F'' ≅ f'^* g'^* F''` of
`TopCat.Sheaf.pullbackCompIsoOfComm` is equivariant, from the structure of the pullback along `f`
of the pullback along `g` to that of the pullback along `f'` of the pullback along `g'`. This is
`IsHom.pullbackCompIsoOfComm_hom_app` for identity group homs. -/
theorem IsHom.pullbackCompIsoOfComm_hom_app' (w : f ≫ g = f' ≫ g') :
    IsHom ((e''.pullback g hg).pullback f hf) ((e''.pullback g' hg').pullback f' hf')
      ((Sheaf.pullbackCompIsoOfComm A w).hom.app F'') := by
  have h := IsHom.pullbackCompIsoOfComm_hom_app (e'' := e'') (πf := MonoidHom.id G)
    (πg := MonoidHom.id G) (πf' := MonoidHom.id G) (πg' := MonoidHom.id G) hf hg hf' hg' w rfl
  simp only [comap_id] at h
  exact h

/-- The inverse `f'^* g'^* F'' ≅ f^* g^* F''` of the identification of
`TopCat.Sheaf.pullbackCompIsoOfComm`, for a commutative square `f ≫ g = f' ≫ g'` of maps
equivariant for actions of one group `G`, is equivariant. This is
`IsHom.pullbackCompIsoOfComm_inv_app` for identity group homs. -/
theorem IsHom.pullbackCompIsoOfComm_inv_app' (w : f ≫ g = f' ≫ g') :
    IsHom ((e''.pullback g' hg').pullback f' hf') ((e''.pullback g hg).pullback f hf)
      ((Sheaf.pullbackCompIsoOfComm A w).inv.app F'') :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm A w).app F'')
    (IsHom.pullbackCompIsoOfComm_hom_app' hf hg hf' hg' w)

end PullbackSquareSelf

section PullbackSquareComap

variable {G G' : Type*} [Group G] [Group G'] {W X Y Z : TopCat.{u}} {A : Type*}
  [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [Limits.HasColimits A] [Limits.HasLimits A]
  [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F'' : Z.Sheaf A} {π : G →* G'}
  {f : W ⟶ X} {g : X ⟶ Z} {f' : W ⟶ Y} {g' : Y ⟶ Z}

section

variable {ρ : G →* (W ≃ₜ W)} {ρₓ : G →* (X ≃ₜ X)} {ρ' : G' →* (Y ≃ₜ Y)}
  {ρ'' : G' →* (Z ≃ₜ Z)} {e'' : EquivariantStructure ρ'' F''}
  (hf : ∀ a w, f (ρ a w) = ρₓ a (f w)) (hg : ∀ a x, g (ρₓ a x) = (ρ''.comp π) a (g x))
  (hf' : ∀ a w, f' (ρ a w) = (ρ'.comp π) a (f' w)) (hg' : ∀ a y, g' (ρ' a y) = ρ'' a (g' y))

/-- For a commutative square `f ≫ g = f' ≫ g'` in which `G` acts on `W` and `X`, `G'` acts on
`Y` and `Z`, the maps `f` and `g'` are equivariant and `g` and `f'` are equivariant along
`π : G →* G'`, the identification `f^* g^* F'' ≅ f'^* g'^* F''` of
`TopCat.Sheaf.pullbackCompIsoOfComm` is equivariant: from the structure of the pullback along
`f` of the pullback along `g` of the structure of `F''` restricted along `π`, to that of the
pullback along `f'` of the pullback along `g'` of the structure of `F''`, restricted along `π`.
This is `IsHom.pullbackCompIsoOfComm_hom_app` for identity group homs on `f` and `g'`. -/
theorem IsHom.pullbackCompIsoOfComm_hom_app_comap_pullback (w : f ≫ g = f' ≫ g') :
    IsHom (((e''.comap π).pullback g hg).pullback f hf)
      (((e''.pullback g' hg').comap π).pullback f' hf')
      ((Sheaf.pullbackCompIsoOfComm A w).hom.app F'') := by
  have h := IsHom.pullbackCompIsoOfComm_hom_app (e'' := e'') (πf := MonoidHom.id G)
    (πg := π) (πf' := π) (πg' := MonoidHom.id G') hf hg hf' hg' w rfl
  rwa [comap_id, comap_id] at h

/-- The inverse `f'^* g'^* F'' ≅ f^* g^* F''` of the identification of
`IsHom.pullbackCompIsoOfComm_hom_app_comap_pullback`, for a commutative square
`f ≫ g = f' ≫ g'` with `f` and `g'` equivariant and `g` and `f'` equivariant along `π`, is
equivariant. -/
theorem IsHom.pullbackCompIsoOfComm_inv_app_comap_pullback (w : f ≫ g = f' ≫ g') :
    IsHom (((e''.pullback g' hg').comap π).pullback f' hf')
      (((e''.comap π).pullback g hg).pullback f hf)
      ((Sheaf.pullbackCompIsoOfComm A w).inv.app F'') :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm A w).app F'')
    (IsHom.pullbackCompIsoOfComm_hom_app_comap_pullback hf hg hf' hg' w)

end

section

variable {ρ : G →* (W ≃ₜ W)} {ρₓ : G' →* (X ≃ₜ X)} {ρ' : G →* (Y ≃ₜ Y)}
  {ρ'' : G' →* (Z ≃ₜ Z)} {e'' : EquivariantStructure ρ'' F''}
  (hf : ∀ a w, f (ρ a w) = (ρₓ.comp π) a (f w)) (hg : ∀ a x, g (ρₓ a x) = ρ'' a (g x))
  (hf' : ∀ a w, f' (ρ a w) = ρ' a (f' w)) (hg' : ∀ a y, g' (ρ' a y) = (ρ''.comp π) a (g' y))

/-- For a commutative square `f ≫ g = f' ≫ g'` in which `G` acts on `W` and `Y`, `G'` acts on
`X` and `Z`, the maps `g` and `f'` are equivariant and `f` and `g'` are equivariant along
`π : G →* G'`, the identification `f^* g^* F'' ≅ f'^* g'^* F''` of
`TopCat.Sheaf.pullbackCompIsoOfComm` is equivariant: from the structure of the pullback along
`f` of the pullback along `g` of the structure of `F''`, restricted along `π`, to that of the
pullback along `f'` of the pullback along `g'` of the structure of `F''` restricted along `π`.
This is `IsHom.pullbackCompIsoOfComm_hom_app` for identity group homs on `g` and `f'`. -/
theorem IsHom.pullbackCompIsoOfComm_hom_app_pullback_comap (w : f ≫ g = f' ≫ g') :
    IsHom (((e''.pullback g hg).comap π).pullback f hf)
      (((e''.comap π).pullback g' hg').pullback f' hf')
      ((Sheaf.pullbackCompIsoOfComm A w).hom.app F'') := by
  have h := IsHom.pullbackCompIsoOfComm_hom_app (e'' := e'') (πf := π)
    (πg := MonoidHom.id G') (πf' := MonoidHom.id G) (πg' := π) hf hg hf' hg' w rfl
  rwa [comap_id, comap_id] at h

/-- The inverse `f'^* g'^* F'' ≅ f^* g^* F''` of the identification of
`IsHom.pullbackCompIsoOfComm_hom_app_pullback_comap`, for a commutative square
`f ≫ g = f' ≫ g'` with `g` and `f'` equivariant and `f` and `g'` equivariant along `π`, is
equivariant. -/
theorem IsHom.pullbackCompIsoOfComm_inv_app_pullback_comap (w : f ≫ g = f' ≫ g') :
    IsHom (((e''.comap π).pullback g' hg').pullback f' hf')
      (((e''.pullback g hg).comap π).pullback f hf)
      ((Sheaf.pullbackCompIsoOfComm A w).inv.app F'') :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm A w).app F'')
    (IsHom.pullbackCompIsoOfComm_hom_app_pullback_comap hf hg hf' hg' w)

end

end PullbackSquareComap

section RestrictPullback

variable {G G' : Type*} [Group G] [Group G'] {Y Y' : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {ρ' : G' →* (Y' ≃ₜ Y')} {π : G →* G'} {p : Y ⟶ Y'} {A : Type*} [Category.{u} A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [Limits.HasColimits A] [Limits.HasLimits A]
  [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F' : Y'.Sheaf A}
  (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) (e' : EquivariantStructure ρ' F')

/-- Let `p : Y ⟶ Y'` be equivariant along `π`, let `Z ⊆ Y` and `Z' ⊆ Y'` be subsets that the
actions map into themselves, and let `q : Z ⟶ Z'` commute with `p` and the inclusions of `Z`
and `Z'`, so that `q` is equivariant along `π` for the restricted actions
(`TopCat.restrictAction_comp_apply_of_comm`). The identification
`TopCat.Sheaf.pullbackCompIsoOfComm` of this square, from the restriction to `Z` of `p^* F'` to
the pullback along `q` of the restriction of `F'` to `Z'`, is equivariant: from the restriction
of the structure of `p^* F'` to the pullback along `q` of the restricted structure of `F'`,
restricted along `π`. -/
theorem IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm {Z : Set Y}
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) {Z' : Set Y'} (hZ' : ∀ g, Set.MapsTo (ρ' g) Z' Z')
    {q : TopCat.of Z ⟶ TopCat.of Z'}
    (w : ofHom (ContinuousMap.subtypeVal Z) ≫ p = q ≫ ofHom (ContinuousMap.subtypeVal Z')) :
    IsHom (((e'.comap π).pullback p hp).restrict Z hZ)
      (((e'.restrict Z' hZ').comap π).pullback q
        (restrictAction_comp_apply_of_comm hp hZ hZ' w))
      ((Sheaf.pullbackCompIsoOfComm _ w).hom.app F') := by
  rw [restrict_def, restrict_def]
  exact IsHom.pullbackCompIsoOfComm_hom_app_comap_pullback (e'' := e')
    (ofHom_subtypeVal_restrictAction ρ Z hZ) hp (restrictAction_comp_apply_of_comm hp hZ hZ' w)
    (ofHom_subtypeVal_restrictAction ρ' Z' hZ') w

/-- The inverse of the identification of `IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm`,
from the pullback along `q : Z ⟶ Z'` of the restriction of `F'` to `Z'` to the restriction to
`Z` of `p^* F'`, is equivariant. -/
theorem IsHom.restrict_pullbackCompIsoOfComm_inv_app_of_comm {Z : Set Y}
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) {Z' : Set Y'} (hZ' : ∀ g, Set.MapsTo (ρ' g) Z' Z')
    {q : TopCat.of Z ⟶ TopCat.of Z'}
    (w : ofHom (ContinuousMap.subtypeVal Z) ≫ p = q ≫ ofHom (ContinuousMap.subtypeVal Z')) :
    IsHom (((e'.restrict Z' hZ').comap π).pullback q
        (restrictAction_comp_apply_of_comm hp hZ hZ' w))
      (((e'.comap π).pullback p hp).restrict Z hZ)
      ((Sheaf.pullbackCompIsoOfComm _ w).inv.app F') :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm _ w).app F')
    (IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm hp e' hZ hZ' w)

variable (Z : Set Y') (hZ : ∀ g, Set.MapsTo (ρ' g) Z Z)

/-- Let `p` be equivariant along `π` and let `Z` be a subset of `Y'` that the action maps into
itself. The square of `p`, the inclusions of `p ⁻¹' Z` and `Z`, and the restriction
`p ⁻¹' Z → Z` of `p` commutes (Tau Ceti's `TopCat.ofHom_subtypeVal_comp`), and its
identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the restriction to `p ⁻¹' Z` of `p^* F'`
with the pullback along `p ⁻¹' Z → Z` of the restriction of `F'` to `Z` is equivariant: from the
restriction of the structure of `p^* F'` to the pullback of the restricted structure of `F'`,
restricted along `π`. This is the case of `IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm`
for that square. -/
theorem IsHom.restrict_pullbackCompIsoOfComm_hom_app :
    IsHom (((e'.comap π).pullback p hp).restrict (p ⁻¹' Z)
        (fun g ↦ Function.Semiconj.mapsTo_preimage (hp g) (hZ (π g))))
      (((e'.restrict Z hZ).comap π).pullback _ (restrictPreimage_restrictAction_comp_apply hp Z hZ))
      ((Sheaf.pullbackCompIsoOfComm _ (ofHom_subtypeVal_comp p (Set.mapsTo_preimage p Z))).hom.app
        F') :=
  IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm hp e' _ hZ _

/-- The inverse of the identification of `IsHom.restrict_pullbackCompIsoOfComm_hom_app`, from the
pullback along `p ⁻¹' Z → Z` of the restriction of `F'` to `Z` to the restriction to `p ⁻¹' Z`
of `p^* F'`, is equivariant. -/
theorem IsHom.restrict_pullbackCompIsoOfComm_inv_app :
    IsHom (((e'.restrict Z hZ).comap π).pullback _
        (restrictPreimage_restrictAction_comp_apply hp Z hZ))
      (((e'.comap π).pullback p hp).restrict (p ⁻¹' Z)
        (fun g ↦ Function.Semiconj.mapsTo_preimage (hp g) (hZ (π g))))
      ((Sheaf.pullbackCompIsoOfComm _ (ofHom_subtypeVal_comp p (Set.mapsTo_preimage p Z))).inv.app
        F') :=
  IsHom.restrict_pullbackCompIsoOfComm_inv_app_of_comm hp e' _ hZ _


/-- The open-set form of `IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm`: let `V` and `V'`
be opens of `Y` and `Y'` that the actions map into themselves, and let `q : V ⟶ V'` commute with
`p` and the inclusions `V.ofHomVal` and `V'.ofHomVal`, so that `q` is equivariant along `π` for
the restricted actions (`TopologicalSpace.Opens.restrictAction_comp_apply_of_comm`). The
identification `TopCat.Sheaf.pullbackCompIsoOfComm` of this square, from the restriction to `V`
of `p^* F'` to the pullback along `q` of the restriction of `F'` to `V'`, is equivariant: from the
restriction `EquivariantStructure.restrictOpen` of the structure of `p^* F'` to the pullback along
`q` of the restricted structure of `F'`, restricted along `π`. -/
theorem IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app_of_comm {V : Opens Y}
    (hV : ∀ g, Set.MapsTo (ρ g) V V) {V' : Opens Y'} (hV' : ∀ g, Set.MapsTo (ρ' g) V' V')
    {q : TopCat.of V ⟶ TopCat.of V'} (w : V.ofHomVal ≫ p = q ≫ V'.ofHomVal) :
    IsHom (((e'.comap π).pullback p hp).restrictOpen V hV)
      (((e'.restrictOpen V' hV').comap π).pullback q
        (Opens.restrictAction_comp_apply_of_comm hp hV hV' w))
      ((Sheaf.pullbackCompIsoOfComm _ w).hom.app F') := by
  rw [restrictOpen_def, restrictOpen_def]
  exact IsHom.pullbackCompIsoOfComm_hom_app_comap_pullback (e'' := e')
    (Opens.ofHomVal_restrictAction ρ V hV) hp
    (Opens.restrictAction_comp_apply_of_comm hp hV hV' w)
    (Opens.ofHomVal_restrictAction ρ' V' hV') w

/-- The inverse of the identification of
`IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app_of_comm`, from the pullback along `q : V ⟶ V'`
of the restriction of `F'` to the open `V'` to the restriction to the open `V` of `p^* F'`, is
equivariant. -/
theorem IsHom.restrictOpen_pullbackCompIsoOfComm_inv_app_of_comm {V : Opens Y}
    (hV : ∀ g, Set.MapsTo (ρ g) V V) {V' : Opens Y'} (hV' : ∀ g, Set.MapsTo (ρ' g) V' V')
    {q : TopCat.of V ⟶ TopCat.of V'} (w : V.ofHomVal ≫ p = q ≫ V'.ofHomVal) :
    IsHom (((e'.restrictOpen V' hV').comap π).pullback q
        (Opens.restrictAction_comp_apply_of_comm hp hV hV' w))
      (((e'.comap π).pullback p hp).restrictOpen V hV)
      ((Sheaf.pullbackCompIsoOfComm _ w).inv.app F') :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm _ w).app F')
    (IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app_of_comm hp e' hV hV' w)

variable (V : Opens Y') (hV : ∀ g, Set.MapsTo (ρ' g) V V)

/-- The open-set form of `IsHom.restrict_pullbackCompIsoOfComm_hom_app`: let `V` be an open of
`Y'` that the action maps into itself. The identification `TopCat.Sheaf.pullbackCompIsoOfComm`,
for the square `TopologicalSpace.Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp`, of the
restriction to the open `(Opens.map p).obj V` of `p^* F'` with the pullback along
`V.ofHomRestrictPreimage p` of the restriction of `F'` to `V` is equivariant: from the
restriction `EquivariantStructure.restrictOpen` of the structure of `p^* F'` to the pullback of
the restricted structure of `F'`, restricted along `π`. This is the case of
`IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app_of_comm` for that square. -/
theorem IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app :
    IsHom (((e'.comap π).pullback p hp).restrictOpen ((Opens.map p).obj V)
        (fun g ↦ Function.Semiconj.mapsTo_preimage (hp g) (hV (π g))))
      (((e'.restrictOpen V hV).comap π).pullback _
        (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp V hV))
      ((Sheaf.pullbackCompIsoOfComm _
        (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp p V)).hom.app F') :=
  IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app_of_comm hp e' _ hV _

/-- The inverse of the identification of `IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app`, from
the pullback along `V.ofHomRestrictPreimage p` of the restriction of `F'` to the open `V` to the
restriction to the open `(Opens.map p).obj V` of `p^* F'`, is equivariant. -/
theorem IsHom.restrictOpen_pullbackCompIsoOfComm_inv_app :
    IsHom (((e'.restrictOpen V hV).comap π).pullback _
        (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp V hV))
      (((e'.comap π).pullback p hp).restrictOpen ((Opens.map p).obj V)
        (fun g ↦ Function.Semiconj.mapsTo_preimage (hp g) (hV (π g))))
      ((Sheaf.pullbackCompIsoOfComm _
        (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp p V)).inv.app F') :=
  IsHom.restrictOpen_pullbackCompIsoOfComm_inv_app_of_comm hp e' _ hV _

end RestrictPullback

section Twist

open MonoidalCategory

variable {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [CommRing k]
  {F F₁ F₂ : Y.Sheaf (ModuleCat.{u} k)} {e₁ : EquivariantStructure ρ F₁}
  {e₂ : EquivariantStructure ρ F₂} {φ : F₁ ⟶ F₂} {L L₁ L₂ : Type u} [AddCommGroup L] [Module k L]
  [AddCommGroup L₁] [Module k L₁] [AddCommGroup L₂] [Module k L₂]

/-- An equivariant morphism `φ : F₁ ⟶ F₂` induces an equivariant morphism
`Hom(L, F₁) ⟶ Hom(L, F₂)` of the twists by a module `L` with a linear action `σ`. -/
theorem IsHom.twist (hφ : IsHom e₁ e₂ φ) (σ : Representation k G L) :
    IsHom (e₁.twist σ) (e₂.twist σ) ((sheafCompose _ (ihom (ModuleCat.of k L))).map φ) where
  comm g := NatTrans.ext (funext fun ⟨V⟩ ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app, twist_iso, twist_iso,
      twistIso_hom_app, twistIso_hom_app, sheafCompose_map_hom, Functor.whiskerRight_app,
      Functor.whiskerRight_app, ← Functor.map_comp_assoc, hφ.comm_app, Functor.map_comp,
      Category.assoc, Category.assoc, MonoidalClosed.pre_comm_ihom_map])

variable (e : EquivariantStructure ρ F)

/-- For an intertwining map `u` from a representation `σ₁` on `L₁` to a representation `σ₂` on
`L₂`, the morphism `Hom(L₂, F) ⟶ Hom(L₁, F)`, precomposition with `u` on sections, is equivariant
from the twist by `σ₂` to the twist by `σ₁`. -/
theorem isHom_twist_sheafCompose_map_pre_app {σ₁ : Representation k G L₁}
    {σ₂ : Representation k G L₂} (u : Representation.IntertwiningMap σ₁ σ₂) :
    IsHom (e.twist σ₂) (e.twist σ₁)
      ((sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom u.toLinearMap))).app F) where
  comm g := NatTrans.ext (funext fun ⟨V⟩ ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app, twist_iso, twist_iso,
      twistIso_hom_app, twistIso_hom_app, sheafCompose_map_app_hom, Functor.whiskerLeft_app,
      Functor.whiskerLeft_app, ← Category.assoc, MonoidalClosed.pre_comm_ihom_map,
      Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map]
    congr 3
    ext v
    simpa using u.isIntertwining (g := g⁻¹) (v := v))

/-- For a `k`-linear map `u : L₁ →ₗ[k] L₂`, the morphism `Hom(L₂, F) ⟶ Hom(L₁, F)`,
precomposition with `u` on sections, is equivariant from the twist by `L₂` to the twist by `L₁`,
both with the trivial action of `G`. -/
theorem isHom_twist_trivial_sheafCompose_map_pre_app (u : L₁ →ₗ[k] L₂) :
    IsHom (e.twist (Representation.trivial k G L₂)) (e.twist (Representation.trivial k G L₁))
      ((sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom u))).app F) :=
  isHom_twist_sheafCompose_map_pre_app e
    (u.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ ↦ rfl)

/-- Currying `Hom(L₁ ⊗ L₂, F) ≅ Hom(L₂, Hom(L₁, F))`, the component at `F` of
`CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, is equivariant from the twist by `L₁ ⊗ L₂`
with the action `σ₁ ⊗ σ₂` to the twist by `L₂` of the twist by `L₁`. -/
theorem isHom_twist_sheafComposeIhomTensorIso_hom_app (σ₁ : Representation k G L₁)
    (σ₂ : Representation k G L₂) :
    IsHom (e.twist (σ₁.tprod σ₂)) ((e.twist σ₁).twist σ₂)
      ((Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k L₁) (ModuleCat.of k L₂)).hom.app F) where
  comm g := NatTrans.ext (funext fun ⟨V⟩ ↦ by
    have h : ModuleCat.ofHom ((σ₁.tprod σ₂) g⁻¹) =
        ModuleCat.ofHom (σ₁ g⁻¹) ⊗ₘ ModuleCat.ofHom (σ₂ g⁻¹) := by
      ext1
      rw [ModuleCat.hom_tensorHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        Representation.tprod_apply]
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app, twist_iso, twist_iso,
      twistIso_hom_app, twistIso_hom_app, twist_iso, twistIso_hom_app,
      Sheaf.sheafComposeIhomTensorIso_hom_app_hom_app,
      Sheaf.sheafComposeIhomTensorIso_hom_app_hom_app, h, Category.assoc]
    -- the twist by `σ₁.tprod σ₂` is by `ModuleCat.of k (L₁ ⊗[k] L₂)`, which is the monoidal
    -- product `ModuleCat.of k L₁ ⊗ ModuleCat.of k L₂` only after unfolding it, so `rw` does
    -- not see the left sides of the two naturality lemmas
    erw [MonoidalClosed.pre_tensorHom_app_comp_ihomCurry _ (ModuleCat.ofHom (σ₁ g⁻¹))
        (ModuleCat.ofHom (σ₂ g⁻¹)),
      MonoidalClosed.ihom_map_comp_ihomCurry_assoc (ModuleCat.of k L₁) (ModuleCat.of k L₂)]
    rw [Functor.map_comp, Category.assoc]
    simp only [Presheaf.pushforward_obj_obj, sheafCompose_obj_obj, Functor.comp_obj])

/-- For a module `L` with the trivial action and an isomorphism `i : L ≅ k`, the identification
of `Hom(L, F)` with `F` by evaluation at `i⁻¹ 1`, the component at `F` of
`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit i`, is equivariant from the twist of `e` by
`L` to `e`. -/
theorem isHom_twist_trivial_sheafComposeIhomIsoOfIsoUnit_hom_app
    (i : ModuleCat.of k L ≅ 𝟙_ (ModuleCat.{u} k)) :
    IsHom (e.twist (Representation.trivial k G L)) e
      ((Sheaf.sheafComposeIhomIsoOfIsoUnit i).hom.app F) where
  comm g := NatTrans.ext (funext fun ⟨V⟩ ↦ by
    ext φ
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      Sheaf.sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply,
      Sheaf.sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply]
    -- a term: a section of `Hom(L, F)` is a linear map out of `L` only after unfolding, so the
    -- goals that `rw` would produce do not typecheck without it; `σ g⁻¹` is the identity
    refine Eq.trans ?_ (congrArg (fun f ↦ f (i.inv.hom 1))
      (e.twist_iso_hom_app_apply (Representation.trivial k G L) g V φ)).symm
    rfl)

end Twist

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
  simp only [invariantPushforwardι_def] at hψ
  exact Sheaf.fixedPointsMap_unique _ _ ψ hψ

-- not `@[simp]`: `simp` rewrites the type `p_* F₂` of its left side, so `simpNF` rejects it
/-- The inclusion of the invariant sections of `p_* F₂` maps the image of an invariant section `s`
under the induced morphism to the image under `p_* φ` of the inclusion of `s`. -/
theorem invariantPushforwardι_hom_app_invariantPushforwardMap_hom_app (hφ : IsHom e₁ e₂ φ)
    (U : Opens X) (s : (e₁.invariantPushforward p hp).obj.obj (op U)) :
    (e₂.invariantPushforwardι p hp).hom.app (op U)
        ((invariantPushforwardMap p hp φ hφ).hom.app (op U) s) =
      ((Sheaf.pushforward _ p).map φ).hom.app (op U)
        ((e₁.invariantPushforwardι p hp).hom.app (op U) s) := by
  simp only [invariantPushforwardι_def]
  exact Sheaf.fixedPointsι_hom_app_fixedPointsMap_hom_app _ _ U s

/-- Read in `invariantSubmodule`, the image of an invariant section under the induced morphism
is the image under `φ` of the section of `F₁` over `p⁻¹ U`. -/
@[simp]
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply
    (hφ : IsHom e₁ e₂ φ) (U : Opens X) (s : (e₁.invariantPushforward p hp).obj.obj (op U)) :
    (e₂.invariantPushforwardObjEquiv p hp U ((invariantPushforwardMap p hp φ hφ).hom.app (op U) s) :
        F₂.obj.obj (op ((Opens.map p).obj U))) =
      φ.hom.app (op ((Opens.map p).obj U)) (e₁.invariantPushforwardObjEquiv p hp U s) := by
  rw [coe_invariantPushforwardObjEquiv_apply, coe_invariantPushforwardObjEquiv_apply,
    invariantPushforwardι_hom_app_invariantPushforwardMap_hom_app, ← ConcreteCategory.comp_apply,
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom, ConcreteCategory.comp_apply]

/-- An equivariant morphism maps invariant sections of `F₁` over `p⁻¹ U` to invariant sections of
`F₂`. -/
theorem IsHom.apply_mem_invariantSubmodule (hφ : IsHom e₁ e₂ φ) {U : Opens X}
    {s : F₁.obj.obj (op ((Opens.map p).obj U))} (hs : s ∈ e₁.invariantSubmodule p hp U) :
    φ.hom.app (op ((Opens.map p).obj U)) s ∈ e₂.invariantSubmodule p hp U := by
  rw [mem_invariantSubmodule_iff_iso_inv] at hs ⊢
  intro g
  rw [← ConcreteCategory.comp_apply, hφ.comm_inv_app, ConcreteCategory.comp_apply, hs g,
    NatTrans.naturality_apply]

/-- An equivariant morphism commutes with the translates of sections over `p⁻¹ U`. -/
theorem IsHom.translate_hom_app_apply (hφ : IsHom e₁ e₂ φ) (g : G) (U : Opens X)
    (s : F₁.obj.obj (op ((Opens.map p).obj U))) :
    e₂.translate p hp g U (φ.hom.app (op ((Opens.map p).obj U)) s) =
      φ.hom.app (op ((Opens.map p).obj U)) (e₁.translate p hp g U s) := by
  rw [translate_apply, translate_apply, ← NatTrans.naturality_apply, ← ConcreteCategory.comp_apply,
    hφ.comm_app, ConcreteCategory.comp_apply]

/-- For an equivariant morphism `φ` that is injective on the sections over `p⁻¹ U`, a section of
`F₁` over `p⁻¹ U` is invariant exactly when its image under `φ` is. -/
theorem IsHom.hom_app_mem_invariantSubmodule_iff (hφ : IsHom e₁ e₂ φ) {U : Opens X}
    (hinj : Function.Injective (φ.hom.app (op ((Opens.map p).obj U))))
    {s : F₁.obj.obj (op ((Opens.map p).obj U))} :
    φ.hom.app (op ((Opens.map p).obj U)) s ∈ e₂.invariantSubmodule p hp U ↔
      s ∈ e₁.invariantSubmodule p hp U := by
  simp only [mem_invariantSubmodule_iff, hφ.translate_hom_app_apply, hinj.eq_iff]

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
  rw [LinearEquiv.apply_symm_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    LinearEquiv.apply_symm_apply]

/-- An equivariant morphism `φ` that is bijective on the sections over `p⁻¹ U` induces a morphism
of sheaves of invariant sections that is bijective on the sections over `U`. -/
theorem IsHom.bijective_invariantPushforwardMap_hom_app (hφ : IsHom e₁ e₂ φ) (U : Opens X)
    (h : Function.Bijective (φ.hom.app (op ((Opens.map p).obj U)))) :
    Function.Bijective ((invariantPushforwardMap p hp φ hφ).hom.app (op U)) := by
  refine ⟨fun a b hab ↦ ?_, fun t ↦ ?_⟩
  · apply (e₁.invariantPushforwardObjEquiv p hp U).injective
    apply Subtype.ext
    apply h.1
    rw [← coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply p hp hφ,
      ← coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply p hp hφ, hab]
  · obtain ⟨s, hs⟩ := h.2 (e₂.invariantPushforwardObjEquiv p hp U t)
    have hmem : s ∈ e₁.invariantSubmodule p hp U :=
      (hφ.hom_app_mem_invariantSubmodule_iff p hp h.1).1 (hs ▸ Submodule.coe_mem _)
    refine ⟨(e₁.invariantPushforwardObjEquiv p hp U).symm ⟨s, hmem⟩, ?_⟩
    rw [invariantPushforwardMap_hom_app_invariantPushforwardObjEquiv_symm_apply,
      LinearEquiv.symm_apply_eq]
    exact Subtype.ext hs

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

variable {Z : TopCat.{u}} {f : X ⟶ Z} {q : Y ⟶ Z}

/-- The isomorphism `invariantPushforwardPushforwardIso` of `f_* (p_* F)^G` with `(q_* F)^G`, for
`p ≫ f = q`, is natural in equivariant morphisms `φ : F₁ ⟶ F₂`: it takes the pushforward along
`f` of the morphism of invariant sections of `p_* F₁` and `p_* F₂` that `φ` induces to the one of
`q_* F₁` and `q_* F₂`. -/
@[reassoc]
theorem pushforward_map_invariantPushforwardMap_comp_invariantPushforwardPushforwardIso_hom
    (hφ : IsHom e₁ e₂ φ) (hpq : p ≫ f = q) :
    (Sheaf.pushforward _ f).map (invariantPushforwardMap p hp φ hφ) ≫
        (e₂.invariantPushforwardPushforwardIso p hp hpq).hom =
      (e₁.invariantPushforwardPushforwardIso p hp hpq).hom ≫
        invariantPushforwardMap q (hpq ▸ comp_apply_eq_of_apply_eq hp f) φ hφ := by
  rw [← Iso.inv_comp_eq]
  refine invariantPushforwardMap_unique _ _ hφ _ ?_
  rw [Category.assoc, Category.assoc,
    invariantPushforwardPushforwardIso_hom_comp_invariantPushforwardι, ← Functor.map_comp_assoc,
    invariantPushforwardMap_comp_invariantPushforwardι, Functor.map_comp_assoc,
    Sheaf.pushforwardCompIsoOfEq_hom_naturality _ hpq φ,
    ← invariantPushforwardPushforwardIso_hom_comp_invariantPushforwardι_assoc,
    Iso.inv_hom_id_assoc]

end Invariants

end EquivariantStructure

end SymplecticGeometry

end
