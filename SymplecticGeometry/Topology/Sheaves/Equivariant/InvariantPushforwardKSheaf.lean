/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.KSheaf.FixedPoints
public import TauCeti.Topology.Sheaves.KSheaf.Pushforward

/-!
# The K-sheaf of the sheaf of invariant sections

Let a monoid `G` act on a space `Y` through `ρ`, let `F` be a `G`-equivariant sheaf of `k`-modules
on `Y`, and let `p : Y ⟶ X` be a proper map with `p ∘ ρ g = p` for every `g`. For a compact set
`K ⊆ X`, the preimage `p⁻¹(K)` is compact (`TopologicalSpace.Compacts.properPreimage`), and `G`
acts on the germs of `F` along `p⁻¹(K)`: the germ of a section `s` of `F` over `p⁻¹(U)` goes to
the germ of its translate by `g` (`EquivariantStructure.translate`). This file shows that, when
`G` is finite, the germs along `K` of the sheaf of invariant sections
`EquivariantStructure.invariantPushforward` are, naturally in `K`, the germs of `F` along `p⁻¹(K)`
that every `g` fixes.

The action on germs along `p⁻¹(K)` is the action of `G` on the germs of `p_* F` along `K`,
carried over by Tau Ceti's identification `TopCat.Presheaf.toKPresheafPushforwardIso` of the
germs of `p_* F` along `K` with the germs of `F` along `p⁻¹(K)`. The sheaf of invariant sections
is by definition the sheaf of fixed sections of `p_* F` for the endomorphisms
`EquivariantStructure.pushforwardAction`, so the result follows from
`TopCat.Sheaf.toKPresheafFixedPointsIso`, which needs a finite family of endomorphisms.

On locally compact Hausdorff spaces the K-presheaf of a sheaf is its K-sheaf
`(TopCat.sheafEquivKSheaf _ X).functor.obj` (Tau Ceti's `TopCat.sheafEquivKSheaf_functor_obj_obj`),
and the pushforward of K-presheaves along `p` is that of K-sheaves, which
`TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso` compares with the pushforward of sheaves. So
the result computes the value at `K` of the K-sheaf of the invariant sections as the invariant
part of the value at `p⁻¹(K)` of the K-sheaf of `F`.

## Main declarations

* `SymplecticGeometry.EquivariantStructure.kPushforwardAction`: the action of `g` on the germs of
  `F` along the preimages of compact sets, as an endomorphism of the pushforward of the
  K-presheaf of `F`; on germs it is the translate by `g`
  (`EquivariantStructure.kPushforwardAction_app_kGerm_apply`).
* `SymplecticGeometry.EquivariantStructure.IsHom.kPushforwardAction_comp`: the map that an
  equivariant morphism `φ : F₁ ⟶ F₂` induces on these germs intertwines the two actions. It
  follows from `EquivariantStructure.IsHom.pushforwardAction_comp` on `p_* F₁ ⟶ p_* F₂` and the
  naturality in the presheaf of `TopCat.Presheaf.toKPresheafPushforwardIso`, which is Tau Ceti's
  `TopCat.Presheaf.pushforwardToKPresheafFunctorIso`.
* `SymplecticGeometry.EquivariantStructure.kInvariantFunctor`: the germs along `p⁻¹(K)` that
  every `g` fixes, as a functor of `K`; it is the general construction
  `CategoryTheory.Functor.fixedSubfunctor` for the pushforward of the K-presheaf of `F` and the
  endomorphisms `EquivariantStructure.kPushforwardAction`.
* `SymplecticGeometry.EquivariantStructure.toKPresheafInvariantPushforwardIso`: for finite `G`,
  the natural isomorphism from the K-presheaf of the sheaf of invariant sections to
  `EquivariantStructure.kInvariantFunctor`, and
  `EquivariantStructure.coe_toKPresheafInvariantPushforwardIso_hom_app_kGerm_apply`: it sends the
  germ along `K` of an invariant section over `U` to the germ along `p⁻¹(K)` of that section of
  `F` over `p⁻¹(U)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A (sheaves and K-sheaves, equivariant
  sheaves).
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Monoid G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ X)
  (hp : ∀ g y, p (ρ g y) = p y) (hpp : IsProperMap p)

/-- The action of `g` on the germs of `F` along the preimages `p⁻¹(K)` of compact sets
`K ⊆ X`, as an endomorphism of the pushforward along `p` of the K-presheaf of `F`: the action
`EquivariantStructure.pushforwardAction` of `g` on the germs of `p_* F` along `K`, read through
Tau Ceti's identification `TopCat.Presheaf.toKPresheafPushforwardIso`. -/
noncomputable def kPushforwardAction (g : G) :
    (KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj) ⟶
      (KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj) :=
  (Presheaf.toKPresheafPushforwardIso p hpp F.obj).inv ≫
    Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g) ≫
      (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom

theorem kPushforwardAction_def (g : G) :
    e.kPushforwardAction p hp hpp g =
      (Presheaf.toKPresheafPushforwardIso p hpp F.obj).inv ≫
        Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g) ≫
          (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom :=
  (rfl)

/-- Read through `TopCat.Presheaf.toKPresheafPushforwardIso`, the action of `g` on the germs of
`p_* F` is `EquivariantStructure.kPushforwardAction`. -/
@[reassoc]
theorem toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom (g : G) :
    Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g) ≫
        (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom =
      (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom ≫ e.kPushforwardAction p hp hpp g := by
  rw [kPushforwardAction_def]
  exact (Iso.hom_inv_id_assoc _ _).symm

/-- The unit of `G` acts on the germs along preimages of compact sets as the identity. -/
@[simp]
theorem kPushforwardAction_one : e.kPushforwardAction p hp hpp 1 = 𝟙 _ := by
  have h : Presheaf.toKPresheafFunctorMap (𝟙 ((Sheaf.pushforward _ p).obj F).obj) = 𝟙 _ :=
    Presheaf.toKPresheafFunctor.map_id _
  rw [← cancel_epi (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom,
    ← toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom, pushforwardAction_one,
    Category.comp_id]
  -- the source of `toKPresheafFunctorMap` here is only defeq to the one in `h`, so `rw [h]` fails
  exact (congrArg (· ≫ (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom) h).trans
    (Category.id_comp _)

/-- The action on germs along preimages of compact sets is a left action: `g * h` acts as `h`
followed by `g`. -/
theorem kPushforwardAction_mul (g h : G) :
    e.kPushforwardAction p hp hpp (g * h) =
      e.kPushforwardAction p hp hpp h ≫ e.kPushforwardAction p hp hpp g := by
  have hc : Presheaf.toKPresheafFunctorMap
      (e.pushforwardAction p hp h ≫ e.pushforwardAction p hp g) =
        Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp h) ≫
          Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g) :=
    Presheaf.toKPresheafFunctor.map_comp _ _
  have hm := e.toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom p hp hpp
  rw [← cancel_epi (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom, ← hm,
    pushforwardAction_mul]
  -- the sources of the morphisms are only defeq to each other, which defeats `rw`
  calc _ = Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp h) ≫
          Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g) ≫
            (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom :=
        (congrArg (· ≫ (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom) hc).trans
          (Category.assoc _ _ _)
    _ = (Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp h) ≫
          (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom) ≫
            e.kPushforwardAction p hp hpp g :=
        (congrArg (Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp h) ≫ ·) (hm g)).trans
          (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ e.kPushforwardAction p hp hpp g) (hm h)).trans (Category.assoc _ _ _)

theorem toKPresheafPushforwardIso_hom_app_toKPresheafFunctorMap_app_apply (g : G)
    (K : Compacts X) (x : (Presheaf.toKPresheaf ((Sheaf.pushforward _ p).obj F).obj).obj (op K)) :
    (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K)
        ((Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g)).app (op K) x) =
      (e.kPushforwardAction p hp hpp g).app (op K)
        ((Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K) x) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (e.toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom p hp hpp g)
      (op K)) x

/-- The action of `g` sends the germ along `p⁻¹(K)` of a section `s` of `F` over `p⁻¹(U)`, for
an open neighbourhood `U` of `K`, to the germ along `p⁻¹(K)` of the translate of `s` by `g`. -/
theorem kPushforwardAction_app_kGerm_apply (g : G) (K : Compacts X) (U : Opens X)
    (hU : (K : Set X) ⊆ U) (s : F.obj.obj (op ((Opens.map p).obj U))) :
    (e.kPushforwardAction p hp hpp g).app (op K)
        (Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
          (Set.preimage_mono hU) s) =
      Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
        (Set.preimage_mono hU) (e.translate p hp g U s) := by
  have h (t : F.obj.obj (op ((Opens.map p).obj U))) :
      (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K)
          (Presheaf.kGerm ((Sheaf.pushforward _ p).obj F).obj K U hU t) =
        Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
          (Set.preimage_mono hU) t :=
    ConcreteCategory.congr_hom
      (Presheaf.kGerm_toKPresheafPushforwardIso_hom_app p hpp F.obj K U hU) t
  rw [← h, ← h, ← toKPresheafPushforwardIso_hom_app_toKPresheafFunctorMap_app_apply,
    Presheaf.toKPresheafFunctorMap_app]
  congr 1
  refine (Presheaf.kGerm_toKPresheafFunctorMapApp_apply _ K U hU _).trans ?_
  congr 1
  have hs := e.pushforwardObjObjIso_hom_pushforwardAction_app_apply p hp g U s
  simp only [Sheaf.pushforwardObjObjIso_hom_def] at hs
  exact hs

section IsHom

variable {F₁ F₂ : Y.Sheaf (ModuleCat.{u} k)} {e₁ : EquivariantStructure ρ F₁}
  {e₂ : EquivariantStructure ρ F₂} {φ : F₁ ⟶ F₂}

/-- The map that an equivariant morphism `φ : F₁ ⟶ F₂` induces on the germs along the preimages
`p⁻¹(K)` of compact sets intertwines the actions `EquivariantStructure.kPushforwardAction` of `g`
on the two sides. -/
@[reassoc]
theorem IsHom.kPushforwardAction_comp (hφ : IsHom e₁ e₂ φ) (g : G) :
    e₁.kPushforwardAction p hp hpp g ≫
        (KPresheaf.pushforward p hpp).map (Presheaf.toKPresheafFunctorMap φ.hom) =
      (KPresheaf.pushforward p hpp).map (Presheaf.toKPresheafFunctorMap φ.hom) ≫
        e₂.kPushforwardAction p hp hpp g := by
  -- the map induced by `φ` read through Tau Ceti's `toKPresheafPushforwardIso`, by its
  -- naturality in the presheaf
  have hn : (KPresheaf.pushforward p hpp).map (Presheaf.toKPresheafFunctorMap φ.hom) =
      (Presheaf.toKPresheafPushforwardIso p hpp F₁.obj).inv ≫
        Presheaf.toKPresheafFunctorMap ((Sheaf.pushforward _ p).map φ).hom ≫
          (Presheaf.toKPresheafPushforwardIso p hpp F₂.obj).hom := by
    have h :=
      (Presheaf.pushforwardToKPresheafFunctorIso (C := ModuleCat.{u} k) p hpp).hom.naturality φ.hom
    rw [Presheaf.pushforwardToKPresheafFunctorIso_hom_app,
      Presheaf.pushforwardToKPresheafFunctorIso_hom_app] at h
    -- `h` is stated with `Functor.comp` and `toKPresheafFunctor.map`, which unfold to the
    -- morphisms here
    exact (Iso.eq_inv_comp _).2 h.symm
  have hc : Presheaf.toKPresheafFunctorMap (e₁.pushforwardAction p hp g) ≫
        Presheaf.toKPresheafFunctorMap ((Sheaf.pushforward _ p).map φ).hom =
      Presheaf.toKPresheafFunctorMap ((Sheaf.pushforward _ p).map φ).hom ≫
        Presheaf.toKPresheafFunctorMap (e₂.pushforwardAction p hp g) :=
    (Presheaf.toKPresheafFunctor.map_comp _ _).symm.trans
      ((congrArg Presheaf.toKPresheafFunctor.map (hφ.pushforwardAction_comp p hp g)).trans
        (Presheaf.toKPresheafFunctor.map_comp _ _))
  rw [kPushforwardAction_def, kPushforwardAction_def, hn]
  -- the sources of the morphisms are only defeq to each other, which defeats `simp` and `rw`
  refine (Category.assoc _ _ _).trans
    ((congrArg ((Presheaf.toKPresheafPushforwardIso p hpp F₁.obj).inv ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)
  calc _ = Presheaf.toKPresheafFunctorMap (e₁.pushforwardAction p hp g) ≫
          Presheaf.toKPresheafFunctorMap ((Sheaf.pushforward _ p).map φ).hom ≫
            (Presheaf.toKPresheafPushforwardIso p hpp F₂.obj).hom :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))
    _ = Presheaf.toKPresheafFunctorMap ((Sheaf.pushforward _ p).map φ).hom ≫
          Presheaf.toKPresheafFunctorMap (e₂.pushforwardAction p hp g) ≫
            (Presheaf.toKPresheafPushforwardIso p hpp F₂.obj).hom :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (Presheaf.toKPresheafPushforwardIso p hpp F₂.obj).hom) hc).trans
            (Category.assoc _ _ _))
    _ = _ := (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).symm.trans (Category.assoc _ _ _).symm

/-- On the germs along `p⁻¹(K)` for a single compact `K`, the map that an equivariant morphism
`φ` induces sends the image of a germ `x` under the action of `g` to the image under the action
of `g` of the image of `x`. -/
theorem IsHom.pushforward_map_app_kPushforwardAction_app_apply (hφ : IsHom e₁ e₂ φ) (g : G)
    (K : Compacts X)
    (x : ((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F₁.obj)).obj (op K)) :
    ((KPresheaf.pushforward p hpp).map (Presheaf.toKPresheafFunctorMap φ.hom)).app (op K)
        ((e₁.kPushforwardAction p hp hpp g).app (op K) x) =
      (e₂.kPushforwardAction p hp hpp g).app (op K)
        (((KPresheaf.pushforward p hpp).map (Presheaf.toKPresheafFunctorMap φ.hom)).app (op K)
          x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (hφ.kPushforwardAction_comp p hp hpp g) (op K)) x

end IsHom

variable {e} in
/-- The germ along `p⁻¹(K)` of a section `s` of `F` over `p⁻¹(U)` that every `g` fixes, for an
open neighbourhood `U` of `K`, is a germ that every `g` fixes. -/
theorem kGerm_mem_fixedSubmodule (K : Compacts X) (U : Opens X) (hU : (K : Set X) ⊆ U)
    {s : F.obj.obj (op ((Opens.map p).obj U))} (hs : ∀ g, e.translate p hp g U s = s) :
    Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
        (Set.preimage_mono hU) s ∈
      ((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).fixedSubmodule
        (e.kPushforwardAction p hp hpp) (op K) := by
  rw [Functor.mem_fixedSubmodule_iff]
  intro g
  rw [e.kPushforwardAction_app_kGerm_apply p hp hpp g K U hU s, hs g]

/-- The germs of `F` along the preimages `p⁻¹(K)` that every `g` fixes, as a functor of the
compact set `K ⊆ X`: the subfunctor of the pushforward of the K-presheaf of `F` of the elements
that every `EquivariantStructure.kPushforwardAction p hp hpp g` fixes. -/
noncomputable abbrev kInvariantFunctor : (Compacts X)ᵒᵖ ⥤ ModuleCat.{u} k :=
  ((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).fixedSubfunctor
    (e.kPushforwardAction p hp hpp)

/-- The germs of `p_* F` along compact sets that the action of every `g` fixes are, naturally,
the germs of `F` along their preimages that every `g` fixes: the restriction of Tau Ceti's
`TopCat.Presheaf.toKPresheafPushforwardIso`. -/
noncomputable def kFixedPointsFunctorPushforwardIso :
    Sheaf.kFixedPointsFunctor ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) ≅
      e.kInvariantFunctor p hp hpp :=
  Functor.fixedSubfunctorIso (Presheaf.toKPresheafPushforwardIso p hpp F.obj)
    (e.toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom p hp hpp)

@[simp]
theorem coe_kFixedPointsFunctorPushforwardIso_hom_app_apply (K : Compacts X)
    (x : (Sheaf.kFixedPointsFunctor ((Sheaf.pushforward _ p).obj F)
      (e.pushforwardAction p hp)).obj (op K)) :
    (((e.kFixedPointsFunctorPushforwardIso p hp hpp).hom.app (op K)).hom x).val =
      (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K) x.val :=
  Functor.coe_fixedSubfunctorIso_hom_app_apply _ _ x

/-- **The germs of invariant sections are the invariant germs.** For a finite monoid `G` acting
on `Y`, a `G`-equivariant sheaf of modules `F` on `Y` and a proper map `p : Y ⟶ X` with
`p ∘ ρ g = p`, the value on each compact set `K ⊆ X` of the K-presheaf of the sheaf of invariant
sections `EquivariantStructure.invariantPushforward` is, naturally in `K`, the submodule of the
germs of `F` along `p⁻¹(K)` that every `g` fixes. On locally compact Hausdorff spaces, these are
the value at `K` of the K-sheaf of the invariant sections and the invariant part of the value at
`p⁻¹(K)` of the K-sheaf of `F` (`TopCat.sheafEquivKSheaf_functor_obj_obj`). -/
noncomputable def toKPresheafInvariantPushforwardIso [Finite G] :
    Presheaf.toKPresheaf (e.invariantPushforward p hp).obj ≅ e.kInvariantFunctor p hp hpp :=
  Sheaf.toKPresheafFixedPointsIso _ _ ≪≫
      e.kFixedPointsFunctorPushforwardIso p hp hpp

/-- `EquivariantStructure.toKPresheafInvariantPushforwardIso` sends the germ along `K` of an
invariant section `s` over an open neighbourhood `U` of `K` to the germ along `p⁻¹(K)` of the
section of `F` over `p⁻¹(U)` that `s` is. -/
theorem coe_toKPresheafInvariantPushforwardIso_hom_app_kGerm_apply [Finite G] (K : Compacts X)
    (U : Opens X) (hU : (K : Set X) ⊆ U) (s : (e.invariantPushforward p hp).obj.obj (op U)) :
    ((e.toKPresheafInvariantPushforwardIso p hp hpp).hom.app (op K)
        (Presheaf.kGerm (e.invariantPushforward p hp).obj K U hU s) :
          ((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).fixedSubmodule
            (e.kPushforwardAction p hp hpp) (op K)).val =
      Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
        (Set.preimage_mono hU)
        ((Sheaf.pushforwardObjObjIso p F U).hom
          ((e.invariantPushforwardι p hp).hom.app (op U) s)) := by
  have h1 := Sheaf.coe_toKPresheafFixedPointsIso_hom_app_kGerm_apply
    ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) K U hU s
  have h2 := ConcreteCategory.congr_hom
    (Presheaf.kGerm_toKPresheafPushforwardIso_hom_app p hpp F.obj K U hU)
    ((Sheaf.fixedPointsι ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp)).hom.app
      (op U) s)
  rw [Sheaf.pushforwardObjObjIso_hom_def]
  -- The categories are given by hand: `rw` and `simp` do not see through the `KPresheaf`
  -- type synonym to match the composite here.
  refine (congrArg Subtype.val (NatTrans.comp_app_apply (C := (Compacts X)ᵒᵖ)
    (D := ModuleCat.{u} k) _ _ (op K) _)).trans ?_
  refine (e.coe_kFixedPointsFunctorPushforwardIso_hom_app_apply p hp hpp K _).trans ?_
  refine (congrArg (fun z ↦ (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K) z)
    h1).trans ?_
  have hι : e.invariantPushforwardι p hp = Sheaf.fixedPointsι _ _ :=
    (e.invariantPushforwardι_def p hp).trans (Category.id_comp _)
  rw [hι]
  exact h2

end EquivariantStructure

end SymplecticGeometry

end
