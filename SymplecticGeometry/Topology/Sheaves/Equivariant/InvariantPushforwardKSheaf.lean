/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.KSheaf.FixedPoints
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pushforward
import SymplecticGeometry.Topology.Sheaves.KSheaf.OfPresheaf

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
germs of `p_* F` along `K` with the germs of `F` along `p⁻¹(K)`, in its sheaf form
`TopCat.Sheaf.toKPresheafPushforwardIso`, whose source is the K-presheaf of the target of
`EquivariantStructure.pushforwardAction`. The sheaf of invariant sections is by definition the
sheaf of fixed sections of `p_* F` for the endomorphisms `EquivariantStructure.pushforwardAction`,
so the result follows from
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
  naturality in the sheaf of `TopCat.Sheaf.toKPresheafPushforwardIso`
  (`TopCat.Sheaf.toKPresheafFunctorMap_pushforward_map_comp_toKPresheafPushforwardIso_hom`).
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
* `SymplecticGeometry.EquivariantStructure.kPushforwardActionConj` and
  `SymplecticGeometry.EquivariantStructure.toKPresheafInvariantPushforwardIsoConj`: the same
  action and isomorphism carried over by a natural isomorphism `α` from the pushforward of the
  K-presheaf of `F` to another functor `P`, such as a concrete model of the germs of `F`, with
  `EquivariantStructure.coe_toKPresheafInvariantPushforwardIsoConj_hom_app_kGerm_apply`: on the
  germ of an invariant section it is the image under `α` of the germ of that section of `F`.
  `EquivariantStructure.kPushforwardActionConj_app_comp_of_kPushforwardAction_app_comp` reduces
  the computation of the conjugated action on a value of `P` to one of
  `EquivariantStructure.kPushforwardAction`, and
  `EquivariantStructure.coe_mapIso_trans_toKPresheafInvariantPushforwardIsoConj_hom_app_kGerm_apply`
  describes on germs the isomorphism preceded by the K-presheaf of a sheaf isomorphism to the
  sheaf of invariant sections.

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
the identification `TopCat.Sheaf.toKPresheafPushforwardIso`. -/
noncomputable def kPushforwardAction (g : G) :
    (KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj) ⟶
      (KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj) :=
  (Sheaf.toKPresheafPushforwardIso p hpp F).inv ≫
    Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g) ≫
      (Sheaf.toKPresheafPushforwardIso p hpp F).hom

theorem kPushforwardAction_def (g : G) :
    e.kPushforwardAction p hp hpp g =
      (Sheaf.toKPresheafPushforwardIso p hpp F).inv ≫
        Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g) ≫
          (Sheaf.toKPresheafPushforwardIso p hpp F).hom :=
  (rfl)

/-- Read through `TopCat.Sheaf.toKPresheafPushforwardIso`, the action of `g` on the germs of
`p_* F` is `EquivariantStructure.kPushforwardAction`. -/
@[reassoc]
theorem toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom (g : G) :
    Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g) ≫
        (Sheaf.toKPresheafPushforwardIso p hpp F).hom =
      (Sheaf.toKPresheafPushforwardIso p hpp F).hom ≫ e.kPushforwardAction p hp hpp g := by
  rw [kPushforwardAction_def, Iso.hom_inv_id_assoc]

/-- The unit of `G` acts on the germs along preimages of compact sets as the identity. -/
@[simp]
theorem kPushforwardAction_one : e.kPushforwardAction p hp hpp 1 = 𝟙 _ := by
  rw [← cancel_epi (Sheaf.toKPresheafPushforwardIso p hpp F).hom,
    ← toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom, pushforwardAction_one,
    Presheaf.toKPresheafFunctorMap_id, Category.comp_id, Category.id_comp]

/-- The action on germs along preimages of compact sets is a left action: `g * h` acts as `h`
followed by `g`. -/
theorem kPushforwardAction_mul (g h : G) :
    e.kPushforwardAction p hp hpp (g * h) =
      e.kPushforwardAction p hp hpp h ≫ e.kPushforwardAction p hp hpp g := by
  rw [← cancel_epi (Sheaf.toKPresheafPushforwardIso p hpp F).hom,
    ← toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom, pushforwardAction_mul,
    Presheaf.toKPresheafFunctorMap_comp, Category.assoc,
    toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom,
    toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom_assoc]

theorem toKPresheafPushforwardIso_hom_app_toKPresheafFunctorMap_app_apply (g : G)
    (K : Compacts X) (x : (Presheaf.toKPresheaf ((Sheaf.pushforward _ p).obj F).obj).obj (op K)) :
    (Sheaf.toKPresheafPushforwardIso p hpp F).hom.app (op K)
        ((Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g)).app (op K) x) =
      (e.kPushforwardAction p hp hpp g).app (op K)
        ((Sheaf.toKPresheafPushforwardIso p hpp F).hom.app (op K) x) :=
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
      (Sheaf.toKPresheafPushforwardIso p hpp F).hom.app (op K)
          (Presheaf.kGerm ((Sheaf.pushforward _ p).obj F).obj K U hU t) =
        Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
          (Set.preimage_mono hU) t :=
    ConcreteCategory.congr_hom
      (Sheaf.kGerm_toKPresheafPushforwardIso_hom_app p hpp F K U hU) t
  rw [← h, ← h, ← toKPresheafPushforwardIso_hom_app_toKPresheafFunctorMap_app_apply,
    Presheaf.toKPresheafFunctorMap_app]
  congr 1
  refine (Presheaf.kGerm_toKPresheafFunctorMapApp_apply _ K U hU _).trans ?_
  congr 1
  have hs := e.pushforwardObjObjIso_hom_pushforwardAction_app_apply p hp g U s
  simp only [Sheaf.pushforwardObjObjIso_hom_def] at hs
  exact hs

/-- `EquivariantStructure.kPushforwardAction_app_kGerm_apply` as an equality of morphisms: on the
germs along `p⁻¹(K)` of the sections over `p⁻¹(U)`, the action of `g` is the translate by `g`
(`EquivariantStructure.translate_def`). -/
@[reassoc]
theorem kGerm_kPushforwardAction_app (g : G) (K : Compacts X) (U : Opens X)
    (hU : (K : Set X) ⊆ U) :
    Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
        (Set.preimage_mono hU) ≫ (e.kPushforwardAction p hp hpp g).app (op K) =
      (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) ≫
          (e.iso g).hom.app (op ((Opens.map p).obj U))) ≫
        Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
          (Set.preimage_mono hU) := by
  ext s
  exact (e.kPushforwardAction_app_kGerm_apply p hp hpp g K U hU s).trans
    (congrArg _ (e.translate_apply p hp g U s))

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
  rw [← cancel_epi (Sheaf.toKPresheafPushforwardIso p hpp F₁).hom,
    ← toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom_assoc,
    ← Sheaf.toKPresheafFunctorMap_pushforward_map_comp_toKPresheafPushforwardIso_hom,
    ← Sheaf.toKPresheafFunctorMap_pushforward_map_comp_toKPresheafPushforwardIso_hom_assoc,
    ← toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom,
    ← Presheaf.toKPresheafFunctorMap_comp_assoc, ← Presheaf.toKPresheafFunctorMap_comp_assoc,
    hφ.pushforwardAction_comp]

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
the germs of `F` along their preimages that every `g` fixes: the restriction of
`TopCat.Sheaf.toKPresheafPushforwardIso`. -/
noncomputable def kFixedPointsFunctorPushforwardIso :
    Sheaf.kFixedPointsFunctor ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) ≅
      e.kInvariantFunctor p hp hpp :=
  Functor.fixedSubfunctorIso (Sheaf.toKPresheafPushforwardIso p hpp F)
    (e.toKPresheafFunctorMap_comp_toKPresheafPushforwardIso_hom p hp hpp)

@[simp]
theorem coe_kFixedPointsFunctorPushforwardIso_hom_app_apply (K : Compacts X)
    (x : (Sheaf.kFixedPointsFunctor ((Sheaf.pushforward _ p).obj F)
      (e.pushforwardAction p hp)).obj (op K)) :
    (((e.kFixedPointsFunctorPushforwardIso p hp hpp).hom.app (op K)).hom x).val =
      (Sheaf.toKPresheafPushforwardIso p hpp F).hom.app (op K) x.val :=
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
    (Sheaf.kGerm_toKPresheafPushforwardIso_hom_app p hpp F K U hU)
    ((Sheaf.fixedPointsι ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp)).hom.app
      (op U) s)
  rw [Sheaf.pushforwardObjObjIso_hom_def]
  -- The categories are given by hand: `rw` and `simp` do not see through the `KPresheaf`
  -- type synonym to match the composite here.
  refine (congrArg Subtype.val (NatTrans.comp_app_apply (C := (Compacts X)ᵒᵖ)
    (D := ModuleCat.{u} k) _ _ (op K) _)).trans ?_
  refine (e.coe_kFixedPointsFunctorPushforwardIso_hom_app_apply p hp hpp K _).trans ?_
  refine (congrArg (fun z ↦ (Sheaf.toKPresheafPushforwardIso p hpp F).hom.app (op K) z)
    h1).trans ?_
  have hι : e.invariantPushforwardι p hp = Sheaf.fixedPointsι _ _ :=
    (e.invariantPushforwardι_def p hp).trans (Category.id_comp _)
  rw [hι]
  exact h2

section Conj

variable {P : (Compacts X)ᵒᵖ ⥤ ModuleCat.{u} k}
  (α : (KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj) ≅ P)

/-- The action of `g` on the germs of `F` along the preimages `p⁻¹(K)` of compact sets, carried
over by `α` to a functor `P` isomorphic to the pushforward of the K-presheaf of `F`: the
conjugate `α⁻¹ ≫ kPushforwardAction g ≫ α` of `EquivariantStructure.kPushforwardAction`. -/
noncomputable def kPushforwardActionConj (g : G) : P ⟶ P :=
  α.inv ≫ e.kPushforwardAction p hp hpp g ≫ α.hom

theorem kPushforwardActionConj_def (g : G) :
    e.kPushforwardActionConj p hp hpp α g = α.inv ≫ e.kPushforwardAction p hp hpp g ≫ α.hom :=
  (rfl)

/-- The unit of `G` acts on `P` as the identity. -/
@[simp]
theorem kPushforwardActionConj_one : e.kPushforwardActionConj p hp hpp α 1 = 𝟙 P := by
  simp [kPushforwardActionConj_def]

/-- The action on `P` is a left action: `g * h` acts as `h` followed by `g`. -/
theorem kPushforwardActionConj_mul (g h : G) :
    e.kPushforwardActionConj p hp hpp α (g * h) =
      e.kPushforwardActionConj p hp hpp α h ≫ e.kPushforwardActionConj p hp hpp α g := by
  simp [kPushforwardActionConj_def, kPushforwardAction_mul]

/-- To compute the action `EquivariantStructure.kPushforwardActionConj` of `g` on a value of `P`
followed by a map `h`, it suffices to compute the action `EquivariantStructure.kPushforwardAction`
of `g` followed by `α` and `h`: if `kPushforwardAction g ≫ α ≫ h = α ≫ f` at `K`, then
`kPushforwardActionConj g ≫ h = f` at `K`. -/
theorem kPushforwardActionConj_app_comp_of_kPushforwardAction_app_comp (g : G)
    (K : (Compacts X)ᵒᵖ) {Z : ModuleCat.{u} k} {h f : P.obj K ⟶ Z}
    (hK : (e.kPushforwardAction p hp hpp g).app K ≫ α.hom.app K ≫ h = α.hom.app K ≫ f) :
    (e.kPushforwardActionConj p hp hpp α g).app K ≫ h = f := by
  rw [kPushforwardActionConj_def, NatTrans.comp_app, NatTrans.comp_app, Category.assoc,
    Category.assoc, hK, Iso.inv_hom_id_app_assoc]

variable {α} in
/-- For finite `G`, the K-presheaf of the sheaf of invariant sections is naturally isomorphic to
the subfunctor of `P` of the elements that every `φ' g` fixes, for endomorphisms `φ' g` of `P`
equal to `EquivariantStructure.kPushforwardActionConj`:
`EquivariantStructure.toKPresheafInvariantPushforwardIso` followed by the restriction of `α` to
fixed elements. -/
noncomputable def toKPresheafInvariantPushforwardIsoConj [Finite G] {φ' : G → (P ⟶ P)}
    (hφ' : ∀ g, φ' g = e.kPushforwardActionConj p hp hpp α g) :
    Presheaf.toKPresheaf (e.invariantPushforward p hp).obj ≅ P.fixedSubfunctor φ' :=
  e.toKPresheafInvariantPushforwardIso p hp hpp ≪≫
    Functor.fixedSubfunctorIsoConj α fun g ↦
      (hφ' g).trans (e.kPushforwardActionConj_def p hp hpp α g)

variable {α} in
theorem toKPresheafInvariantPushforwardIsoConj_def [Finite G] {φ' : G → (P ⟶ P)}
    (hφ' : ∀ g, φ' g = e.kPushforwardActionConj p hp hpp α g) :
    e.toKPresheafInvariantPushforwardIsoConj p hp hpp hφ' =
      e.toKPresheafInvariantPushforwardIso p hp hpp ≪≫
        Functor.fixedSubfunctorIsoConj α fun g ↦
          (hφ' g).trans (e.kPushforwardActionConj_def p hp hpp α g) :=
  (rfl)

variable {α} in
/-- `EquivariantStructure.toKPresheafInvariantPushforwardIsoConj` sends the germ along `K` of an
invariant section `s` over an open neighbourhood `U` of `K` to the image under `α` of the germ
along `p⁻¹(K)` of the section of `F` over `p⁻¹(U)` that `s` is. -/
theorem coe_toKPresheafInvariantPushforwardIsoConj_hom_app_kGerm_apply [Finite G]
    {φ' : G → (P ⟶ P)} (hφ' : ∀ g, φ' g = e.kPushforwardActionConj p hp hpp α g)
    (K : Compacts X) (U : Opens X) (hU : (K : Set X) ⊆ U)
    (s : (e.invariantPushforward p hp).obj.obj (op U)) :
    ((e.toKPresheafInvariantPushforwardIsoConj p hp hpp hφ').hom.app (op K)
        (Presheaf.kGerm (e.invariantPushforward p hp).obj K U hU s)).val =
      α.hom.app (op K)
        (Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
          (Set.preimage_mono hU)
          ((Sheaf.pushforwardObjObjIso p F U).hom
            ((e.invariantPushforwardι p hp).hom.app (op U) s))) := by
  rw [toKPresheafInvariantPushforwardIsoConj_def, Iso.trans_hom]
  refine (congrArg Subtype.val (NatTrans.comp_app_apply (C := (Compacts X)ᵒᵖ)
    (D := ModuleCat.{u} k) _ _ (op K) _)).trans ?_
  refine (Functor.coe_fixedSubfunctorIsoConj_hom_app_apply _ _ _).trans ?_
  exact congrArg (α.hom.app (op K))
    (e.coe_toKPresheafInvariantPushforwardIso_hom_app_kGerm_apply p hp hpp K U hU s)

variable {α} in
/-- For a sheaf `F'` on `X` isomorphic through `β` to the sheaf of invariant sections, the
K-presheaf of `β` followed by `EquivariantStructure.toKPresheafInvariantPushforwardIsoConj` sends
the germ along `K` of a section `s` of `F'` over an open neighbourhood `U` of `K` to the image
under `α` of the germ along `p⁻¹(K)` of the section of `F` over `p⁻¹(U)` that `β s` is. -/
theorem coe_mapIso_trans_toKPresheafInvariantPushforwardIsoConj_hom_app_kGerm_apply
    [Finite G] {F' : X.Sheaf (ModuleCat.{u} k)} (β : F' ≅ e.invariantPushforward p hp)
    {φ' : G → (P ⟶ P)} (hφ' : ∀ g, φ' g = e.kPushforwardActionConj p hp hpp α g)
    (K : Compacts X) (U : Opens X) (hU : (K : Set X) ⊆ U) (s : F'.obj.obj (op U)) :
    ((Presheaf.toKPresheafFunctor.mapIso ((sheafToPresheaf _ _).mapIso β) ≪≫
        e.toKPresheafInvariantPushforwardIsoConj p hp hpp hφ').hom.app (op K)
        (Presheaf.kGerm F'.obj K U hU s)).val =
      α.hom.app (op K)
        (Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
          (Set.preimage_mono hU)
          ((Sheaf.pushforwardObjObjIso p F U).hom
            ((e.invariantPushforwardι p hp).hom.app (op U) (β.hom.hom.app (op U) s)))) := by
  rw [Iso.trans_hom]
  refine (congrArg Subtype.val (NatTrans.comp_app_apply (C := (Compacts X)ᵒᵖ)
    (D := ModuleCat.{u} k) _ _ (op K) _)).trans ?_
  -- `erw`: the K-presheaf map is applied to a germ of `F'`, which is a germ of the presheaf of
  -- `F'` only after unfolding `sheafToPresheaf`
  erw [Presheaf.kGerm_toKPresheafFunctorMapApp_apply]
  exact e.coe_toKPresheafInvariantPushforwardIsoConj_hom_app_kGerm_apply p hp hpp hφ' K U hU _

end Conj

end EquivariantStructure

end SymplecticGeometry

end
