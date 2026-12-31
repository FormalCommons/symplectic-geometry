/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Basic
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
* `SymplecticGeometry.EquivariantStructure.kInvariantSubmodule`: the germs along `p⁻¹(K)` that
  every `g` fixes; as a functor of `K`, `EquivariantStructure.kInvariantFunctor`.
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

/-- The germs of `F` along `p⁻¹(K)` that every `g` fixes, as a submodule of the value at `K` of
the pushforward of the K-presheaf of `F`, which is the value at `p⁻¹(K)` of the K-presheaf of
`F`. -/
noncomputable def kInvariantSubmodule (K : Compacts X) :
    _root_.Submodule k
      (((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).obj (op K)) :=
  ⨅ g, LinearMap.eqLocus ((e.kPushforwardAction p hp hpp g).app (op K)).hom LinearMap.id

variable {e p hp hpp} in
theorem mem_kInvariantSubmodule_iff {K : Compacts X}
    {x : ((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).obj (op K)} :
    x ∈ e.kInvariantSubmodule p hp hpp K ↔
      ∀ g, (e.kPushforwardAction p hp hpp g).app (op K) x = x := by
  simp [kInvariantSubmodule]

variable {e} in
/-- The germ along `p⁻¹(K)` of a section `s` of `F` over `p⁻¹(U)` that every `g` fixes, for an
open neighbourhood `U` of `K`, is a germ that every `g` fixes. -/
theorem kGerm_mem_kInvariantSubmodule (K : Compacts X) (U : Opens X) (hU : (K : Set X) ⊆ U)
    {s : F.obj.obj (op ((Opens.map p).obj U))} (hs : ∀ g, e.translate p hp g U s = s) :
    Presheaf.kGerm F.obj (Compacts.properPreimage hpp K) ((Opens.map p).obj U)
        (Set.preimage_mono hU) s ∈ e.kInvariantSubmodule p hp hpp K := by
  rw [mem_kInvariantSubmodule_iff]
  intro g
  rw [e.kPushforwardAction_app_kGerm_apply p hp hpp g K U hU s, hs g]

variable {e p hp hpp} in
/-- The restriction maps of the germs along preimages of compact sets send germs that every `g`
fixes to germs that every `g` fixes. -/
theorem map_mem_kInvariantSubmodule {K L : Compacts X} (f : op K ⟶ op L)
    {x : ((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).obj (op K)}
    (hx : x ∈ e.kInvariantSubmodule p hp hpp K) :
    ((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).map f x ∈
      e.kInvariantSubmodule p hp hpp L := by
  rw [mem_kInvariantSubmodule_iff] at hx ⊢
  intro g
  rw [NatTrans.naturality_apply, hx g]

/-- The germs of `F` along the preimages `p⁻¹(K)` that every `g` fixes, as a functor of the
compact set `K ⊆ X`: the subfunctor of the pushforward of the K-presheaf of `F` cut out by
`EquivariantStructure.kInvariantSubmodule`. -/
@[expose, simps obj]
noncomputable def kInvariantFunctor : (Compacts X)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj K := ModuleCat.of k (e.kInvariantSubmodule p hp hpp K.unop)
  map f := ModuleCat.ofHom
    ((((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).map f).hom.restrict
      fun _ hx ↦ map_mem_kInvariantSubmodule f hx)
  map_id K := by
    ext x
    exact congrArg (fun g ↦ g.hom x.val)
      (((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).map_id K)
  map_comp f g := by
    ext x
    exact congrArg (fun g ↦ g.hom x.val)
      (((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).map_comp f g)

variable {e p hp hpp} in
@[simp]
theorem coe_kInvariantFunctor_map_apply {K L : Compacts X} (f : op K ⟶ op L)
    (x : (e.kInvariantFunctor p hp hpp).obj (op K)) :
    (((e.kInvariantFunctor p hp hpp).map f).hom x).val =
      ((KPresheaf.pushforward p hpp).obj (Presheaf.toKPresheaf F.obj)).map f x.val :=
  (rfl)

/-- Under Tau Ceti's identification `TopCat.Presheaf.toKPresheafPushforwardIso`, the germs of
`p_* F` along `K` that the action of every `g` fixes are the germs of `F` along `p⁻¹(K)` that
every `g` fixes. -/
theorem toKPresheafPushforwardIso_hom_app_mem_kInvariantSubmodule_iff (K : Compacts X)
    (x : (Presheaf.toKPresheaf ((Sheaf.pushforward _ p).obj F).obj).obj (op K)) :
    (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K) x ∈
        e.kInvariantSubmodule p hp hpp K ↔
      x ∈ (Presheaf.toKPresheaf ((Sheaf.pushforward _ p).obj F).obj).fixedSubmodule
        (fun g ↦ Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g)) (op K) := by
  rw [mem_kInvariantSubmodule_iff, Functor.mem_fixedSubmodule_iff]
  refine forall_congr' fun g ↦ ?_
  rw [← toKPresheafPushforwardIso_hom_app_toKPresheafFunctorMap_app_apply]
  exact (ConcreteCategory.bijective_of_isIso
    ((Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K))).1.eq_iff

/-- Tau Ceti's identification `TopCat.Presheaf.toKPresheafPushforwardIso` maps the germs of
`p_* F` along `K` that every `g` fixes onto the germs of `F` along `p⁻¹(K)` that every `g`
fixes. -/
theorem map_fixedSubmodule_toKPresheafPushforwardIso (K : Compacts X) :
    ((Presheaf.toKPresheaf ((Sheaf.pushforward _ p).obj F).obj).fixedSubmodule
        (fun g ↦ Presheaf.toKPresheafFunctorMap (e.pushforwardAction p hp g)) (op K)).map
      ((Presheaf.toKPresheafPushforwardIso p hpp F.obj).app (op K)).toLinearEquiv.toLinearMap =
      e.kInvariantSubmodule p hp hpp K := by
  ext x
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K))).2 x
  -- the two sides live on modules that are only defeq to each other, which defeats `rw`
  refine ((Submodule.mem_map_equiv _).trans (iff_of_eq (congrArg (· ∈ _) ?_))).trans
    (e.toKPresheafPushforwardIso_hom_app_mem_kInvariantSubmodule_iff p hp hpp K y).symm
  exact (congrArg _ (Iso.toLinearEquiv_apply _ _).symm).trans (LinearEquiv.symm_apply_apply _ _)

/-- The germs of `p_* F` along compact sets that the action of every `g` fixes are, naturally,
the germs of `F` along their preimages that every `g` fixes: the restriction of Tau Ceti's
`TopCat.Presheaf.toKPresheafPushforwardIso`. -/
noncomputable def kFixedPointsFunctorPushforwardIso :
    Sheaf.kFixedPointsFunctor ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) ≅
      e.kInvariantFunctor p hp hpp :=
  NatIso.ofComponents
    (fun K ↦ (((Presheaf.toKPresheafPushforwardIso p hpp F.obj).app K).toLinearEquiv.ofSubmodules
      _ _ (e.map_fixedSubmodule_toKPresheafPushforwardIso p hp hpp K.unop)).toModuleIso)
    fun f ↦ by
      ext x
      exact Subtype.ext
        (NatTrans.naturality_apply (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom f x.val)

@[simp]
theorem coe_kFixedPointsFunctorPushforwardIso_hom_app_apply (K : Compacts X)
    (x : (Sheaf.kFixedPointsFunctor ((Sheaf.pushforward _ p).obj F)
      (e.pushforwardAction p hp)).obj (op K)) :
    (((e.kFixedPointsFunctorPushforwardIso p hp hpp).hom.app (op K)).hom x).val =
      (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K) x.val :=
  (rfl)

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
          e.kInvariantSubmodule p hp hpp K).val =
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
  refine (congrArg (fun z ↦ (Presheaf.toKPresheafPushforwardIso p hpp F.obj).hom.app (op K) z)
    h1).trans ?_
  have hι : e.invariantPushforwardι p hp = Sheaf.fixedPointsι _ _ :=
    (e.invariantPushforwardι_def p hp).trans (Category.id_comp _)
  rw [hι]
  exact h2

end EquivariantStructure

end SymplecticGeometry

end
