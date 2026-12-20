/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.IsLocalHomeomorph
public import SymplecticGeometry.Topology.Sheaves.Equivariant

/-!
# Descent of a sheaf along a quotient local homeomorphism

Let a group `K` act on a space `Y` by homeomorphisms, through `ρ : K →* (Y ≃ₜ Y)`, and let
`p : Y → Y'` be a continuous map with `p ∘ ρ k = p` for all `k`. A sheaf of modules `F'` on `Y'`
is equivariant for the trivial action of `K` on `Y'`, so its pullback `p^* F'` is
`K`-equivariant (`SymplecticGeometry.EquivariantStructure.pullback`), and the unit
`F' ⟶ p_* p^* F'` of the adjunction between pullback and pushforward takes its values in the
sheaf of `K`-invariant sections of `p_* p^* F'` (`EquivariantStructure.invariantPushforward`).

When `p` is moreover a surjective local homeomorphism whose fibres are the `K`-orbits, the
resulting morphism is an isomorphism: a sheaf on `Y'` is the sheaf of `K`-invariant sections of
the pushforward of its pullback. Injectivity on sections uses only that `p` is onto, since the
stalks of `p^* F'` are those of `F'` (`TopCat.Sheaf.stalkPullbackIso`). An invariant section over
`p⁻¹ V` descends near each point through a local inverse of `p`, and the local descents agree
because two points of a fibre differ by some `k`, which fixes the section.

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.toInvariantPushforwardPullback`: the unit
  `F' ⟶ p_* p^* F'`, as a morphism into the sheaf of invariant sections.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackIso`: for a surjective local
  homeomorphism whose fibres are the orbits, this morphism is an isomorphism.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackIso_hom_comp`: followed by
  the inclusion of the invariant sections, the isomorphism is the unit.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

section Vanishing

variable {G : Type*} [Monoid G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ X)
  (hp : ∀ g y, p (ρ g y) = p y)

/-- An invariant section of `p_* F` over `U`, read as a section `d` of `F` over `p⁻¹ U`, that
vanishes on an open `N` also vanishes on every open `M` with `ρ(g)⁻¹ M ⊆ N` for some `g`:
`d` is its own image under the isomorphism of `g`, which maps the restriction of `d` to
`ρ(g)⁻¹ M` to that to `M`. -/
theorem map_eq_zero_of_mem_invariantSubmodule {U : Opens X}
    {d : F.obj.obj (op ((Opens.map p).obj U))} (hd : d ∈ e.invariantSubmodule p hp U)
    {N M : Opens Y} (hN : N ≤ (Opens.map p).obj U) (h0 : F.obj.map (homOfLE hN).op d = 0)
    (hM : M ≤ (Opens.map p).obj U) (g : G) (hMN : (Opens.map (actionHom ρ g)).obj M ≤ N) :
    F.obj.map (homOfLE hM).op d = 0 := by
  have hd' := (e.mem_invariantSubmodule_iff p hp U d).1 hd g
  have key : F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) ≫
      F.obj.map ((Opens.map (actionHom ρ g)).map (homOfLE hM).op.unop).op =
      F.obj.map (homOfLE hN).op ≫ F.obj.map (homOfLE hMN).op := by
    simp only [← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  have h1 : F.obj.map ((Opens.map (actionHom ρ g)).map (homOfLE hM).op.unop).op
      (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) d) = 0 := by
    rw [← ConcreteCategory.comp_apply, key, ConcreteCategory.comp_apply, h0, map_zero]
  rw [← hd', ← NatTrans.naturality_apply, Presheaf.pushforward_obj_map]
  simp only [h1, map_zero]

end Vanishing

variable {K : Type*} [Group K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  (F' : Y'.Sheaf (ModuleCat.{u} k)) (p : Y ⟶ Y') (hp : ∀ g y, p (ρ g y) = p y)

/-- A map `p` with `p ∘ ρ g = p` for all `g` is equivariant for the trivial action of `K` on its
target, the form of hypothesis that `EquivariantStructure.pullback` takes. -/
theorem apply_eq_one_apply (hp : ∀ g y, p (ρ g y) = p y) :
    ∀ g y, p (ρ g y) = (1 : K →* (Y' ≃ₜ Y')) g (p y) := fun g y ↦ by
  rw [MonoidHom.one_apply]
  exact hp g y

/-- The unit `F' ⟶ p_* p^* F'` of the adjunction between pullback and pushforward is fixed by the
action of every `g` on `p_* p^* F'` that the pullback of the trivial equivariant structure of `F'`
gives. -/
theorem unit_hom_comp_pushforwardAction_pullback (g : K) :
    ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F').hom ≫
        ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).pushforwardAction p hp g =
      ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F').hom := by
  refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
  -- the inverse of the isomorphism of `g` of the trivial structure is a restriction
  have htriv : ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).iso g).inv.app (op U) =
      F'.obj.map (eqToHom (congrArg op
        (map_actionHom_obj_of_eq_one (1 : K →* (Y' ≃ₜ Y')) (g := g) rfl U).symm)) := by
    rw [← cancel_epi (((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).iso g).hom.app (op U)),
      Iso.hom_inv_id_app, trivial_iso_hom_app, ← Functor.map_comp, eqToHom_trans, eqToHom_refl]
    exact (F'.obj.map_id _).symm
  -- on the image of the unit, the inverse of the isomorphism of `g` of `E` is a restriction
  have hinv : (Sheaf.pullbackPushforwardUnit p F').app (op U) ≫
      (((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p
        (apply_eq_one_apply p hp)).iso g).inv.app (op ((Opens.map p).obj U)) =
      (Sheaf.pullbackPushforwardUnit p F').app (op U) ≫ ((Sheaf.pullback _ p).obj F').obj.map
        (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) := by
    rw [pullback_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app,
      pullbackPushforwardUnit_app_comp_pullbackAction_app, htriv,
      (Sheaf.pullbackPushforwardUnit p F').naturality_assoc, Presheaf.pushforward_obj_map,
      ← Functor.map_comp]
    exact congrArg (_ ≫ ·) (congrArg _ (Subsingleton.elim _ _))
  rw [NatTrans.comp_app, pushforwardAction_app, ← Sheaf.pullbackPushforwardUnit_def]
  have key := congrArg (· ≫ (((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p
      (apply_eq_one_apply p hp)).iso g).hom.app (op ((Opens.map p).obj U)) ≫
      (Sheaf.pushforwardObjObjIso p _ U).inv) hinv
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc] at key
  -- `pushforwardObjObjIso` is an identity, removed in a term: rewriting with its `_def`
  -- lemmas leaves goals that typecheck only by unfolding the pushforward
  exact (congrArg (fun φ ↦ _ ≫ φ ≫ _) (Sheaf.pushforwardObjObjIso_hom_def p _ U)).trans <|
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans <| key.symm.trans <|
      (congrArg (_ ≫ ·) (Sheaf.pushforwardObjObjIso_inv_def p _ U)).trans (Category.comp_id _)

/-- The unit `F' ⟶ p_* p^* F'`, as a morphism into the sheaf of `K`-invariant sections of
`p_* p^* F'`, for the equivariant structure on `p^* F'` pulled back from the trivial one of
`F'`. -/
noncomputable def toInvariantPushforwardPullback :
    F' ⟶ ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforward p hp :=
  Sheaf.fixedPointsLift ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F')
    (unit_hom_comp_pushforwardAction_pullback F' p hp)

/-- Followed by the inclusion of the invariant sections into `p_* p^* F'`,
`toInvariantPushforwardPullback` is the unit `F' ⟶ p_* p^* F'`. -/
@[reassoc (attr := simp)]
theorem toInvariantPushforwardPullback_comp_invariantPushforwardι :
    toInvariantPushforwardPullback F' p hp ≫
        ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardι p hp =
      (Sheaf.pullbackPushforwardAdjunction _ p).unit.app F' :=
  by
  simp only [invariantPushforwardι_def]
  exact Sheaf.fixedPointsLift_comp_fixedPointsι _ _

/-- On sections, read through `invariantPushforwardObjEquiv`, `toInvariantPushforwardPullback`
sends a section of `F'` over `V` to its image under the unit `F' ⟶ p_* p^* F'`, a section of
`p^* F'` over `p⁻¹ V`. -/
@[simp]
theorem coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullback_hom_app_apply
    (V : Opens Y') (s : F'.obj.obj (op V)) :
    ((((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardObjEquiv
        p hp V) ((toInvariantPushforwardPullback F' p hp).hom.app (op V) s) :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj V))) =
      (Sheaf.pullbackPushforwardUnit p F').app (op V) s := by
  rw [coe_invariantPushforwardObjEquiv_apply, ← NatTrans.comp_app_apply,
    ← ObjectProperty.FullSubcategory.comp_hom,
    toInvariantPushforwardPullback_comp_invariantPushforwardι,
    Sheaf.pushforwardObjObjIso_hom_def, Sheaf.pullbackPushforwardUnit_def]
  exact ConcreteCategory.id_apply _

/-- For a surjective `p`, the unit `F' ⟶ p_* p^* F'` is injective on sections: the germ at `y` of
the image of a section `s` is the germ of `s` at `p y`, and every point of `Y'` is some `p y`. -/
theorem pullbackPushforwardUnit_app_injective (hsurj : Function.Surjective p) (V : Opens Y') :
    Function.Injective ((Sheaf.pullbackPushforwardUnit p F').app (op V)) := by
  intro s t h
  refine Presheaf.section_ext F' V s t fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := hsurj x
  have e := Sheaf.germ_stalkPullbackIso_hom p F' y V hx
  rw [← ConcreteCategory.congr_hom e s, ← ConcreteCategory.congr_hom e t]
  simp only [ConcreteCategory.comp_apply, h]

/-- For an open map `p` onto `Y'` whose fibres are the `K`-orbits, the invariant sections of
`p_* p^* F'` are locally images of sections of `F'` under the unit: near a point `p y`, a section of
`F'` with the same germ at `p y` as the invariant section has at `y` agrees with it near `y`, so
over the image of a neighbourhood of `y`, since the section is invariant. -/
theorem exists_pullbackPushforwardUnit_app_eq (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (V : Opens Y')
    (t : ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantSubmodule p hp V) (x : Y') (hx : x ∈ V) :
    ∃ (W : Opens Y') (_ : x ∈ W) (i : W ⟶ V) (s : F'.obj.obj (op W)),
      (Sheaf.pullbackPushforwardUnit p F').app (op W) s =
        ((Sheaf.pullback _ p).obj F').obj.map ((Opens.map p).op.map i.op)
          (t : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj V))) := by
  obtain ⟨y, rfl⟩ := hsurj x
  have hy : y ∈ (Opens.map p).obj V := hx
  obtain ⟨W₀, hyW₀, s₀, hs₀⟩ := F'.presheaf.exists_germ_eq ((Sheaf.stalkPullbackIso p F' y).hom
    (((Sheaf.pullback _ p).obj F').presheaf.germ _ y hy t))
  -- the images of `s₀` and `t` have the same germ at `y`
  have hgerm : ((Sheaf.pullback _ p).obj F').presheaf.germ ((Opens.map p).obj W₀) y hyW₀
      ((Sheaf.pullbackPushforwardUnit p F').app (op W₀) s₀) =
      ((Sheaf.pullback _ p).obj F').presheaf.germ _ y hy t := by
    apply (ConcreteCategory.bijective_of_isIso (Sheaf.stalkPullbackIso p F' y).hom).injective
    have e := ConcreteCategory.congr_hom (Sheaf.germ_stalkPullbackIso_hom p F' y W₀ hyW₀) s₀
    simp only [ConcreteCategory.comp_apply] at e
    rw [e, hs₀]
  obtain ⟨N, hyN, iU, iV, hN⟩ :=
    ((Sheaf.pullback _ p).obj F').presheaf.germ_eq y hyW₀ hy _ _ hgerm
  let W : Opens Y' := ⟨p '' N, hopen _ N.isOpen⟩
  have hNW : N ≤ (Opens.map p).obj W := fun n hn ↦ ⟨n, hn, rfl⟩
  have hWV : W ≤ V := by
    rintro _ ⟨n, hn, rfl⟩
    exact iV.le hn
  have hWW₀ : W ≤ W₀ := by
    rintro _ ⟨n, hn, rfl⟩
    exact iU.le hn
  refine ⟨W, ⟨y, hyN, rfl⟩, homOfLE hWV, F'.obj.map (homOfLE hWW₀).op s₀, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj W)),
      u = (Sheaf.pullbackPushforwardUnit p F').app (op W) (F'.obj.map (homOfLE hWW₀).op s₀) :=
    ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj W)),
      t' = ((Sheaf.pullback _ p).obj F').obj.map ((Opens.map p).op.map (homOfLE hWV).op)
        (t : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj V))) :=
    ⟨_, rfl⟩
  rw [← hu, ← ht', ← sub_eq_zero]
  have hd : u - t' ∈ ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantSubmodule p hp W := by
    refine sub_mem ?_ (ht' ▸ ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).map_mem_invariantSubmodule p hp _ t.2)
    rw [hu, ← coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullback_hom_app_apply F' p hp]
    exact Subtype.property _
  have h0 : ((Sheaf.pullback _ p).obj F').obj.map (homOfLE hNW).op (u - t') = 0 := by
    have h1 : ((Sheaf.pullback _ p).obj F').obj.map (homOfLE hNW).op u =
        ((Sheaf.pullback _ p).obj F').obj.map iU.op
          ((Sheaf.pullbackPushforwardUnit p F').app (op W₀) s₀) := by
      rw [hu, NatTrans.naturality_apply, Presheaf.pushforward_obj_map,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have h2 : ((Sheaf.pullback _ p).obj F').obj.map (homOfLE hNW).op t' =
        ((Sheaf.pullback _ p).obj F').obj.map iV.op
          (t : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj V))) := by
      rw [ht', ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [map_sub, sub_eq_zero, h1, h2]
    exact hN
  refine Presheaf.section_ext _ _ _ 0 fun z hz ↦ ?_
  obtain ⟨n, hn, hnz⟩ := hz
  obtain ⟨g, rfl⟩ := horb n z hnz
  have hinv (w : Y) : ρ g⁻¹ (ρ g w) = w := by
    rw [← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  let M : Opens Y := (Opens.map (actionHom ρ g⁻¹)).obj N
  have hzM : ρ g n ∈ M := by
    change ρ g⁻¹ (ρ g n) ∈ N
    rw [hinv]
    exact hn
  have hM : M ≤ (Opens.map p).obj W := fun w hw ↦ ⟨_, hw, hp _ _⟩
  have hMN : (Opens.map (actionHom ρ g)).obj M ≤ N := fun w hw ↦ by
    change ρ g⁻¹ (ρ g w) ∈ N at hw
    rwa [hinv] at hw
  rw [map_zero, ← Presheaf.germ_res_apply _ (homOfLE hM) _ hzM,
    ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).map_eq_zero_of_mem_invariantSubmodule p hp hd hNW h0 hM g hMN, map_zero]

/-- For a surjective local homeomorphism `p` whose fibres are the `K`-orbits,
`toInvariantPushforwardPullback` is bijective on sections. -/
theorem toInvariantPushforwardPullback_hom_app_bijective (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (V : Opens Y') :
    Function.Bijective ((toInvariantPushforwardPullback F' p hp).hom.app (op V)) := by
  have hinj (W : Opens Y') :
      Function.Injective ((toInvariantPushforwardPullback F' p hp).hom.app (op W)) := by
    intro s t h
    apply pullbackPushforwardUnit_app_injective F' p hsurj W
    rw [← coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullback_hom_app_apply F' p hp,
      ← coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullback_hom_app_apply F' p hp, h]
  refine ⟨hinj V, Presheaf.app_surjective_of_injective_of_locally_surjective _ V
    (fun x _ ↦ Presheaf.stalkFunctor_map_injective_of_app_injective hinj x) fun t x hx ↦ ?_⟩
  obtain ⟨W, hxW, i, s, hs⟩ := exists_pullbackPushforwardUnit_app_eq F' p hp hopen hsurj horb V
    (((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardObjEquiv p hp V t) x hx
  refine ⟨W, hxW, i, s, (((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardObjEquiv p hp W).injective (Subtype.ext ?_)⟩
  rw [coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullback_hom_app_apply, hs,
    coe_invariantPushforwardObjEquiv_map_apply]

/-- For a surjective local homeomorphism `p` whose fibres are the `K`-orbits, a sheaf `F'` on `Y'`
is the sheaf of `K`-invariant sections of `p_* p^* F'`: the unit `F' ⟶ p_* p^* F'` is an
isomorphism onto the invariant sections. -/
noncomputable def invariantPushforwardPullbackIso (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) :
    F' ≅ ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforward p hp :=
  have (V : (Opens Y')ᵒᵖ) : IsIso ((toInvariantPushforwardPullback F' p hp).hom.app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (toInvariantPushforwardPullback_hom_app_bijective F' p hp hopen hsurj horb V.unop)
  have : IsIso ((sheafToPresheaf _ _).map (toInvariantPushforwardPullback F' p hp)) :=
    NatIso.isIso_of_isIso_app (toInvariantPushforwardPullback F' p hp).hom
  have : IsIso (toInvariantPushforwardPullback F' p hp) :=
    isIso_of_fully_faithful (sheafToPresheaf _ _) _
  asIso (toInvariantPushforwardPullback F' p hp)

theorem invariantPushforwardPullbackIso_hom (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) :
    (invariantPushforwardPullbackIso F' p hp hopen hsurj horb).hom =
      toInvariantPushforwardPullback F' p hp := (rfl)

/-- Followed by the inclusion of the invariant sections into `p_* p^* F'`, the isomorphism
`invariantPushforwardPullbackIso` is the unit `F' ⟶ p_* p^* F'`. -/
@[reassoc (attr := simp)]
theorem invariantPushforwardPullbackIso_hom_comp (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) :
    (invariantPushforwardPullbackIso F' p hp hopen hsurj horb).hom ≫
        ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardι p hp =
      (Sheaf.pullbackPushforwardAdjunction _ p).unit.app F' := by
  rw [invariantPushforwardPullbackIso_hom, toInvariantPushforwardPullback_comp_invariantPushforwardι]

/-- On sections, read through `invariantPushforwardObjEquiv`, the isomorphism
`invariantPushforwardPullbackIso` sends a section of `F'` over `V` to its pullback over
`p⁻¹ V`, the image under the unit `F' ⟶ p_* p^* F'`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackIso_hom_app_apply
    (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (V : Opens Y') (s : F'.obj.obj (op V)) :
    ((((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardObjEquiv
        p hp V) ((invariantPushforwardPullbackIso F' p hp hopen hsurj horb).hom.hom.app (op V) s) :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj V))) =
      (Sheaf.pullbackPushforwardUnit p F').app (op V) s := by
  rw [coe_invariantPushforwardObjEquiv_apply, ← NatTrans.comp_app_apply,
    ← ObjectProperty.FullSubcategory.comp_hom, invariantPushforwardPullbackIso_hom_comp,
    Sheaf.pushforwardObjObjIso_hom_def, Sheaf.pullbackPushforwardUnit_def]
  exact ConcreteCategory.id_apply _

end EquivariantStructure

end SymplecticGeometry

end
