/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Descent
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk
import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantGerm

/-!
# The pullback of the sheaf of invariant sections

Let a group `K` act on a space `Y` by homeomorphisms, through `ρ : K →* (Y ≃ₜ Y)`, let
`p : Y → Y'` be a continuous map with `p ∘ ρ g = p` for all `g`, and let `F` be a `K`-equivariant
sheaf of modules on `Y`. The inclusion of the sheaf of `K`-invariant sections of `p_* F`
(`EquivariantStructure.invariantPushforward`) into `p_* F` corresponds, under the adjunction
between pullback and pushforward, to a morphism `p^* (p_* F)^K ⟶ F`. This file defines it and
describes it on germs: the germ at `p y` of an invariant section `t` over `V`, a section of `F`
over `p⁻¹ V`, goes to the germ of `t` at `y`. It is equivariant, for the structure on the pullback
that comes from the trivial action of `K` on `Y'`
(`EquivariantStructure.pullbackTrivial`).

This is the counterpart, on the side of the counit, of
`EquivariantStructure.toInvariantPushforwardPullback`, which treats the unit.

When `p` is moreover an open map whose fibres are the `K`-orbits, the morphism is injective on
stalks, so a monomorphism. An invariant section whose image has zero germ at `y` vanishes near `y`,
hence, being invariant, near every point of the orbit of `y`
(`EquivariantStructure.map_eq_zero_of_mem_invariantSubmodule`), so over the image of a
neighbourhood of `y`, which is an open neighbourhood of `p y`. The argument is the one of
`EquivariantStructure.exists_pullbackPushforwardUnit_app_eq` in `Equivariant/Descent.lean`. No
finiteness of `K` is needed.

When moreover `K` is finite, `Y` is Hausdorff, and the stabilizer of each point `y` acts by the
identity on the stalk of `F` at `y`
(`EquivariantStructure.stalkAction`), the morphism is also onto on stalks, since every germ is the
germ of an invariant section (`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq`). So it
is an isomorphism, and `F` is the pullback of its sheaf of invariant sections.

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.fromPullbackInvariantPushforward`: the morphism
  `p^* (p_* F)^K ⟶ F` adjoint to `invariantPushforwardι`.
* `unit_app_comp_pushforward_map_fromPullbackInvariantPushforward`: the unit followed by its
  pushforward is `invariantPushforwardι`.
* `stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ`: its description
  on germs.
* `pullback_map_invariantPushforwardMap_comp_fromPullbackInvariantPushforward`: it is natural;
  and a triangle identity with the unit `toInvariantPushforwardPullback`,
  `pullback_map_toInvariantPushforwardPullback_comp_fromPullbackInvariantPushforward`.
* `SymplecticGeometry.EquivariantStructure.isHom_fromPullbackInvariantPushforward`: it is an
  equivariant morphism (`EquivariantStructure.IsHom`).
* `SymplecticGeometry.EquivariantStructure.invariantPushforward_germ_eq_zero_iff`: for an open map
  whose fibres are the orbits, an invariant section has germ zero at `p y` exactly when it has
  germ zero at `y` as a section of `F`.
* `stalkFunctor_map_fromPullbackInvariantPushforward_injective` and
  `mono_fromPullbackInvariantPushforward`: for an open map whose fibres are the orbits, the
  morphism is injective on stalks and a monomorphism.
* `stalkFunctor_map_fromPullbackInvariantPushforward_surjective` and
  `isIso_fromPullbackInvariantPushforward`: when moreover `K` is finite, `Y` is Hausdorff and the
  stabilizers act trivially on the stalks, it is onto on stalks and an isomorphism.
* `SymplecticGeometry.EquivariantStructure.pullbackInvariantPushforwardIso`: the isomorphism
  `p^* (p_* F)^K ≅ F` in that case, with `pullbackInvariantPushforwardIso_hom`. Its forward map
  is equivariant by `isHom_fromPullbackInvariantPushforward`, and its inverse then by `IsHom.inv`.
* `hom_ext_of_pullback_map_comp_fromPullbackInvariantPushforward`: a morphism into `(p_* F)^K`
  is determined by its pullback followed by `fromPullbackInvariantPushforward`.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardIsoOfPullbackIso`: for an open map
  `p` onto `Y'` whose fibres are the orbits, an equivariant isomorphism `p^* F' ≅ F` descends to
  an isomorphism `F' ≅ (p_* F)^K`. On sections it is the pullback followed by the
  isomorphism
  (`coe_invariantPushforwardObjEquiv_invariantPushforwardIsoOfPullbackIso_hom_app_apply`). Its
  pullback followed by `fromPullbackInvariantPushforward`
  gives back the isomorphism
  (`pullback_map_invariantPushforwardIsoOfPullbackIso_hom_comp_fromPullbackInvariantPushforward`),
  and it is the only isomorphism that does (`invariantPushforwardIsoOfPullbackIso_eq_iff`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix A
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

section Monoid

variable {K : Type*} [Monoid K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ Y')
  (hp : ∀ g y, p (ρ g y) = p y)

/-- The morphism `p^* (p_* F)^K ⟶ F` from the pullback of the sheaf of `K`-invariant sections of
`p_* F` that corresponds, under the adjunction between pullback and pushforward, to the inclusion
`invariantPushforwardι` of the invariant sections into `p_* F`. -/
noncomputable def fromPullbackInvariantPushforward :
    (Sheaf.pullback _ p).obj (e.invariantPushforward p hp) ⟶ F :=
  ((Sheaf.pullbackPushforwardAdjunction _ p).homEquiv _ _).symm (e.invariantPushforwardι p hp)

theorem fromPullbackInvariantPushforward_def :
    e.fromPullbackInvariantPushforward p hp =
      ((Sheaf.pullbackPushforwardAdjunction _ p).homEquiv _ _).symm
        (e.invariantPushforwardι p hp) := (rfl)

/-- The unit of the sheaf of invariant sections, followed by the pushforward of
`fromPullbackInvariantPushforward`, is the inclusion `invariantPushforwardι` of the invariant
sections into `p_* F`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_pushforward_map_fromPullbackInvariantPushforward :
    (Sheaf.pullbackPushforwardAdjunction _ p).unit.app (e.invariantPushforward p hp) ≫
        (Sheaf.pushforward _ p).map (e.fromPullbackInvariantPushforward p hp) =
      e.invariantPushforwardι p hp := by
  have h := ((Sheaf.pullbackPushforwardAdjunction _ p).homEquiv _ F).apply_symm_apply
    (e.invariantPushforwardι p hp)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- On sections: the image under the unit of an invariant section `t` over `V`, mapped by
`fromPullbackInvariantPushforward`, is `t`, read through `invariantPushforwardObjEquiv` as a
section of `F` over `p⁻¹ V`. -/
theorem fromPullbackInvariantPushforward_hom_app_pullbackPushforwardUnit_app_apply (V : Opens Y')
    (t : (e.invariantPushforward p hp).obj.obj (op V)) :
    (e.fromPullbackInvariantPushforward p hp).hom.app (op ((Opens.map p).obj V))
        ((Sheaf.pullbackPushforwardUnit p (e.invariantPushforward p hp)).app (op V) t) =
      (e.invariantPushforwardObjEquiv p hp V t : F.obj.obj (op ((Opens.map p).obj V))) := by
  rw [fromPullbackInvariantPushforward_def,
    Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app_apply,
    coe_invariantPushforwardObjEquiv_apply, Sheaf.pushforwardObjObjIso_hom_def]
  exact (ConcreteCategory.id_apply _).symm

/-- On germs: through `TopCat.Sheaf.stalkPullbackIso`, the map of
`fromPullbackInvariantPushforward` on the stalks at `y` sends the germ at `p y` of an invariant
section `t` over `V` to the germ at `y` of `t`, read through `invariantPushforwardObjEquiv` as a
section of `F` over `p⁻¹ V`. -/
theorem stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ
    (V : Opens Y') (y : Y) (hy : p y ∈ V) (t : (e.invariantPushforward p hp).obj.obj (op V)) :
    (Presheaf.stalkFunctor _ y).map (e.fromPullbackInvariantPushforward p hp).hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) p (e.invariantPushforward p hp) y).hom
          ((e.invariantPushforward p hp).presheaf.germ V (p y) hy t)) =
      F.presheaf.germ ((Opens.map p).obj V) y (Opens.mem_map.2 hy)
        (e.invariantPushforwardObjEquiv p hp V t : F.obj.obj (op ((Opens.map p).obj V))) := by
  rw [Sheaf.germ_stalkPullbackIso_hom_apply, Presheaf.stalkFunctor_map_germ_apply,
    fromPullbackInvariantPushforward_hom_app_pullbackPushforwardUnit_app_apply]

/-- For an open map `p` whose fibres are the `K`-orbits, an invariant section `t` over `V` has germ
zero at `p y` exactly when, read as a section of `F` over `p⁻¹ V`, it has germ zero at `y`. If
its germ at `y` is zero, it vanishes near `y`, hence by invariance near every point of the orbit
of `y`, hence over the image of a neighbourhood of `y`, which is open. -/
theorem invariantPushforward_germ_eq_zero_iff (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {V : Opens Y'} {y : Y} (hy : p y ∈ V)
    (t : (e.invariantPushforward p hp).obj.obj (op V)) :
    (e.invariantPushforward p hp).presheaf.germ V (p y) hy t = 0 ↔
      F.presheaf.germ ((Opens.map p).obj V) y (Opens.mem_map.2 hy)
        (e.invariantPushforwardObjEquiv p hp V t : F.obj.obj (op ((Opens.map p).obj V))) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
  · rw [← stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ _ _ _ _ _ hy,
      h0, map_zero, map_zero]
  obtain ⟨N, hyN, iN, _, hN⟩ := F.presheaf.germ_eq y (Opens.mem_map.2 hy) (Opens.mem_map.2 hy) _ 0
    (h.trans (map_zero _).symm)
  rw [map_zero] at hN
  let W : Opens Y' := ⟨p '' N, hopen _ N.isOpen⟩
  have hNW : N ≤ (Opens.map p).obj W := fun n hn ↦ ⟨n, hn, rfl⟩
  have hWV : W ≤ V := by
    rintro _ ⟨n, hn, rfl⟩
    exact iN.le hn
  rw [← Presheaf.germ_res_apply _ (homOfLE hWV) (p y) ⟨y, hyN, rfl⟩]
  refine (congrArg _ ?_).trans (map_zero _)
  refine (e.invariantPushforwardObjEquiv p hp W).injective (Subtype.ext ?_)
  rw [map_zero, coe_invariantPushforwardObjEquiv_map_apply, Submodule.coe_zero]
  -- the restriction of `t` to `p⁻¹ W` is invariant and vanishes on `N`, whose translates cover
  -- `p⁻¹ W`
  refine e.eq_zero_of_mem_invariantSubmodule p hp (e.map_mem_invariantSubmodule p hp _
    (Subtype.property _)) hNW ?_ fun z ⟨n, hn, hnz⟩ ↦ ⟨n, hn, horb n z hnz⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact (congrArg (fun φ ↦ F.obj.map φ _) (Subsingleton.elim _ _)).trans hN

/-- For an open map `p` whose fibres are the `K`-orbits, `fromPullbackInvariantPushforward` is
injective on the stalk at every point of `Y`. -/
theorem stalkFunctor_map_fromPullbackInvariantPushforward_injective (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (y : Y) :
    Function.Injective
      ((Presheaf.stalkFunctor _ y).map (e.fromPullbackInvariantPushforward p hp).hom) := by
  set i := Sheaf.stalkPullbackIso (ModuleCat k) p (e.invariantPushforward p hp) y
  rw [← Function.Injective.of_comp_iff' _ (ConcreteCategory.bijective_of_isIso i.hom),
    ← ConcreteCategory.coe_comp, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨V, hy, t, rfl⟩ := Presheaf.exists_germ_eq _ x
  rw [ConcreteCategory.comp_apply,
    stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ] at hx
  exact (e.invariantPushforward_germ_eq_zero_iff p hp hopen horb hy t).2 hx

/-- For an open map `p` whose fibres are the `K`-orbits, `fromPullbackInvariantPushforward` is a
monomorphism of sheaves. -/
theorem mono_fromPullbackInvariantPushforward (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) :
    Mono (e.fromPullbackInvariantPushforward p hp) :=
  have (y : Y) := ConcreteCategory.mono_of_injective _
    (e.stalkFunctor_map_fromPullbackInvariantPushforward_injective p hp hopen horb y)
  Presheaf.mono_of_stalk_mono _

/-- `fromPullbackInvariantPushforward` is natural in the equivariant sheaf: for an equivariant
morphism `φ : F₁ ⟶ F₂`, the pullback of the induced morphism `invariantPushforwardMap` of the
sheaves of invariant sections, followed by `fromPullbackInvariantPushforward` for `F₂`, is
`fromPullbackInvariantPushforward` for `F₁` followed by `φ`. -/
@[reassoc]
theorem pullback_map_invariantPushforwardMap_comp_fromPullbackInvariantPushforward
    {F₁ F₂ : Y.Sheaf (ModuleCat.{u} k)} {e₁ : EquivariantStructure ρ F₁}
    {e₂ : EquivariantStructure ρ F₂} {φ : F₁ ⟶ F₂} (hφ : IsHom e₁ e₂ φ) :
    (Sheaf.pullback _ p).map (invariantPushforwardMap p hp φ hφ) ≫
        e₂.fromPullbackInvariantPushforward p hp =
      e₁.fromPullbackInvariantPushforward p hp ≫ φ := by
  rw [fromPullbackInvariantPushforward_def, fromPullbackInvariantPushforward_def,
    ← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
    invariantPushforwardMap_comp_invariantPushforwardι]

/-- A morphism `f : F' ⟶ (p_* F)^K` into the sheaf of invariant sections is determined by its
pullback along `p` followed by `fromPullbackInvariantPushforward`: under the adjunction between
pullback and pushforward, that composite is `f` followed by the inclusion `invariantPushforwardι`,
which is a monomorphism. No hypothesis on `p` is needed. -/
theorem hom_ext_of_pullback_map_comp_fromPullbackInvariantPushforward
    {F' : Y'.Sheaf (ModuleCat.{u} k)} {f g : F' ⟶ e.invariantPushforward p hp}
    (h : (Sheaf.pullback _ p).map f ≫ e.fromPullbackInvariantPushforward p hp =
      (Sheaf.pullback _ p).map g ≫ e.fromPullbackInvariantPushforward p hp) :
    f = g := by
  rw [fromPullbackInvariantPushforward_def, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_left_symm] at h
  exact (cancel_mono (e.invariantPushforwardι p hp)).1 ((Equiv.injective _) h)

end Monoid

section Group

variable {K : Type*} [Group K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ Y')
  (hp : ∀ g y, p (ρ g y) = p y)

/-- `fromPullbackInvariantPushforward` is an equivariant morphism, from the structure
`pullbackTrivial` on the pullback, which comes from the trivial action of `K` on `Y'`, to `e`.
The two forms of its equivariance are `.comm g` and `.comm_inv g`. -/
theorem isHom_fromPullbackInvariantPushforward :
    IsHom (pullbackTrivial (e.invariantPushforward p hp) p hp) e
      (e.fromPullbackInvariantPushforward p hp) :=
  .of_pullbackPushforwardUnit_app _ _ _ fun g U ↦ by
    rw [trivial_iso_inv_app, (Sheaf.pullbackPushforwardUnit p _).naturality_assoc,
      Presheaf.pushforward_obj_map,
      (e.fromPullbackInvariantPushforward p hp).hom.naturality_assoc, ← Functor.map_comp]
    -- by invariance, the inverse of the isomorphism of `g` of `e` restricts the images of
    -- invariant sections
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,
      fromPullbackInvariantPushforward_hom_app_pullbackPushforwardUnit_app_apply,
      (e.mem_invariantSubmodule_iff_iso_inv p hp U _).1 (Subtype.property _) g]
    exact congrArg (fun φ ↦ F.obj.map φ _) (Subsingleton.elim _ _)

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. At a
point `y` whose stabilizer acts by the identity on the stalk of `F` at `y`, the map of
`fromPullbackInvariantPushforward` on the stalks at `y` is surjective. -/
theorem stalkFunctor_map_fromPullbackInvariantPushforward_surjective [Finite K] [T2Space Y]
    (hopen : IsOpenMap p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {y : Y}
    (hstab : ∀ {g : K} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    Function.Surjective
      ((Presheaf.stalkFunctor _ y).map (e.fromPullbackInvariantPushforward p hp).hom) := by
  intro x
  obtain ⟨V, hy, t, ht, rfl⟩ :=
    e.exists_mem_invariantSubmodule_germ_eq p hp hopen horb hstab x
  refine ⟨(Sheaf.stalkPullbackIso (ModuleCat k) p (e.invariantPushforward p hp) y).hom
    ((e.invariantPushforward p hp).presheaf.germ V (p y) hy
      ((e.invariantPushforwardObjEquiv p hp V).symm ⟨t, ht⟩)), ?_⟩
  rw [stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ,
    LinearEquiv.apply_symm_apply]

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. If the
stabilizer of every point acts by the identity on the stalk of `F` at that point, then
`fromPullbackInvariantPushforward` is an isomorphism. -/
theorem isIso_fromPullbackInvariantPushforward [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    IsIso (e.fromPullbackInvariantPushforward p hp) :=
  have (y : Y) := (ConcreteCategory.isIso_iff_bijective _).2
    ⟨e.stalkFunctor_map_fromPullbackInvariantPushforward_injective p hp hopen horb y,
      e.stalkFunctor_map_fromPullbackInvariantPushforward_surjective p hp hopen horb hstab⟩
  Presheaf.isIso_of_stalkFunctor_map_iso _

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. If the
stabilizer of every point acts by the identity on the stalk of `F` at that point, then `F` is the
pullback `p^* (p_* F)^K` of its sheaf of invariant sections.
The forward map is `fromPullbackInvariantPushforward` (`pullbackInvariantPushforwardIso_hom`),
described on germs by
`stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ`, and it is
equivariant (`isHom_fromPullbackInvariantPushforward`; `IsHom.inv` for the inverse). -/
noncomputable def pullbackInvariantPushforwardIso [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    (Sheaf.pullback _ p).obj (e.invariantPushforward p hp) ≅ F :=
  have := e.isIso_fromPullbackInvariantPushforward p hp hopen horb hstab
  asIso (e.fromPullbackInvariantPushforward p hp)

/-- The forward map of `pullbackInvariantPushforwardIso` is `fromPullbackInvariantPushforward`. -/
@[simp]
theorem pullbackInvariantPushforwardIso_hom [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    (e.pullbackInvariantPushforwardIso p hp hopen horb hstab).hom =
      e.fromPullbackInvariantPushforward p hp := (rfl)

/-- A triangle identity: for a sheaf `F'` on `Y'`, the pullback along `p` of the unit
`toInvariantPushforwardPullback`, followed by `fromPullbackInvariantPushforward` for the structure
`pullbackTrivial` on `p^* F'`, is the identity of `p^* F'`. -/
@[reassoc (attr := simp)]
theorem pullback_map_toInvariantPushforwardPullback_comp_fromPullbackInvariantPushforward
    (F' : Y'.Sheaf (ModuleCat.{u} k)) :
    (Sheaf.pullback _ p).map (toInvariantPushforwardPullback F' p hp) ≫
        (pullbackTrivial F' p hp).fromPullbackInvariantPushforward p hp = 𝟙 _ := by
  rw [fromPullbackInvariantPushforward_def, ← Adjunction.homEquiv_naturality_left_symm,
    toInvariantPushforwardPullback_comp_invariantPushforwardι, Adjunction.homEquiv_counit,
    Adjunction.left_triangle_components]

variable {F' : Y'.Sheaf (ModuleCat.{u} k)} (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
  (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)

/-- **Descent of an equivariant isomorphism along an orbit map.** Let `p` be an open map onto
`Y'` whose fibres are the `K`-orbits, `F'` a sheaf on `Y'`, and `φ : p^* F' ≅ F` an isomorphism
that is equivariant from the structure `pullbackTrivial` on `p^* F'` to `e`. Then `F'` is
isomorphic to the sheaf `(p_* F)^K` of invariant sections: `F'` is the sheaf of invariant sections
of `p_* p^* F'` (`invariantPushforwardPullbackIso`), which `φ` identifies with `(p_* F)^K`
(`invariantPushforwardMapIso`). Its pullback along `p`, followed by
`fromPullbackInvariantPushforward`, is `φ`
(`pullback_map_invariantPushforwardIsoOfPullbackIso_hom_comp_fromPullbackInvariantPushforward`),
and it is the only isomorphism with this property (`invariantPushforwardIsoOfPullbackIso_eq_iff`).
-/
noncomputable def invariantPushforwardIsoOfPullbackIso (φ : (Sheaf.pullback _ p).obj F' ≅ F)
    (hφ : IsHom (pullbackTrivial F' p hp) e φ.hom) :
    F' ≅ e.invariantPushforward p hp :=
  invariantPushforwardPullbackIso F' p hp hopen hsurj horb ≪≫
    invariantPushforwardMapIso p hp φ hφ

theorem invariantPushforwardIsoOfPullbackIso_def (φ : (Sheaf.pullback _ p).obj F' ≅ F)
    (hφ : IsHom (pullbackTrivial F' p hp) e φ.hom) :
    e.invariantPushforwardIsoOfPullbackIso p hp hopen hsurj horb φ hφ =
      invariantPushforwardPullbackIso F' p hp hopen hsurj horb ≪≫
        invariantPushforwardMapIso p hp φ hφ :=
  (rfl)

/-- The forward map of `invariantPushforwardIsoOfPullbackIso` is the unit
`toInvariantPushforwardPullback` followed by the morphism `invariantPushforwardMap` that `φ`
induces on the sheaves of invariant sections. -/
theorem invariantPushforwardIsoOfPullbackIso_hom (φ : (Sheaf.pullback _ p).obj F' ≅ F)
    (hφ : IsHom (pullbackTrivial F' p hp) e φ.hom) :
    (e.invariantPushforwardIsoOfPullbackIso p hp hopen hsurj horb φ hφ).hom =
      toInvariantPushforwardPullback F' p hp ≫ invariantPushforwardMap p hp φ.hom hφ := by
  rw [invariantPushforwardIsoOfPullbackIso_def, Iso.trans_hom,
    invariantPushforwardPullbackIso_hom, invariantPushforwardMapIso_hom]

/-- On sections, read through `invariantPushforwardObjEquiv`, the isomorphism
`invariantPushforwardIsoOfPullbackIso` sends a section `s` of `F'` over `V` to the image under
`φ` of the pullback of `s` over `p⁻¹ V`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardIsoOfPullbackIso_hom_app_apply
    (φ : (Sheaf.pullback _ p).obj F' ≅ F) (hφ : IsHom (pullbackTrivial F' p hp) e φ.hom)
    (V : Opens Y') (s : F'.obj.obj (op V)) :
    (e.invariantPushforwardObjEquiv p hp V
        ((e.invariantPushforwardIsoOfPullbackIso p hp hopen hsurj horb φ hφ).hom.hom.app
          (op V) s) : F.obj.obj (op ((Opens.map p).obj V))) =
      φ.hom.hom.app (op ((Opens.map p).obj V))
        ((Sheaf.pullbackPushforwardUnit p F').app (op V) s) := by
  rw [invariantPushforwardIsoOfPullbackIso_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    ← invariantPushforwardPullbackIso_hom F' p hp hopen hsurj horb,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackIso_hom_app_apply]

/-- **A descended isomorphism gives back the isomorphism.** The pullback along `p` of
`invariantPushforwardIsoOfPullbackIso`, followed by `fromPullbackInvariantPushforward`, is `φ`.
-/
@[reassoc (attr := simp)]
theorem pullback_map_invariantPushforwardIsoOfPullbackIso_hom_comp_fromPullbackInvariantPushforward
    (φ : (Sheaf.pullback _ p).obj F' ≅ F) (hφ : IsHom (pullbackTrivial F' p hp) e φ.hom) :
    (Sheaf.pullback _ p).map
        (e.invariantPushforwardIsoOfPullbackIso p hp hopen hsurj horb φ hφ).hom ≫
      e.fromPullbackInvariantPushforward p hp = φ.hom := by
  rw [invariantPushforwardIsoOfPullbackIso_hom, Functor.map_comp, Category.assoc,
    pullback_map_invariantPushforwardMap_comp_fromPullbackInvariantPushforward,
    pullback_map_toInvariantPushforwardPullback_comp_fromPullbackInvariantPushforward_assoc]

/-- **A descended isomorphism is characterized by its pullback.** An isomorphism
`ψ : F' ≅ (p_* F)^K` is `invariantPushforwardIsoOfPullbackIso` of `φ` exactly when its pullback
along `p`, followed by `fromPullbackInvariantPushforward`, is `φ`. -/
theorem invariantPushforwardIsoOfPullbackIso_eq_iff (φ : (Sheaf.pullback _ p).obj F' ≅ F)
    (hφ : IsHom (pullbackTrivial F' p hp) e φ.hom) (ψ : F' ≅ e.invariantPushforward p hp) :
    e.invariantPushforwardIsoOfPullbackIso p hp hopen hsurj horb φ hφ = ψ ↔
      (Sheaf.pullback _ p).map ψ.hom ≫ e.fromPullbackInvariantPushforward p hp = φ.hom := by
  refine ⟨?_, fun hψ ↦ Iso.ext
    (e.hom_ext_of_pullback_map_comp_fromPullbackInvariantPushforward p hp ?_)⟩
  · rintro rfl
    simp
  · rw [hψ,
      pullback_map_invariantPushforwardIsoOfPullbackIso_hom_comp_fromPullbackInvariantPushforward]

end Group

end EquivariantStructure

end SymplecticGeometry

end
