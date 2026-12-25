/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Descent
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk
import SymplecticGeometry.Topology.Sheaves.Equivariant.Averaging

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

When moreover `K` is finite, `Y` is Hausdorff, and the stabilizer of each point `y` has an order
invertible in `k` and acts by the identity on the stalk of `F` at `y`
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
* `SymplecticGeometry.EquivariantStructure.isHom_fromPullbackInvariantPushforward`: it is an
  equivariant morphism (`EquivariantStructure.IsHom`).
* `stalkFunctor_map_fromPullbackInvariantPushforward_injective` and
  `mono_fromPullbackInvariantPushforward`: for an open map whose fibres are the orbits, the
  morphism is injective on stalks and a monomorphism.
* `stalkFunctor_map_fromPullbackInvariantPushforward_surjective` and
  `isIso_fromPullbackInvariantPushforward`: when moreover `K` is finite, `Y` is Hausdorff and the
  stabilizers act trivially on the stalks, with orders invertible in `k`, it is onto on stalks and
  an isomorphism.
* `SymplecticGeometry.EquivariantStructure.pullbackInvariantPushforwardIso`: the isomorphism
  `p^* (p_* F)^K ≅ F` in that case, with `pullbackInvariantPushforwardIso_hom` and its
  equivariance `isHom_pullbackInvariantPushforwardIso_hom`.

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

/-- For an open map `p` whose fibres are the `K`-orbits, an invariant section `t` over `V` whose
image in `F` over `p⁻¹ V` has zero germ at a point `y` has zero germ at `p y`: it vanishes near
`y`, hence by invariance near every point of the orbit of `y`, hence over the image of a
neighbourhood of `y`, which is open. -/
theorem germ_eq_zero_of_germ_invariantPushforwardObjEquiv_eq_zero (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (V : Opens Y') (y : Y) (hy : p y ∈ V)
    (t : (e.invariantPushforward p hp).obj.obj (op V))
    (h : F.presheaf.germ ((Opens.map p).obj V) y (Opens.mem_map.2 hy)
      (e.invariantPushforwardObjEquiv p hp V t : F.obj.obj (op ((Opens.map p).obj V))) = 0) :
    (e.invariantPushforward p hp).presheaf.germ V (p y) hy t = 0 := by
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
  exact e.germ_eq_zero_of_germ_invariantPushforwardObjEquiv_eq_zero p hp hopen horb V y hy t hx

/-- For an open map `p` whose fibres are the `K`-orbits, `fromPullbackInvariantPushforward` is a
monomorphism of sheaves. -/
theorem mono_fromPullbackInvariantPushforward (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) :
    Mono (e.fromPullbackInvariantPushforward p hp) :=
  have (y : Y) := ConcreteCategory.mono_of_injective _
    (e.stalkFunctor_map_fromPullbackInvariantPushforward_injective p hp hopen horb y)
  Presheaf.mono_of_stalk_mono _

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
point `y` whose stabilizer has an order invertible in `k` and acts by the identity on the stalk of
`F` at `y`, the map of `fromPullbackInvariantPushforward` on the stalks at `y` is surjective. -/
theorem stalkFunctor_map_fromPullbackInvariantPushforward_surjective [Finite K] [T2Space Y]
    (hopen : IsOpenMap p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {y : Y}
    (hunit : IsUnit (Nat.card {g : K // ρ g y = y} : k))
    (hstab : ∀ {g : K} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    Function.Surjective
      ((Presheaf.stalkFunctor _ y).map (e.fromPullbackInvariantPushforward p hp).hom) := by
  intro x
  obtain ⟨V, hy, t, ht, rfl⟩ :=
    e.exists_mem_invariantSubmodule_germ_eq p hp hopen horb hunit hstab x
  refine ⟨(Sheaf.stalkPullbackIso (ModuleCat k) p (e.invariantPushforward p hp) y).hom
    ((e.invariantPushforward p hp).presheaf.germ V (p y) hy
      ((e.invariantPushforwardObjEquiv p hp V).symm ⟨t, ht⟩)), ?_⟩
  rw [stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ,
    LinearEquiv.apply_symm_apply]

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. If the
stabilizer of every point has an order invertible in `k` and acts by the identity on the stalk of
`F` at that point, then `fromPullbackInvariantPushforward` is an isomorphism. -/
theorem isIso_fromPullbackInvariantPushforward [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hunit : ∀ y, IsUnit (Nat.card {g : K // ρ g y = y} : k))
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    IsIso (e.fromPullbackInvariantPushforward p hp) :=
  have (y : Y) := (ConcreteCategory.isIso_iff_bijective _).2
    ⟨e.stalkFunctor_map_fromPullbackInvariantPushforward_injective p hp hopen horb y,
      e.stalkFunctor_map_fromPullbackInvariantPushforward_surjective p hp hopen horb (hunit y)
        hstab⟩
  Presheaf.isIso_of_stalkFunctor_map_iso _

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. If the
stabilizer of every point has an order invertible in `k` and acts by the identity on the stalk of
`F` at that point, then `F` is the pullback `p^* (p_* F)^K` of its sheaf of invariant sections.
The forward map is `fromPullbackInvariantPushforward` (`pullbackInvariantPushforwardIso_hom`),
described on germs by
`stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ`, and it is
equivariant (`isHom_pullbackInvariantPushforwardIso_hom`). -/
noncomputable def pullbackInvariantPushforwardIso [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hunit : ∀ y, IsUnit (Nat.card {g : K // ρ g y = y} : k))
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    (Sheaf.pullback _ p).obj (e.invariantPushforward p hp) ≅ F :=
  have := e.isIso_fromPullbackInvariantPushforward p hp hopen horb hunit hstab
  asIso (e.fromPullbackInvariantPushforward p hp)

/-- The forward map of `pullbackInvariantPushforwardIso` is `fromPullbackInvariantPushforward`. -/
@[simp]
theorem pullbackInvariantPushforwardIso_hom [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hunit : ∀ y, IsUnit (Nat.card {g : K // ρ g y = y} : k))
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    (e.pullbackInvariantPushforwardIso p hp hopen horb hunit hstab).hom =
      e.fromPullbackInvariantPushforward p hp := (rfl)

/-- The isomorphism `pullbackInvariantPushforwardIso` is equivariant, from the structure
`pullbackTrivial` on the pullback, which comes from the trivial action of `K` on `Y'`, to `e`.
Its inverse is then equivariant too (`IsHom.inv`). -/
theorem isHom_pullbackInvariantPushforwardIso_hom [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hunit : ∀ y, IsUnit (Nat.card {g : K // ρ g y = y} : k))
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) :
    IsHom (pullbackTrivial (e.invariantPushforward p hp) p hp) e
      (e.pullbackInvariantPushforwardIso p hp hopen horb hunit hstab).hom := by
  rw [pullbackInvariantPushforwardIso_hom]
  exact e.isHom_fromPullbackInvariantPushforward p hp

end Group

end EquivariantStructure

end SymplecticGeometry

end
