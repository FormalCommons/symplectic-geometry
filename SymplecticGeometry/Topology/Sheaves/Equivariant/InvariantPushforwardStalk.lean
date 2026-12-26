/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantGerm
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Topology.Sheaves.Stalks.Support

/-!
# Stalks of the sheaf of invariant sections

Let a group `K` act on a space `Y` by homeomorphisms, through `ρ : K →* (Y ≃ₜ Y)`, and let
`p : Y → Y'` be a continuous open map with `p ∘ ρ g = p` whose fibres are the `K`-orbits. For
`K`-equivariant sheaves of modules on `Y`, this file compares the stalk at `p y` of the sheaf
`(p_* F)^K` of invariant sections with the stalk of `F` at `y`.

An invariant section over `p⁻¹ V` whose germ at `y` is zero vanishes on some open `N ∋ y`; its
restriction to the preimage of the open set `p '' N` is still invariant and vanishes on `N`, whose
translates cover that preimage, so it is zero there
(`EquivariantStructure.eq_zero_of_mem_invariantSubmodule`).
So an invariant section has germ zero at `p y` in `(p_* F)^K` exactly when, read as a section of
`F`, it has germ zero at `y` (`EquivariantStructure.invariantPushforward_germ_eq_zero_iff`).

An equivariant morphism `φ : F₁ ⟶ F₂` commutes with the actions of the stabilizer of `y` on the
stalks at `y` (`EquivariantStructure.IsHom.stalkFunctor_map_comp_stalkAction`). If `φ` is an
isomorphism on the stalk at `y`, and `K` is finite and `Y` Hausdorff, then the induced morphism
`invariantPushforwardMap` is an isomorphism on the stalk at `p y`. It is injective there by the
criterion above. For surjectivity, the germ at `y` of an invariant section of `F₂` is the image of
a germ of `F₁` that the stabilizer fixes, since the stalk map is injective and commutes with the
stabilizer; that germ is the germ of an invariant section of `F₁`
(`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq_of_stalkAction`), and its image under
`φ` has the same germ at `y` as the given section, so the same germ at `p y`. No assumption on the
order of `K` in the ring of coefficients is needed.

Pardon works with equivariant sheaves on spaces with finite group actions in Appendix A of
[Pardon2016].

## Main results

* `SymplecticGeometry.EquivariantStructure.invariantPushforward_germ_eq_zero_iff`: an invariant
  section has germ zero at `p y` exactly when it has germ zero at `y` as a section of `F`.
* `SymplecticGeometry.EquivariantStructure.IsHom.stalkFunctor_map_comp_stalkAction`: an equivariant
  morphism commutes with the actions of the stabilizer on the stalks.
* `SymplecticGeometry.EquivariantStructure.isIso_stalkFunctor_map_invariantPushforwardMap`: if `φ`
  is an isomorphism on the stalk at `y`, the induced morphism of sheaves of invariant sections is
  an isomorphism on the stalk at `p y`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix A
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u v

namespace SymplecticGeometry

namespace EquivariantStructure

section IsHom

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {C : Type v} [Category.{u} C] [Limits.HasColimits.{u} C] {F₁ F₂ : Y.Sheaf C}
  {e₁ : EquivariantStructure ρ F₁} {e₂ : EquivariantStructure ρ F₂} {φ : F₁ ⟶ F₂}

/-- An equivariant morphism commutes with the actions on the stalks at `y` of an element `g` that
fixes `y`. -/
@[reassoc]
theorem IsHom.stalkFunctor_map_comp_stalkAction (hφ : IsHom e₁ e₂ φ) {g : G} {y : Y}
    (hg : ρ g y = y) :
    (Presheaf.stalkFunctor C y).map φ.hom ≫ e₂.stalkAction hg =
      e₁.stalkAction hg ≫ (Presheaf.stalkFunctor C y).map φ.hom := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ g) (ρ g).isInducing _
    fun V hV ↦ ?_
  rw [germ_stalkAction_assoc e₁ hg V hV, Presheaf.stalkFunctor_map_germ, ← hφ.comm_app_assoc,
    ← germ_stalkAction e₂ hg V hV]
  exact Presheaf.stalkFunctor_map_germ_assoc ..

end IsHom

variable {K : Type*} [Group K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ Y')
  (hp : ∀ g y, p (ρ g y) = p y)

/-- Let `p` be an open map whose fibres are the `K`-orbits. An invariant section `d` of `F` over
`p⁻¹ V` whose germ at a point `y` is zero vanishes over the preimage of an open neighbourhood
`W ⊆ V` of `p y`. -/
theorem exists_map_eq_zero_of_germ_eq_zero (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {V : Opens Y'}
    {d : F.obj.obj (op ((Opens.map p).obj V))} (hd : d ∈ e.invariantSubmodule p hp V) {y : Y}
    (hy : y ∈ (Opens.map p).obj V) (h0 : F.presheaf.germ _ y hy d = 0) :
    ∃ (W : Opens Y') (_ : p y ∈ W) (i : W ⟶ V), F.obj.map ((Opens.map p).op.map i.op) d = 0 := by
  obtain ⟨N, iN, hyN, hN⟩ := (Presheaf.germ_eq_zero_iff d hy).1 h0
  let W : Opens Y' := ⟨p '' N, hopen _ N.isOpen⟩
  have hWV : W ≤ V := by
    rintro _ ⟨n, hn, rfl⟩
    exact iN.le hn
  have hNW : N ≤ (Opens.map p).obj W := fun n hn ↦ ⟨n, hn, rfl⟩
  refine ⟨W, ⟨y, hyN, rfl⟩, homOfLE hWV,
    e.eq_zero_of_mem_invariantSubmodule p hp (e.map_mem_invariantSubmodule p hp _ hd) hNW ?_ ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
    -- the two inclusions `N ⊆ p⁻¹ V` are equal
    exact (congrArg (F.obj.map · d) (Subsingleton.elim _ _)).trans hN
  · rintro z ⟨n, hn, hnz⟩
    obtain ⟨g, rfl⟩ := horb n z hnz
    exact ⟨n, hn, g, rfl⟩

/-- Let `p` be an open map whose fibres are the `K`-orbits. An invariant section `s` over `V` has
germ zero at `p y` exactly when, read as a section of `F` over `p⁻¹ V`, it has germ zero at
`y`. -/
theorem invariantPushforward_germ_eq_zero_iff (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {V : Opens Y'} {y : Y} (hy : p y ∈ V)
    (s : (e.invariantPushforward p hp).obj.obj (op V)) :
    (e.invariantPushforward p hp).presheaf.germ V (p y) hy s = 0 ↔
      F.presheaf.germ _ y (Opens.mem_map.2 hy) (e.invariantPushforwardObjEquiv p hp V s) = 0 := by
  constructor
  · intro h0
    obtain ⟨W, iW, hyW, hW⟩ := (Presheaf.germ_eq_zero_iff s hy).1 h0
    have h := e.coe_invariantPushforwardObjEquiv_map_apply p hp iW.op s
    rw [hW, map_zero, Submodule.coe_zero] at h
    rw [← Presheaf.germ_res_apply' F.presheaf ((Opens.map p).op.map iW.op) y
      (Opens.mem_map.2 hyW), ← h, map_zero]
  · intro h0
    obtain ⟨W, hyW, iW, hW⟩ := e.exists_map_eq_zero_of_germ_eq_zero p hp hopen horb
      (e.invariantPushforwardObjEquiv p hp V s).property (Opens.mem_map.2 hy) h0
    have h' :
        e.invariantPushforwardObjEquiv p hp W ((e.invariantPushforward p hp).obj.map iW.op s) = 0 :=
      Subtype.ext ((e.coe_invariantPushforwardObjEquiv_map_apply p hp iW.op s).trans hW)
    exact (Presheaf.germ_eq_zero_iff s hy).2 ⟨W, iW, hyW, (LinearEquiv.map_eq_zero_iff _).1 h'⟩

variable {F₁ F₂ : Y.Sheaf (ModuleCat.{u} k)} {e₁ : EquivariantStructure ρ F₁}
  {e₂ : EquivariantStructure ρ F₂} {φ : F₁ ⟶ F₂}

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. If an
equivariant morphism `φ : F₁ ⟶ F₂` is an isomorphism on the stalk at `y`, then the morphism
`invariantPushforwardMap` that it induces on the sheaves of invariant sections is an isomorphism on
the stalk at `p y`. -/
theorem isIso_stalkFunctor_map_invariantPushforwardMap [Finite K] [T2Space Y]
    (hopen : IsOpenMap p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (hφ : IsHom e₁ e₂ φ) {y : Y}
    [IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map φ.hom)] :
    IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) (p y)).map
      (invariantPushforwardMap p hp φ hφ).hom) := by
  have hbij := (ConcreteCategory.isIso_iff_bijective
    ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map φ.hom)).1 inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero
      ((Presheaf.stalkFunctor (ModuleCat.{u} k) (p y)).map
        (invariantPushforwardMap p hp φ hφ).hom).hom).2 fun x hx ↦ ?_
    obtain ⟨V, hyV, s, rfl⟩ := (e₁.invariantPushforward p hp).presheaf.exists_germ_eq x
    rw [Presheaf.stalkFunctor_map_germ_apply,
      invariantPushforward_germ_eq_zero_iff e₂ p hp hopen horb,
      coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
      ← Presheaf.stalkFunctor_map_germ_apply] at hx
    rw [invariantPushforward_germ_eq_zero_iff e₁ p hp hopen horb]
    exact hbij.1 (hx.trans (map_zero _).symm)
  · intro x
    obtain ⟨V, hyV, u, rfl⟩ := (e₂.invariantPushforward p hp).presheaf.exists_germ_eq x
    let u' := e₂.invariantPushforwardObjEquiv p hp V u
    obtain ⟨a, ha⟩ := hbij.2 (F₂.presheaf.germ _ y (Opens.mem_map.2 hyV) u')
    -- the stabilizer of `y` fixes `a`, since it fixes the germ of `u'`
    have hfix {g : K} (hg : ρ g y = y) : e₁.stalkAction hg a = a := by
      refine hbij.1 ?_
      rw [← ConcreteCategory.comp_apply, ← hφ.stalkFunctor_map_comp_stalkAction hg,
        ConcreteCategory.comp_apply, ha,
        e₂.stalkAction_germ_of_mem_invariantSubmodule p hp hg _ u'.property]
    obtain ⟨V', hyV', t, ht, rfl⟩ :=
      e₁.exists_mem_invariantSubmodule_germ_eq_of_stalkAction p hp hopen horb a hfix
    refine ⟨(e₁.invariantPushforward p hp).presheaf.germ V' (p y) hyV'
      ((e₁.invariantPushforwardObjEquiv p hp V').symm ⟨t, ht⟩), ?_⟩
    rw [Presheaf.stalkFunctor_map_germ_apply]
    -- compare the two invariant sections of `F₂` over `V ⊓ V'`
    have hy : p y ∈ V ⊓ V' := ⟨hyV, hyV'⟩
    rw [← Presheaf.germ_res_apply _ (homOfLE inf_le_right) _ hy,
      ← Presheaf.germ_res_apply _ (homOfLE inf_le_left) _ hy, ← sub_eq_zero, ← map_sub,
      invariantPushforward_germ_eq_zero_iff e₂ p hp hopen horb, map_sub, Submodule.coe_sub,
      coe_invariantPushforwardObjEquiv_map_apply, coe_invariantPushforwardObjEquiv_map_apply,
      coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
      LinearEquiv.apply_symm_apply, map_sub, sub_eq_zero, Presheaf.germ_res_apply',
      Presheaf.germ_res_apply', ← Presheaf.stalkFunctor_map_germ_apply, ha]

end EquivariantStructure

end SymplecticGeometry

end
