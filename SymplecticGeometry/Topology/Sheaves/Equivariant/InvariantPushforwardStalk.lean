/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantGerm
import SymplecticGeometry.Topology.Sheaves.Equivariant.PullbackInvariantPushforward
import SymplecticGeometry.Topology.Sheaves.Stalks.Basic

/-!
# Stalks of the sheaf of invariant sections

Let a group `K` act on a space `Y` by homeomorphisms, through `ρ : K →* (Y ≃ₜ Y)`, and let
`p : Y → Y'` be a continuous open map with `p ∘ ρ g = p` whose fibres are the `K`-orbits. This
file shows that a morphism of `K`-equivariant sheaves of modules on `Y` which is an isomorphism on
the stalk at `y` induces an isomorphism on the stalks at `p y` of the sheaves `(p_* F)^K` of
invariant sections.

Let `φ : F₁ ⟶ F₂` be equivariant and an isomorphism on the stalk at `y`, with `K` finite and `Y`
Hausdorff. The induced morphism `invariantPushforwardMap` is injective on the stalk at `p y`,
since an invariant section has germ zero at `p y` exactly when it has germ zero at `y` as a
section of `F` (`EquivariantStructure.invariantPushforward_germ_eq_zero_iff`). For surjectivity,
the germ at `y` of an invariant section of `F₂` is the image of a germ of `F₁`, which the
stabilizer of `y` fixes because the stalk map is injective and commutes with the stabilizer
(`EquivariantStructure.IsHom.stalkFunctor_map_comp_stalkAction`); that germ is the germ of an
invariant section of `F₁`
(`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq_of_stalkAction`), and its image under
`φ` has the same germ at `y` as the given section, so the same germ at `p y`. No assumption on the
order of `K` in the ring of coefficients is needed.

For a closed map `p`, with no assumption on `K` or on the fibres, the stalk of `(p_* F)^K` at a
point vanishes when the stalks of `F` vanish along the fibre over it: the inclusion of the
invariant sections into `p_* F` is injective on stalks, and the stalk of `p_* F` there vanishes
by `TopCat.Sheaf.isZero_stalk_pushforward_of_isClosedMap`.

Pardon works with equivariant sheaves on spaces with finite group actions in Appendix A of
[Pardon2016].

## Main results

* `SymplecticGeometry.EquivariantStructure.isIso_stalkFunctor_map_invariantPushforwardMap`: if `φ`
  is an isomorphism on the stalk at `y`, the induced morphism of sheaves of invariant sections is
  an isomorphism on the stalk at `p y`.
* `SymplecticGeometry.EquivariantStructure.isZero_stalk_invariantPushforward_of_isClosedMap`: for
  a closed map `p`, the stalk of the sheaf of invariant sections at `x` vanishes when the stalks
  of `F` vanish at every point of `p⁻¹ x`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix A
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {K : Type*} [Group K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  (p : Y ⟶ Y') (hp : ∀ g y, p (ρ g y) = p y) {F₁ F₂ : Y.Sheaf (ModuleCat.{u} k)}
  {e₁ : EquivariantStructure ρ F₁} {e₂ : EquivariantStructure ρ F₂} {φ : F₁ ⟶ F₂}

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

section IsClosedMap

variable {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F)

/-- For a closed map `p`, the stalk of the sheaf of invariant sections at `x` vanishes once the
stalks of `F` vanish at every point of the fibre `p⁻¹ x`. The inclusion into `p_* F` is injective
on stalks, and the stalk of `p_* F` at `x` vanishes
(`TopCat.Sheaf.isZero_stalk_pushforward_of_isClosedMap`). -/
theorem isZero_stalk_invariantPushforward_of_isClosedMap (hpc : IsClosedMap p) {x : Y'}
    (hF : ∀ y, p y = x → Limits.IsZero (F.presheaf.stalk y)) :
    Limits.IsZero ((e.invariantPushforward p hp).presheaf.stalk x) := by
  have : Subsingleton ((Presheaf.stalkFunctor (ModuleCat k) x).obj
      ((Sheaf.pushforward _ p).obj F).presheaf) :=
    ModuleCat.subsingleton_of_isZero (Sheaf.isZero_stalk_pushforward_of_isClosedMap p hpc F hF)
  have : Subsingleton ((e.invariantPushforward p hp).presheaf.stalk x) :=
    (Presheaf.stalkFunctor_map_injective_of_app_injective
      (f := (e.invariantPushforwardι p hp).hom)
      (fun U ↦ e.invariantPushforwardι_hom_app_injective p hp U) x).subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end IsClosedMap

end EquivariantStructure

end SymplecticGeometry

end
