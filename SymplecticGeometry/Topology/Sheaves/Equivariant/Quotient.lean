/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Descent
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pushforward
import SymplecticGeometry.CategoryTheory.Sites.Sheaf

/-!
# Invariant pushforward of a pullback along a quotient map

Let `π : G →* G'` be a surjective hom of groups acting on spaces `Y` and `Y'`, through
`ρ : G →* (Y ≃ₜ Y)` and `ρ' : G' →* (Y' ≃ₜ Y')`, and let `p : Y ⟶ Y'` be a map with
`p ∘ ρ g = ρ' (π g) ∘ p`. A `G'`-equivariant sheaf of modules `F'` on `Y'` restricts to a
`G`-equivariant sheaf for the action `ρ' ∘ π` (`EquivariantStructure.comap`, in
`SymplecticGeometry.Topology.Sheaves.Equivariant.Basic`), so its pullback
`p^* F'` is `G`-equivariant (`EquivariantStructure.pullback`). For a map `q : Y' ⟶ X` with
`q ∘ ρ' g' = q`, the unit `F' ⟶ p_* p^* F'` maps the `G'`-invariant sections of `q_* F'` to
`G`-invariant sections of `(q ∘ p)_* p^* F'`
(`EquivariantStructure.toInvariantPushforwardPullbackComp`).

When `p` is moreover a surjective open map whose fibres are the orbits of the kernel of `π`, for
instance a surjective local homeomorphism (`IsLocalHomeomorph.isOpenMap`), this morphism is an
isomorphism (`EquivariantStructure.invariantPushforwardPullbackCompIso`). Injectivity holds since
the unit is injective for a surjective `p` (`TopCat.Sheaf.pullbackPushforwardUnit_app_injective`).
A `G`-invariant section of `p^* F'` is in particular invariant under the kernel of `π`, so it is
the image under the unit of a section of `F'`, by the descent along `p`
(`EquivariantStructure.toInvariantPushforwardPullback_hom_app_bijective`); since `π` is onto, that
section is `G'`-invariant.

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.toInvariantPushforwardPullbackComp`: the unit, as a
  morphism from the `G'`-invariant pushforward of `F'` along `q` to the `G`-invariant pushforward
  of `p^* F'` along `p ≫ q`. It is the lift (`TopCat.Sheaf.fixedPointsLift`) of the pushforward
  along `q` of the unit, as `toInvariantPushforwardPullbackComp_comp_invariantPushforwardι` says.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackCompIso`: for a quotient
  map `p` as above, this morphism is an isomorphism.
* `coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply`: on
  sections, the isomorphism sends an invariant section of `F'` over `q⁻¹ U` to its pullback
  along `p`.
* `toInvariantPushforwardPullbackComp_comp_toInvariantPushforwardPullbackComp` and
  `invariantPushforwardPullbackCompIso_trans_invariantPushforwardPullbackCompIso`: for maps
  `p : Y ⟶ Y'` and `p' : Y' ⟶ Y''`, equivariant along `π : G →* G'` and `π' : G' →* G''`, the
  morphism for `p'` followed by that for `p` is the morphism for `p ≫ p'` followed by the map of
  invariant pushforwards that the equivariant identification `(p ≫ p')^* F'' ≅ p^* p'^* F''`
  induces (`EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq`). On sections both send an
  invariant section to its pullback along `p ≫ p'`, by
  `TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app`. The
  hypotheses of the isomorphism for `p ≫ p'` follow from those for `p` and `p'`
  (`TopCat.exists_comp_apply_eq_one_of_comp_apply_eq` for the fibres).
* `toInvariantPushforwardPullbackComp_comp_invariantPushforwardMap` and
  `invariantPushforwardPullbackCompIso_trans_invariantPushforwardMapIso`: both are natural in the
  equivariant sheaf `F'`, for the maps of invariant pushforwards
  (`EquivariantStructure.invariantPushforwardMap`) that an equivariant morphism `F' ⟶ F''` and
  its pullback along `p` induce. This is the naturality of the unit of `p^* ⊣ p_*`.
* `toInvariantPushforwardPullbackComp_pullbackPushforwardBaseChange`: for a square
  `p₀ ≫ i' = i ≫ p` of equivariant maps and a map `j` with `q₀ ≫ j = i' ≫ q`, the
  pushforward along `j` of the morphism for `p₀` on `F₀` is the morphism for `p` on `i'_* F₀`
  followed by the map that the base change morphism `p^* i'_* F₀ ⟶ i_* p₀^* F₀` induces on
  invariants (`EquivariantStructure.IsHom.comap_pullbackPushforwardBaseChange_app`), through the
  identifications `EquivariantStructure.invariantPushforwardPushforwardIsoOfComm`. On sections
  both send an invariant section of `F₀` to its pullback along `p₀`, restricted, by
  `TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app` and
  the naturality of the unit.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

section Quotient

variable {G G' : Type*} [Group G] [Group G'] {Y Y' X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {ρ' : G' →* (Y' ≃ₜ Y')} {k : Type u} [Ring k] {F' : Y'.Sheaf (ModuleCat.{u} k)}
  (e' : EquivariantStructure ρ' F') (π : G →* G') (p : Y ⟶ Y')
  (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) (q : Y' ⟶ X) (hq : ∀ g y, q (ρ' g y) = q y)

/-- The image under the unit `F' ⟶ p_* p^* F'` of a `G'`-invariant section of `F'` over `q⁻¹ V`
is a `G`-invariant section of `p^* F'` over `(p ≫ q)⁻¹ V`. -/
theorem pullbackPushforwardUnit_app_mem_invariantSubmodule {V : Opens X}
    {t : F'.obj.obj (op ((Opens.map q).obj V))} (ht : t ∈ e'.invariantSubmodule q hq V) :
    ((Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V)) t :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) ∈
      ((e'.comap π).pullback p hp).invariantSubmodule (p ≫ q)
        (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) V := by
  refine (mem_invariantSubmodule_iff_iso_inv _ _ _ V _).2 fun g ↦ ?_
  have hu := ConcreteCategory.congr_hom
    (pullbackPushforwardUnit_app_comp_pullback_iso_inv_app (e'.comap π) p hp g
      ((Opens.map q).obj V)) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    comap_iso] at hu
  refine hu.trans ?_
  rw [(mem_invariantSubmodule_iff_iso_inv e' q hq V t).1 ht (π g), NatTrans.naturality_apply,
    Presheaf.pushforward_obj_map, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  -- morphisms between two opens are equal by proof irrelevance
  rfl

/-- For a surjective `π` and a surjective `p`, a section of `F'` over `q⁻¹ V` whose image under
the unit `F' ⟶ p_* p^* F'` is `G`-invariant is `G'`-invariant. -/
theorem mem_invariantSubmodule_of_pullbackPushforwardUnit_app_mem
    (hπ : Function.Surjective π) (hsurj : Function.Surjective p) {V : Opens X}
    {t : F'.obj.obj (op ((Opens.map q).obj V))}
    (ht : ((Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V)) t :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) ∈
      ((e'.comap π).pullback p hp).invariantSubmodule (p ≫ q)
        (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) V) :
    t ∈ e'.invariantSubmodule q hq V := by
  rw [mem_invariantSubmodule_iff_iso_inv]
  intro g'
  obtain ⟨g, rfl⟩ := hπ g'
  have h := (mem_invariantSubmodule_iff_iso_inv _ _ _ V _).1 ht g
  have hu := ConcreteCategory.congr_hom
    (pullbackPushforwardUnit_app_comp_pullback_iso_inv_app (e'.comap π) p hp g
      ((Opens.map q).obj V)) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    comap_iso] at hu
  replace h := hu.symm.trans h
  apply Sheaf.pullbackPushforwardUnit_app_injective hsurj F'
  apply (ConcreteCategory.bijective_of_isIso (((Sheaf.pullback _ p).obj F').obj.map
    (eqToHom (congrArg op (map_map_actionHom_obj p hp g ((Opens.map q).obj V)))))).injective
  -- `refine`, not `rw`: `h` is stated for `actionHom (ρ'.comp π) g` and the goal for
  -- `actionHom ρ' (π g)`, which agree but not reducibly
  refine h.trans ?_
  rw [NatTrans.naturality_apply, Presheaf.pushforward_obj_map,
    ← ConcreteCategory.comp_apply (((Sheaf.pullback _ p).obj F').presheaf.map _),
    ← Functor.map_comp]
  -- morphisms between two opens are equal by proof irrelevance
  rfl

/-- On the kernel of `π`, the action on the pullback `p^* F'` is the one that the trivial
equivariant structure of `F'` gives (`EquivariantStructure.pullbackTrivial`). -/
theorem pullbackAction_comap_ker (x : π.ker) :
    (e'.comap π).pullbackAction p hp (x : G) =
      (trivial (1 : π.ker →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullbackAction p
        (apply_eq_one_apply_of_apply_eq p (apply_ker_apply_eq_of_semiconj hp)) x := by
  have ht : (e'.comap π).pullbackActionTranspose p hp (x : G) =
      (trivial (1 : π.ker →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullbackActionTranspose p
        (apply_eq_one_apply_of_apply_eq p (apply_ker_apply_eq_of_semiconj hp)) x := by
    refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
    rw [pullbackActionTranspose_app, pullbackActionTranspose_app, trivial_iso_inv_app, comap_iso,
      e'.iso_inv_app_of_eq_one (MonoidHom.mem_ker.1 x.property)]
    -- `refine`: the unit is taken at the preimage under `actionHom (ρ'.comp π) x` and the
    -- section map of `F'` lands in the preimage under `actionHom ρ' (π x)`; the two agree, but
    -- not reducibly, so `rw` cannot apply the naturality of the unit
    refine ((Sheaf.pullbackPushforwardUnit p F').naturality_assoc _ _).trans
      (Eq.trans ?_ ((Sheaf.pullbackPushforwardUnit p F').naturality_assoc _ _).symm)
    rw [Presheaf.pushforward_obj_map, Presheaf.pushforward_obj_map, ← Functor.map_comp]
    -- morphisms between two opens are equal by proof irrelevance
    exact congrArg (CategoryStruct.comp _) ((((Sheaf.pullback _ p).obj F').presheaf.congr_map
      (Subsingleton.elim _ _)).trans (Functor.map_comp _ _ _))
  rw [pullbackAction_def, pullbackAction_def]
  exact congrArg _ (congrArg _ ht)

/-- A `G`-invariant section of `p^* F'` over `(p ≫ q)⁻¹ V` is invariant under the kernel of `π`,
for the equivariant structure `pullbackTrivial` of the descent along `p`. -/
theorem mem_invariantSubmodule_pullbackTrivial_of_mem {V : Opens X}
    {s : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))}
    (hs : s ∈ ((e'.comap π).pullback p hp).invariantSubmodule (p ≫ q)
      (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) V) :
    s ∈ (pullbackTrivial F' p (apply_ker_apply_eq_of_semiconj hp)).invariantSubmodule p
      (apply_ker_apply_eq_of_semiconj hp) ((Opens.map q).obj V) := by
  refine (mem_invariantSubmodule_iff_iso_inv _ _ _ _ _).2 fun x ↦ ?_
  have h := (mem_invariantSubmodule_iff_iso_inv _ _ _ V _).1 hs x
  rw [pullback_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app,
    pullbackAction_comap_ker] at h
  rw [pullback_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app]
  exact h

/-- The inclusion of the `G'`-invariant sections of `q_* F'`, followed by the pushforward along
`q` of the unit `F' ⟶ p_* p^* F'`, read in `(p ≫ q)_* p^* F'`: over `(p ≫ q)⁻¹ V = p⁻¹ (q⁻¹ V)`,
it maps an invariant section of `F'` over `q⁻¹ V` to its image under the unit. -/
theorem pushforwardObjObjIso_hom_invariantPushforwardι_comp_map_unit_hom_app_apply
    (V : Opens X) (s : (e'.invariantPushforward q hq).obj.obj (op V)) :
    (Sheaf.pushforwardObjObjIso (p ≫ q) ((Sheaf.pullback _ p).obj F') V).hom
        ((e'.invariantPushforwardι q hq ≫
          (Sheaf.pushforward _ q).map ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F') ≫
            (Sheaf.pushforwardComp _ p q).inv.app _).hom.app (op V) s) =
      (Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V))
        (e'.invariantPushforwardObjEquiv q hq V s) := by
  have h := Sheaf.pushforward_map_comp_pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom
    p q ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F') V
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply _ (Sheaf.pushforwardObjObjIso (p ≫ q) _ V).hom,
    coe_invariantPushforwardObjEquiv_apply, ← ConcreteCategory.comp_apply]
  refine (ConcreteCategory.congr_hom h _).trans ?_
  rw [Sheaf.pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom]
  exact ConcreteCategory.comp_apply _ _ _

/-- The pushforward along `q` of the unit `F' ⟶ p_* p^* F'`, on the `G'`-invariant sections of
`q_* F'`, is fixed by the action of every `g` on `(p ≫ q)_* p^* F'`, for the equivariant
structure on `p^* F'` pulled back from the restriction of that of `F'` along `π`. -/
theorem invariantPushforwardι_comp_map_unit_hom_comp_pushforwardAction (g : G) :
    (e'.invariantPushforwardι q hq ≫
        (Sheaf.pushforward _ q).map ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F') ≫
          (Sheaf.pushforwardComp _ p q).inv.app _).hom ≫
        ((e'.comap π).pullback p hp).pushforwardAction (p ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) g =
      (e'.invariantPushforwardι q hq ≫
        (Sheaf.pushforward _ q).map ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F') ≫
          (Sheaf.pushforwardComp _ p q).inv.app _).hom := by
  ext ⟨V⟩ s
  -- the section is the image under the inclusion of an invariant section of `(p ≫ q)_* p^* F'`
  have hs : (e'.invariantPushforwardι q hq ≫
      (Sheaf.pushforward _ q).map ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F') ≫
        (Sheaf.pushforwardComp _ p q).inv.app _).hom.app (op V) s =
      (((e'.comap π).pullback p hp).invariantPushforwardι (p ≫ q)
        (comp_apply_eq_of_semiconj_of_apply_eq π hp hq)).hom.app (op V)
        ((((e'.comap π).pullback p hp).invariantPushforwardObjEquiv (p ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) V).symm
          ⟨_, pullbackPushforwardUnit_app_mem_invariantSubmodule e' π p hp q hq
            (e'.invariantPushforwardObjEquiv q hq V s).property⟩) := by
    apply (ConcreteCategory.bijective_of_isIso
      (Sheaf.pushforwardObjObjIso (p ≫ q) _ V).hom).injective
    rw [pushforwardObjObjIso_hom_invariantPushforwardι_comp_map_unit_hom_app_apply]
    exact
      pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_invariantPushforwardObjEquiv_symm_apply
        (e := (e'.comap π).pullback p hp) (p ≫ q)
        (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) V ⟨_, _⟩
        |>.symm
  rw [NatTrans.comp_app_apply, hs, ← NatTrans.comp_app_apply, invariantPushforwardι_hom_comp]

/-- The unit `F' ⟶ p_* p^* F'`, as a morphism from the sheaf of `G'`-invariant sections of `q_* F'`
to the sheaf of `G`-invariant sections of `(p ≫ q)_* p^* F'`, for the equivariant structure on
`p^* F'` pulled back from the restriction of that of `F'` along `π`: the lift into the invariant
sections of the pushforward along `q` of the unit. -/
noncomputable def toInvariantPushforwardPullbackComp :
    e'.invariantPushforward q hq ⟶ ((e'.comap π).pullback p hp).invariantPushforward (p ≫ q)
      (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) :=
  Sheaf.fixedPointsLift (e'.invariantPushforwardι q hq ≫
      (Sheaf.pushforward _ q).map ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F') ≫
        (Sheaf.pushforwardComp _ p q).inv.app _)
    (invariantPushforwardι_comp_map_unit_hom_comp_pushforwardAction e' π p hp q hq)

theorem toInvariantPushforwardPullbackComp_def :
    toInvariantPushforwardPullbackComp e' π p hp q hq =
      Sheaf.fixedPointsLift (e'.invariantPushforwardι q hq ≫
          (Sheaf.pushforward _ q).map ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F') ≫
            (Sheaf.pushforwardComp _ p q).inv.app _)
        (invariantPushforwardι_comp_map_unit_hom_comp_pushforwardAction e' π p hp q hq) := (rfl)

/-- Followed by the inclusion of the invariant sections into `(p ≫ q)_* p^* F'`,
`toInvariantPushforwardPullbackComp` is the inclusion of the invariant sections into `q_* F'`
followed by the pushforward along `q` of the unit `F' ⟶ p_* p^* F'`. -/
@[reassoc (attr := simp)]
theorem toInvariantPushforwardPullbackComp_comp_invariantPushforwardι :
    toInvariantPushforwardPullbackComp e' π p hp q hq ≫
        ((e'.comap π).pullback p hp).invariantPushforwardι (p ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) =
      e'.invariantPushforwardι q hq ≫
        (Sheaf.pushforward _ q).map ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F') ≫
          (Sheaf.pushforwardComp _ p q).inv.app _ := by
  simp only [toInvariantPushforwardPullbackComp_def, invariantPushforwardι_def]
  exact Sheaf.fixedPointsLift_comp_fixedPointsι _ _

/-- On sections, read through `invariantPushforwardObjEquiv` on both sides,
`toInvariantPushforwardPullbackComp` sends an invariant section of `F'` over `q⁻¹ V` to its image
under the unit `F' ⟶ p_* p^* F'`, its pullback over `p⁻¹ (q⁻¹ V)`. -/
theorem coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply
    (V : Opens X) (s : (e'.invariantPushforward q hq).obj.obj (op V)) :
    ((((e'.comap π).pullback p hp).invariantPushforwardObjEquiv (p ≫ q)
        (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) V)
        ((toInvariantPushforwardPullbackComp e' π p hp q hq).hom.app (op V) s) :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) =
      (Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V))
        (e'.invariantPushforwardObjEquiv q hq V s) := by
  rw [coe_invariantPushforwardObjEquiv_apply, ← NatTrans.comp_app_apply,
    ← ObjectProperty.FullSubcategory.comp_hom,
    toInvariantPushforwardPullbackComp_comp_invariantPushforwardι]
  exact pushforwardObjObjIso_hom_invariantPushforwardι_comp_map_unit_hom_app_apply e' p q hq V s

/-- For a surjective `π` and a surjective open map `p` whose fibres are the orbits of the kernel
of `π`, `toInvariantPushforwardPullbackComp` is bijective on sections. -/
theorem toInvariantPushforwardPullbackComp_hom_app_bijective (hπ : Function.Surjective π)
    (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) (V : Opens X) :
    Function.Bijective ((toInvariantPushforwardPullbackComp e' π p hp q hq).hom.app (op V)) := by
  refine ⟨fun a b h ↦ ?_, fun u ↦ ?_⟩
  · apply (e'.invariantPushforwardObjEquiv q hq V).injective
    ext1
    apply Sheaf.pullbackPushforwardUnit_app_injective hsurj F'
    rw [← coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply e' π p
        hp q hq V a,
      ← coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply e' π p
        hp q hq V b, h]
  set s := ((e'.comap π).pullback p hp).invariantPushforwardObjEquiv (p ≫ q)
    (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) V u
  have horb' : ∀ y z, p y = p z → ∃ g : π.ker, (ρ.comp π.ker.subtype) g y = z := fun y z h ↦ by
    obtain ⟨g, hg, rfl⟩ := horb y z h
    exact ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨t, ht⟩ := (toInvariantPushforwardPullback_hom_app_bijective F' p
    (apply_ker_apply_eq_of_semiconj hp) hopen hsurj horb' ((Opens.map q).obj V)).2
      (((pullbackTrivial F' p (apply_ker_apply_eq_of_semiconj hp)).invariantPushforwardObjEquiv p
        (apply_ker_apply_eq_of_semiconj hp) ((Opens.map q).obj V)).symm
          ⟨(s : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))),
            mem_invariantSubmodule_pullbackTrivial_of_mem e' π p hp q hq s.property⟩)
  have hts : ((Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V)) t :
      ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) = s.val := by
    rw [← coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullback_hom_app_apply F' p
      (apply_ker_apply_eq_of_semiconj hp), ht,
      LinearEquiv.apply_symm_apply]
  have htm : t ∈ e'.invariantSubmodule q hq V :=
    mem_invariantSubmodule_of_pullbackPushforwardUnit_app_mem e' π p hp q hq hπ hsurj
      (hts ▸ s.property)
  refine ⟨(e'.invariantPushforwardObjEquiv q hq V).symm ⟨t, htm⟩,
    (((e'.comap π).pullback p hp).invariantPushforwardObjEquiv _ _ V).injective (Subtype.ext ?_)⟩
  rw [coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply,
    LinearEquiv.apply_symm_apply]
  exact hts

/-- For a surjective `π` and a surjective open map `p` whose fibres are the orbits of the kernel
of `π`, the sheaf of `G'`-invariant sections of `q_* F'` is the sheaf of `G`-invariant sections of
`(p ≫ q)_* p^* F'`, for the equivariant structure on `p^* F'` pulled back from the restriction of
that of `F'` along `π`; the isomorphism is the unit `F' ⟶ p_* p^* F'` on sections. -/
noncomputable def invariantPushforwardPullbackCompIso (hπ : Function.Surjective π)
    (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) :
    e'.invariantPushforward q hq ≅ ((e'.comap π).pullback p hp).invariantPushforward (p ≫ q)
      (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) :=
  have : IsIso (toInvariantPushforwardPullbackComp e' π p hp q hq) :=
    Sheaf.isIso_of_bijective_app _ fun V ↦
      toInvariantPushforwardPullbackComp_hom_app_bijective e' π p hp q hq hπ hopen hsurj horb
        V.unop
  asIso (toInvariantPushforwardPullbackComp e' π p hp q hq)

/-- The forward map of `invariantPushforwardPullbackCompIso` is
`toInvariantPushforwardPullbackComp`. -/
@[simp]
theorem invariantPushforwardPullbackCompIso_hom (hπ : Function.Surjective π)
    (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) :
    (invariantPushforwardPullbackCompIso e' π p hp q hq hπ hopen hsurj horb).hom =
      toInvariantPushforwardPullbackComp e' π p hp q hq := (rfl)

/-- On sections, read through `invariantPushforwardObjEquiv` on both sides, the isomorphism
`invariantPushforwardPullbackCompIso` sends an invariant section of `F'` over `q⁻¹ V` to its
pullback over `p⁻¹ (q⁻¹ V)`, its image under the unit `F' ⟶ p_* p^* F'`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply
    (hπ : Function.Surjective π) (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) (V : Opens X)
    (s : (e'.invariantPushforward q hq).obj.obj (op V)) :
    ((((e'.comap π).pullback p hp).invariantPushforwardObjEquiv (p ≫ q)
        (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) V)
        ((invariantPushforwardPullbackCompIso e' π p hp q hq hπ hopen hsurj horb).hom.hom.app
          (op V) s) :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) =
      (Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V))
        (e'.invariantPushforwardObjEquiv q hq V s) := by
  rw [invariantPushforwardPullbackCompIso_hom]
  exact coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply e' π p hp
    q hq V s

section Naturality

variable {F'' : Y'.Sheaf (ModuleCat.{u} k)} {e'' : EquivariantStructure ρ' F''}

/-- `toInvariantPushforwardPullbackComp` is natural in the equivariant sheaf: for an equivariant
morphism `φ : F' ⟶ F''`, it intertwines the map of `G'`-invariant pushforwards along `q` induced
by `φ` with the map of `G`-invariant pushforwards along `p ≫ q` induced by the pullback `p^* φ`. -/
@[reassoc]
theorem toInvariantPushforwardPullbackComp_comp_invariantPushforwardMap {φ : F' ⟶ F''}
    (hφ : IsHom e' e'' φ) :
    toInvariantPushforwardPullbackComp e' π p hp q hq ≫
        invariantPushforwardMap (p ≫ q) (comp_apply_eq_of_semiconj_of_apply_eq π hp hq)
          ((Sheaf.pullback _ p).map φ) ((hφ.comap π).pullback p hp) =
      invariantPushforwardMap q hq φ hφ ≫ toInvariantPushforwardPullbackComp e'' π p hp q hq := by
  rw [← cancel_mono (((e''.comap π).pullback p hp).invariantPushforwardι (p ≫ q)
    (comp_apply_eq_of_semiconj_of_apply_eq π hp hq))]
  simp only [Category.assoc, invariantPushforwardMap_comp_invariantPushforwardι,
    toInvariantPushforwardPullbackComp_comp_invariantPushforwardι,
    toInvariantPushforwardPullbackComp_comp_invariantPushforwardι_assoc,
    invariantPushforwardMap_comp_invariantPushforwardι_assoc]
  congr 1
  rw [← Sheaf.pushforwardComp_inv_naturality, ← Functor.map_comp_assoc,
    Adjunction.unit_naturality, Functor.map_comp_assoc]

/-- `invariantPushforwardPullbackCompIso` is natural in the equivariant sheaf: for an equivariant
isomorphism `φ : F' ≅ F''`, it intertwines the isomorphism of `G'`-invariant pushforwards along `q`
induced by `φ` with the isomorphism of `G`-invariant pushforwards along `p ≫ q` induced by the
pullback `p^* φ`. -/
theorem invariantPushforwardPullbackCompIso_trans_invariantPushforwardMapIso
    (hπ : Function.Surjective π) (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) (φ : F' ≅ F'')
    (hφ : IsHom e' e'' φ.hom) :
    invariantPushforwardPullbackCompIso e' π p hp q hq hπ hopen hsurj horb ≪≫
        invariantPushforwardMapIso (p ≫ q) (comp_apply_eq_of_semiconj_of_apply_eq π hp hq)
          ((Sheaf.pullback _ p).mapIso φ) ((hφ.comap π).pullback p hp) =
      invariantPushforwardMapIso q hq φ hφ ≪≫
        invariantPushforwardPullbackCompIso e'' π p hp q hq hπ hopen hsurj horb := by
  ext1
  rw [Iso.trans_hom, Iso.trans_hom, invariantPushforwardPullbackCompIso_hom,
    invariantPushforwardPullbackCompIso_hom, invariantPushforwardMapIso_hom,
    invariantPushforwardMapIso_hom]
  -- `((Sheaf.pullback _ p).mapIso φ).hom` is `(Sheaf.pullback _ p).map φ.hom` by definition; a
  -- rewrite cannot change it, since the equivariance proof depends on it
  exact toInvariantPushforwardPullbackComp_comp_invariantPushforwardMap e' π p hp q hq hφ

end Naturality

end Quotient

section Comp

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G''] {Y Y' Y'' X : TopCat.{u}}
  {ρ : G →* (Y ≃ₜ Y)} {ρ' : G' →* (Y' ≃ₜ Y')} {ρ'' : G'' →* (Y'' ≃ₜ Y'')} {k : Type u} [Ring k]
  {F'' : Y''.Sheaf (ModuleCat.{u} k)} (e'' : EquivariantStructure ρ'' F'') {π : G →* G'}
  {π' : G' →* G''} {p : Y ⟶ Y'} {p' : Y' ⟶ Y''} (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y))
  (hp' : ∀ g y, p' (ρ' g y) = (ρ''.comp π') g (p' y)) (q : Y'' ⟶ X)
  (hq : ∀ g y, q (ρ'' g y) = q y)

/-- `toInvariantPushforwardPullbackComp` composes: for maps `p : Y ⟶ Y'` and `p' : Y' ⟶ Y''`,
equivariant along `π : G →* G'` and `π' : G' →* G''`, the morphism for `p'` followed by the
morphism for `p` is the morphism for `p ≫ p'`, equivariant along `π' ∘ π`, followed by the map of
`G`-invariant pushforwards along `p ≫ p' ≫ q` that the equivariant identification
`(p ≫ p')^* F'' ≅ p^* p'^* F''` (`IsHom.pullbackCompIsoOfEq_inv_app_of_eq`) induces. The maps
`(p ≫ p') ≫ q` and `p ≫ (p' ≫ q)` agree by definition, so no transport is needed between them. -/
@[reassoc]
theorem toInvariantPushforwardPullbackComp_comp_toInvariantPushforwardPullbackComp :
    toInvariantPushforwardPullbackComp e'' π' p' hp' q hq ≫
        toInvariantPushforwardPullbackComp ((e''.comap π').pullback p' hp') π p hp (p' ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π' hp' hq) =
      toInvariantPushforwardPullbackComp e'' (π'.comp π) (p ≫ p')
          (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') q hq ≫
        invariantPushforwardMap (p ≫ p' ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp
            (comp_apply_eq_of_semiconj_of_apply_eq π' hp' hq))
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := p) (g := p') rfl).inv.app F'')
          (IsHom.pullbackCompIsoOfEq_inv_app_of_eq hp hp'
            (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') rfl) := by
  -- on sections, both sides send an invariant section of `F''` to its pullback along `p ≫ p'`
  refine Sheaf.hom_ext (NatTrans.ext (funext fun ⟨V⟩ ↦ ?_))
  ext s
  apply ((((e''.comap π').pullback p' hp').comap π |>.pullback p hp).invariantPushforwardObjEquiv
    (p ≫ p' ≫ q) (comp_apply_eq_of_semiconj_of_apply_eq π hp
      (comp_apply_eq_of_semiconj_of_apply_eq π' hp' hq)) V).injective
  refine Subtype.ext ?_
  have h5 := Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_apply p p'
    rfl F'' ((Opens.map q).obj V) (e''.invariantPushforwardObjEquiv q hq V s)
  rw [eqToHom_refl, CategoryTheory.Functor.map_id] at h5
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app_apply,
    coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply,
    coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply]
  refine (h5.trans (ConcreteCategory.id_apply _)).symm.trans ?_
  -- `ext` states the right side with `ModuleCat.Hom.hom`, which `rw` does not see as the
  -- `ConcreteCategory.hom` of `NatTrans.comp_app_apply`
  erw [NatTrans.comp_app_apply]
  refine Eq.trans ?_ (coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply
    (p ≫ p' ≫ q) (comp_apply_eq_of_semiconj_of_apply_eq π hp
      (comp_apply_eq_of_semiconj_of_apply_eq π' hp' hq))
      (IsHom.pullbackCompIsoOfEq_inv_app_of_eq hp hp'
            (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') rfl) V
    ((toInvariantPushforwardPullbackComp e'' (π'.comp π) (p ≫ p')
      (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') q hq).hom.app (op V) s)).symm
  exact congrArg _
    (coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply e''
      (π'.comp π) (p ≫ p') (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') q hq V s).symm

/-- `invariantPushforwardPullbackCompIso` composes: for two quotient maps `p` and `p'`, the
isomorphism for `p'` followed by that for `p` is the isomorphism for `p ≫ p'` followed by the
isomorphism of invariant pushforwards that the equivariant identification
`(p ≫ p')^* F'' ≅ p^* p'^* F''` of `TopCat.Sheaf.pullbackCompIsoOfEq` induces. The
hypotheses for `p ≫ p'` follow from those for `p` and `p'`. -/
theorem invariantPushforwardPullbackCompIso_trans_invariantPushforwardPullbackCompIso
    (hπ : Function.Surjective π) (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) (hπ' : Function.Surjective π')
    (hopen' : IsOpenMap p') (hsurj' : Function.Surjective p')
    (horb' : ∀ y z, p' y = p' z → ∃ g : G', π' g = 1 ∧ ρ' g y = z) :
    invariantPushforwardPullbackCompIso e'' π' p' hp' q hq hπ' hopen' hsurj' horb' ≪≫
        invariantPushforwardPullbackCompIso ((e''.comap π').pullback p' hp') π p hp (p' ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π' hp' hq) hπ hopen hsurj horb =
      invariantPushforwardPullbackCompIso e'' (π'.comp π) (p ≫ p')
          (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') q hq (hπ'.comp hπ)
          (hopen'.comp hopen) (hsurj'.comp hsurj)
          (exists_comp_apply_eq_one_of_comp_apply_eq hp hπ horb horb') ≪≫
        invariantPushforwardMapIso (p ≫ p' ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp
            (comp_apply_eq_of_semiconj_of_apply_eq π' hp' hq))
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := p) (g := p') rfl).app F'').symm
          (IsHom.pullbackCompIsoOfEq_inv_app_of_eq hp hp'
            (comp_apply_eq_of_semiconj_of_semiconj π π' p p' hp hp') rfl) := by
  ext1
  rw [Iso.trans_hom, Iso.trans_hom, invariantPushforwardPullbackCompIso_hom,
    invariantPushforwardPullbackCompIso_hom, invariantPushforwardPullbackCompIso_hom,
    invariantPushforwardMapIso_hom]
  exact toInvariantPushforwardPullbackComp_comp_toInvariantPushforwardPullbackComp e'' hp hp' q hq

end Comp

section BaseChange

variable {G G' : Type*} [Group G] [Group G'] {Y Y₀ Y' Y₀' X X₀ : TopCat.{u}}
  {ρ : G →* (Y ≃ₜ Y)} {ρ₀ : G →* (Y₀ ≃ₜ Y₀)} {ρ' : G' →* (Y' ≃ₜ Y')} {ρ₀' : G' →* (Y₀' ≃ₜ Y₀')}
  {k : Type u} [Ring k] {F₀ : Y₀'.Sheaf (ModuleCat.{u} k)} (e₀ : EquivariantStructure ρ₀' F₀)
  (π : G →* G') {p : Y ⟶ Y'} {p₀ : Y₀ ⟶ Y₀'} {i : Y₀ ⟶ Y} {i' : Y₀' ⟶ Y'}
  (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) (hp₀ : ∀ g y, p₀ (ρ₀ g y) = (ρ₀'.comp π) g (p₀ y))
  (hi : ∀ g y, i (ρ₀ g y) = ρ g (i y)) (hi' : ∀ g y, i' (ρ₀' g y) = ρ' g (i' y))
  (hsq : p₀ ≫ i' = i ≫ p) {q : Y' ⟶ X} {q₀ : Y₀' ⟶ X₀} {j : X₀ ⟶ X}
  (hq : ∀ g y, q (ρ' g y) = q y) (hq₀ : ∀ g y, q₀ (ρ₀' g y) = q₀ y) (hsq' : q₀ ≫ j = i' ≫ q)

/-- **`toInvariantPushforwardPullbackComp` and base change.** Take a square `p₀ ≫ i' = i ≫ p` of
maps equivariant along `π` (with `i`, `i'` equivariant), maps `q`, `q₀` invariant under `G'` and
a map `j` with `q₀ ≫ j = i' ≫ q`. Then the pushforward along `j` of the morphism for `p₀` on
`F₀` is the morphism for `p` on `i'_* F₀`, followed by the map of invariant pushforwards that the
base change morphism `p^* i'_* F₀ ⟶ i_* p₀^* F₀` induces, once both are read in the invariant
pushforward of a pushforward through `invariantPushforwardPushforwardIsoOfComm`. On sections, both
sides send an invariant section of `F₀` to its pullback along `p₀`, restricted. -/
@[reassoc]
theorem toInvariantPushforwardPullbackComp_pullbackPushforwardBaseChange :
    (Sheaf.pushforward _ j).map (toInvariantPushforwardPullbackComp e₀ π p₀ hp₀ q₀ hq₀) ≫
        (((e₀.comap π).pullback p₀ hp₀).invariantPushforwardPushforwardIsoOfComm i (p ≫ q)
          (p₀ ≫ q₀) j hi (comp_apply_eq_of_semiconj_of_apply_eq π hp₀ hq₀)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq)
          (by rw [Category.assoc, hsq', ← Category.assoc, hsq, Category.assoc])).hom =
      (e₀.invariantPushforwardPushforwardIsoOfComm i' q q₀ j hi' hq₀ hq hsq').hom ≫
        toInvariantPushforwardPullbackComp (e₀.pushforward i' hi') π p hp q hq ≫
          invariantPushforwardMap (p ≫ q) (comp_apply_eq_of_semiconj_of_apply_eq π hp hq)
            ((Sheaf.pullbackPushforwardBaseChange _ hsq).app F₀)
            (IsHom.comap_pullbackPushforwardBaseChange_app e₀ π hsq hi' hp hp₀ hi) := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  ext s
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Sheaf.pushforwardObjObjIso j (e₀.invariantPushforward q₀ hq₀) U).inv).2 s
  apply ((((e₀.comap π).pullback p₀ hp₀).pushforward i hi).invariantPushforwardObjEquiv (p ≫ q)
    (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U).injective
  refine Subtype.ext ?_
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.pushforwardObjObjIso i
    ((Sheaf.pullback _ p₀).obj F₀) ((Opens.map (p ≫ q)).obj U)).hom).injective
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply]
  -- the left side: the pullback along `p₀` of the invariant section, restricted
  rw [← ConcreteCategory.comp_apply (Sheaf.pushforwardObjObjIso j _ U).inv,
    Sheaf.pushforwardObjObjIso_inv_comp_pushforward_map_hom_app, ConcreteCategory.comp_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIsoOfComm_hom_app_apply,
    coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply]
  -- the right side: the unit for `p` followed by base change is the unit for `p₀`, restricted
  have hBC := ConcreteCategory.congr_hom
    (Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app
      (ModuleCat.{u} k) hsq F₀ ((Opens.map q).obj U))
    ((e₀.pushforward i' hi').invariantPushforwardObjEquiv q hq U
      ((e₀.invariantPushforwardPushforwardIsoOfComm i' q q₀ j hi' hq₀ hq hsq').hom.hom.app (op U)
        ((Sheaf.pushforwardObjObjIso j (e₀.invariantPushforward q₀ hq₀) U).inv s)))
  simp only [ConcreteCategory.comp_apply] at hBC
  -- `refine`, not `rw`: `hBC` is over `p⁻¹ (q⁻¹ U)` and the goal over `(p ≫ q)⁻¹ U`, which agree
  -- but not syntactically
  refine Eq.trans ?_ hBC.symm
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIsoOfComm_hom_app_apply,
    NatTrans.naturality_apply, Presheaf.pushforward_obj_map,
    ← ConcreteCategory.comp_apply (((Sheaf.pullback _ p₀).obj F₀).presheaf.map _),
    ← Functor.map_comp]
  -- morphisms between two opens are equal by proof irrelevance
  rfl

end BaseChange

end EquivariantStructure

end SymplecticGeometry

end
