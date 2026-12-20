/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Descent

/-!
# Invariant pushforward of a pullback along a quotient map

Let `π : G →* G'` be a surjective hom of groups acting on spaces `Y` and `Y'`, through
`ρ : G →* (Y ≃ₜ Y)` and `ρ' : G' →* (Y' ≃ₜ Y')`, and let `p : Y ⟶ Y'` be a map with
`p ∘ ρ g = ρ' (π g) ∘ p`. A `G'`-equivariant sheaf of modules `F'` on `Y'` restricts to a
`G`-equivariant sheaf for the action `ρ' ∘ π` (`EquivariantStructure.comap`, in
`SymplecticGeometry.Topology.Sheaves.Equivariant`), so its pullback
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
  of `p^* F'` along `p ≫ q`.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackCompIso`: for a quotient
  map `p` as above, this morphism is an isomorphism.
* `coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply`: on
  sections, the isomorphism sends an invariant section of `F'` over `q⁻¹ U` to its pullback
  along `p`.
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

/-- If `p ∘ ρ g = ρ' (π g) ∘ p` and `q ∘ ρ' g' = q`, then `(p ≫ q) ∘ ρ g = p ≫ q`. -/
theorem comp_apply_eq_comp_apply (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y))
    (hq : ∀ g y, q (ρ' g y) = q y) : ∀ g y, (p ≫ q) (ρ g y) = (p ≫ q) y := fun g y ↦ by
  simp only [ConcreteCategory.comp_apply, hp, MonoidHom.comp_apply, hq]

/-- The action of `g` on the pullback `p^* F'`, on the image under the unit of a section `t` of
`F'` over `q⁻¹ V`: the inverse of the isomorphism of `g` of `pullback` maps it to the image under
the unit of `(e'.iso (π g)).inv t`, restricted along
`p⁻¹ (ρ'(π g)⁻¹ (q⁻¹ V)) = ρ(g)⁻¹ (p⁻¹ (q⁻¹ V))`. -/
theorem pullback_iso_inv_app_pullbackPushforwardUnit_app (g : G) (V : Opens X)
    (t : F'.obj.obj (op ((Opens.map q).obj V))) :
    (((e'.comap π).pullback p hp).iso g).inv.app (op ((Opens.map (p ≫ q)).obj V))
        ((Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V)) t) =
      ((Sheaf.pullback _ p).obj F').obj.map
        (eqToHom (congrArg op (map_map_actionHom_obj p hp g ((Opens.map q).obj V))))
        ((Sheaf.pullbackPushforwardUnit p F').app
          (op ((Opens.map (actionHom ρ' (π g))).obj ((Opens.map q).obj V)))
          ((e'.iso (π g)).inv.app (op ((Opens.map q).obj V)) t)) := by
  have h := ConcreteCategory.congr_hom
    ((e'.comap π).pullbackPushforwardUnit_app_comp_pullbackAction_app p hp g
      ((Opens.map q).obj V)) t
  rw [comap_iso] at h
  rw [pullback_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app]
  exact (ConcreteCategory.comp_apply _ _ _).trans h

/-- The image under the unit `F' ⟶ p_* p^* F'` of a `G'`-invariant section of `F'` over `q⁻¹ V`
is a `G`-invariant section of `p^* F'` over `(p ≫ q)⁻¹ V`. -/
theorem pullbackPushforwardUnit_app_mem_invariantSubmodule {V : Opens X}
    {t : F'.obj.obj (op ((Opens.map q).obj V))} (ht : t ∈ e'.invariantSubmodule q hq V) :
    ((Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V)) t :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) ∈
      ((e'.comap π).pullback p hp).invariantSubmodule (p ≫ q)
        (comp_apply_eq_comp_apply π p q hp hq) V := by
  refine (mem_invariantSubmodule_iff_iso_inv _ _ _ V _).2 fun g ↦ ?_
  rw [pullback_iso_inv_app_pullbackPushforwardUnit_app,
    (mem_invariantSubmodule_iff_iso_inv e' q hq V t).1 ht (π g), NatTrans.naturality_apply,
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
        (comp_apply_eq_comp_apply π p q hp hq) V) :
    t ∈ e'.invariantSubmodule q hq V := by
  rw [mem_invariantSubmodule_iff_iso_inv]
  intro g'
  obtain ⟨g, rfl⟩ := hπ g'
  have h := (mem_invariantSubmodule_iff_iso_inv _ _ _ V _).1 ht g
  rw [pullback_iso_inv_app_pullbackPushforwardUnit_app] at h
  apply Sheaf.pullbackPushforwardUnit_app_injective hsurj F'
  apply (ConcreteCategory.bijective_of_isIso (((Sheaf.pullback _ p).obj F').obj.map
    (eqToHom (congrArg op (map_map_actionHom_obj p hp g ((Opens.map q).obj V)))))).injective
  rw [h, NatTrans.naturality_apply, Presheaf.pushforward_obj_map,
    ← ConcreteCategory.comp_apply (((Sheaf.pullback _ p).obj F').presheaf.map _),
    ← Functor.map_comp]
  -- morphisms between two opens are equal by proof irrelevance
  rfl

/-- The elements of the kernel of `π` act on `Y` along the fibres of `p`. -/
theorem apply_ker_apply {π : G →* G'} {p : Y ⟶ Y'} (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) :
    ∀ (g : π.ker) y, p ((ρ.comp π.ker.subtype) g y) = p y := by
  rintro ⟨g, hg⟩ y
  simp [hp, MonoidHom.mem_ker.1 hg]

/-- On the kernel of `π`, the action on the pullback `p^* F'` is the one that the trivial
equivariant structure of `F'` gives (`EquivariantStructure.pullbackTrivial`). -/
theorem pullbackAction_comap_ker (x : π.ker) :
    (e'.comap π).pullbackAction p hp (x : G) =
      (trivial (1 : π.ker →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullbackAction p
        (apply_eq_one_apply p (apply_ker_apply hp)) x := by
  have ht : (e'.comap π).pullbackActionTranspose p hp (x : G) =
      (trivial (1 : π.ker →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullbackActionTranspose p
        (apply_eq_one_apply p (apply_ker_apply hp)) x := by
    refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
    rw [pullbackActionTranspose_app, pullbackActionTranspose_app, trivial_iso_inv_app, comap_iso]
    have key : ∀ g (hg : g = 1), (e'.iso g).inv.app (op U) =
        F'.obj.map (eqToHom (congrArg op
          (by subst hg; exact (map_actionHom_one_obj ρ' U).symm))) := by
      rintro _ rfl
      exact e'.iso_one_inv_app U
    rw [key _ (MonoidHom.mem_ker.1 x.property),
      (Sheaf.pullbackPushforwardUnit p F').naturality_assoc,
      (Sheaf.pullbackPushforwardUnit p F').naturality_assoc, Presheaf.pushforward_obj_map,
      Presheaf.pushforward_obj_map, ← Functor.map_comp, ← Functor.map_comp]
    -- morphisms between two opens are equal by proof irrelevance
    rfl
  have ea : (e'.comap π).pullbackAction p hp (x : G) =
      ((Sheaf.pullbackPushforwardAdjunction _ p).homEquiv _ _).symm
        (ObjectProperty.homMk ((e'.comap π).pullbackActionTranspose p hp (x : G))) := by
    rw [Equiv.eq_symm_apply]
    refine ObjectProperty.hom_ext _ ?_
    rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom,
      ← Sheaf.pullbackPushforwardUnit_def]
    exact (e'.comap π).pullbackPushforwardUnit_comp_pullbackAction p hp x
  have eb : (trivial (1 : π.ker →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullbackAction p
        (apply_eq_one_apply p (apply_ker_apply hp)) x =
      ((Sheaf.pullbackPushforwardAdjunction _ p).homEquiv _ _).symm
        (ObjectProperty.homMk ((trivial (1 : π.ker →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl)
          |>.pullbackActionTranspose p (apply_eq_one_apply p (apply_ker_apply hp)) x)) := by
    rw [Equiv.eq_symm_apply]
    refine ObjectProperty.hom_ext _ ?_
    rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom,
      ← Sheaf.pullbackPushforwardUnit_def]
    exact pullbackPushforwardUnit_comp_pullbackAction
      (trivial (1 : π.ker →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl) p
      (apply_eq_one_apply p (apply_ker_apply hp)) x
  exact ea.trans ((congrArg _ (congrArg _ ht)).trans eb.symm)

/-- A `G`-invariant section of `p^* F'` over `(p ≫ q)⁻¹ V` is invariant under the kernel of `π`,
for the equivariant structure `pullbackTrivial` of the descent along `p`. -/
theorem mem_invariantSubmodule_pullbackTrivial_of_mem {V : Opens X}
    {s : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))}
    (hs : s ∈ ((e'.comap π).pullback p hp).invariantSubmodule (p ≫ q)
      (comp_apply_eq_comp_apply π p q hp hq) V) :
    s ∈ (pullbackTrivial F' p (apply_ker_apply hp)).invariantSubmodule p (apply_ker_apply hp)
      ((Opens.map q).obj V) := by
  refine (mem_invariantSubmodule_iff_iso_inv _ _ _ _ _).2 fun x ↦ ?_
  have h := (mem_invariantSubmodule_iff_iso_inv _ _ _ V _).1 hs x
  rw [pullback_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app,
    pullbackAction_comap_ker] at h
  rw [pullback_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app]
  exact h

/-- The unit `F' ⟶ p_* p^* F'`, as a morphism from the sheaf of `G'`-invariant sections of `q_* F'`
to the sheaf of `G`-invariant sections of `(p ≫ q)_* p^* F'`, for the equivariant structure on
`p^* F'` pulled back from the restriction of that of `F'` along `π`: on sections, it maps an
invariant section of `F'` over `q⁻¹ V` to its image under the unit, over `p⁻¹ (q⁻¹ V)`. -/
noncomputable def toInvariantPushforwardPullbackComp :
    e'.invariantPushforward q hq ⟶ ((e'.comap π).pullback p hp).invariantPushforward (p ≫ q)
      (comp_apply_eq_comp_apply π p q hp hq) :=
  ObjectProperty.homMk
    { app V := ConcreteCategory.ofHom (C := ModuleCat.{u} k)
        { toFun s := (((e'.comap π).pullback p hp).invariantPushforwardObjEquiv (p ≫ q)
            (comp_apply_eq_comp_apply π p q hp hq) V.unop).symm
              ⟨_, pullbackPushforwardUnit_app_mem_invariantSubmodule e' π p hp q hq
                (e'.invariantPushforwardObjEquiv q hq V.unop s).property⟩
          map_add' a b := by
            rw [← map_add]
            congr 1
            ext1
            simp only [map_add, Submodule.coe_add]
            rfl
          map_smul' c a := by
            rw [← map_smul]
            congr 1
            ext1
            simp only [map_smul, Submodule.coe_smul, RingHom.id_apply]
            rfl }
      naturality V W i := by
        ext s
        apply (((e'.comap π).pullback p hp).invariantPushforwardObjEquiv _ _ W.unop).injective
        ext1
        rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
          ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
        rw [coe_invariantPushforwardObjEquiv_map_apply e' q hq i s,
          coe_invariantPushforwardObjEquiv_map_apply _ _ _ i, LinearEquiv.apply_symm_apply,
          NatTrans.naturality_apply]
        -- the two sides differ by `Subtype.val` of an anonymous constructor and by the preimage
        -- of `V` under `p ≫ q`, which is its preimage under `q` and then `p`
        rfl }

/-- On sections, read through `invariantPushforwardObjEquiv` on both sides,
`toInvariantPushforwardPullbackComp` sends an invariant section of `F'` over `q⁻¹ V` to its image
under the unit `F' ⟶ p_* p^* F'`, its pullback over `p⁻¹ (q⁻¹ V)`. -/
theorem coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply
    (V : Opens X) (s : (e'.invariantPushforward q hq).obj.obj (op V)) :
    ((((e'.comap π).pullback p hp).invariantPushforwardObjEquiv (p ≫ q)
        (comp_apply_eq_comp_apply π p q hp hq) V)
        ((toInvariantPushforwardPullbackComp e' π p hp q hq).hom.app (op V) s) :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) =
      (Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V))
        (e'.invariantPushforwardObjEquiv q hq V s) := by
  simp only [toInvariantPushforwardPullbackComp, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  -- `Subtype.val` of an anonymous constructor
  rfl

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
    (comp_apply_eq_comp_apply π p q hp hq) V u
  have horb' : ∀ y z, p y = p z → ∃ g : π.ker, (ρ.comp π.ker.subtype) g y = z := fun y z h ↦ by
    obtain ⟨g, hg, rfl⟩ := horb y z h
    exact ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨t, ht⟩ := (toInvariantPushforwardPullback_hom_app_bijective F' p (apply_ker_apply hp)
    hopen hsurj horb' ((Opens.map q).obj V)).2
      (((pullbackTrivial F' p (apply_ker_apply hp)).invariantPushforwardObjEquiv p
        (apply_ker_apply hp) ((Opens.map q).obj V)).symm
          ⟨(s : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))),
            mem_invariantSubmodule_pullbackTrivial_of_mem e' π p hp q hq s.property⟩)
  have hts : ((Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V)) t :
      ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) = s.val := by
    rw [← coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullback_hom_app_apply F' p
      (apply_ker_apply hp), ht,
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
      (comp_apply_eq_comp_apply π p q hp hq) :=
  have (V : (Opens X)ᵒᵖ) :
      IsIso ((toInvariantPushforwardPullbackComp e' π p hp q hq).hom.app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (toInvariantPushforwardPullbackComp_hom_app_bijective e' π p hp q hq hπ hopen hsurj horb
        V.unop)
  have : IsIso ((sheafToPresheaf _ _).map (toInvariantPushforwardPullbackComp e' π p hp q hq)) :=
    NatIso.isIso_of_isIso_app (toInvariantPushforwardPullbackComp e' π p hp q hq).hom
  have : IsIso (toInvariantPushforwardPullbackComp e' π p hp q hq) :=
    isIso_of_fully_faithful (sheafToPresheaf _ _) _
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
        (comp_apply_eq_comp_apply π p q hp hq) V)
        ((invariantPushforwardPullbackCompIso e' π p hp q hq hπ hopen hsurj horb).hom.hom.app
          (op V) s) :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj V))) =
      (Sheaf.pullbackPushforwardUnit p F').app (op ((Opens.map q).obj V))
        (e'.invariantPushforwardObjEquiv q hq V s) := by
  rw [invariantPushforwardPullbackCompIso_hom]
  exact coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply e' π p hp
    q
    hq V s

end Quotient

end EquivariantStructure

end SymplecticGeometry

end
