/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Stalks
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks
import TauCeti.Topology.Sheaves.Stalks

/-!
# Sections of a locally constant sheaf over a preconnected open

Let `F` be a sheaf of `k`-modules on a topological space `X` that is locally constant with value
a module `A`. This file shows that two sections of `F` over a preconnected open `O` whose germs
agree at one point of `O` are equal.

Near every point, `F` is the sheaf of locally constant `A`-valued functions, so the constant
functions give a map `φ` from `A` to the sections of `F` over an open neighbourhood `W` whose
composite with the germ at each point of `W` is a bijection. The set of points of `O` at which
the germs of two sections `a` and `b` agree is open in `O` for any presheaf (Tau Ceti's
`TopCat.Presheaf.isOpen_setOf_germ_eq`). Its complement is open too: if the germs at `p`
differ, they are those of `φ m₁` and `φ m₂` for some `m₁ ≠ m₂`; near `p` the germs of `a`
and `b` stay those of `φ m₁` and `φ m₂`, and these differ at every point of `W`. So on a
preconnected `O` the germs agree everywhere once they agree at one point, and the sections
are equal by Mathlib's `TopCat.Presheaf.section_ext`.

The local map `φ` is built as in the proof of
`TopCat.Sheaf.isLocallyConstantIn_iff_forall_exists_bijective_smul_germ`, which does the same for
the constant function `1` when `A` is `k`.

## Main results

* `TopCat.Sheaf.exists_bijective_germ_of_isLocallyConstantIn`: every point of a sheaf that is
  locally constant with value `A` has an open neighbourhood `W` and a map `φ` from `A` to the
  sections over `W` such that `m ↦ (φ m)_y` is a bijection onto the stalk at each `y ∈ W`.
* `TopCat.Sheaf.germ_eq_of_isPreconnected`: two sections over a preconnected open whose germs
  agree at one point have the same germ at every point of that open.
* `TopCat.Sheaf.eq_of_isPreconnected_of_germ_eq`: such sections are equal.

## References

* [R. Hartshorne, *Algebraic Geometry*, Section II.1][Hartshorne1977]
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {k : Type u} [Ring k] {F : X.Sheaf (ModuleCat.{u} k)}
  {A : ModuleCat.{u} k}

/-- If a sheaf `F` of `k`-modules is locally constant with value `A`, every point `x` has an open
neighbourhood `W` with a map `φ` from `A` to the sections of `F` over `W` such that, at every
point `y` of `W`, `m ↦ (φ m)_y` is a bijection from `A` onto the stalk `F_y`. -/
theorem exists_bijective_germ_of_isLocallyConstantIn
    (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology X)
      (ObjectProperty.singleton A).isoClosure) (x : X) :
    ∃ (W : Opens X) (_ : x ∈ W) (φ : A → F.presheaf.obj (op W)),
      ∀ y (hy : y ∈ W), Function.Bijective fun m ↦ F.presheaf.germ W y hy (φ m) := by
  rw [Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff'] at hF
  obtain ⟨U, hx, M, ⟨N, hN, ⟨j⟩⟩, ⟨i⟩⟩ := hF x
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hN
  -- `F|_U` is the sheaf of locally constant `M`-valued functions on `U`, where `M ≅ A`
  let i' := i ≪≫ constantSheafIsoLocallyConstantModuleCat (TopCat.of U) k M
  let s : M → (U.sheafRestrict.obj F).obj.obj (op ⊤) := fun m ↦
    i'.inv.hom.app (op ⊤)
      (locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M (op ⊤) (LocallyConstant.const _ m))
  refine ⟨U.isOpenEmbedding_ofHomVal.functor.obj ⊤, ⟨⟨x, hx⟩, _root_.trivial, rfl⟩,
    fun m ↦ s (j.inv m), fun y hy ↦ ?_⟩
  obtain ⟨z, -, rfl⟩ := hy
  -- the germ of `s m` at `z` is the image of the germ of the constant function `m`
  have key : (fun m ↦ F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj ⊤) z
      ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHomVal.isOpenMap
        U.isOpenEmbedding_ofHomVal.injective).2 (Opens.mem_top z)) (s m)) =
      (U.sheafRestrictStalkIso F z).hom ∘ (Presheaf.stalkFunctor _ z).map i'.inv.hom ∘
        (locallyConstantModuleCatSheafStalkEquiv (TopCat.of U) k M z).symm := by
    funext m
    rw [Function.comp_apply, Function.comp_apply,
      locallyConstantModuleCatSheafStalkEquiv_symm_apply, Presheaf.stalkFunctor_map_germ_apply,
      ← ConcreteCategory.comp_apply, Opens.germ_sheafRestrictStalkIso_hom]
    -- the two sides differ only by unfolding the local definition `s`
    rfl
  refine Function.Bijective.comp (g := fun m ↦ F.presheaf.germ _ z _ (s m)) ?_
    (ConcreteCategory.bijective_of_isIso j.inv)
  rw [key]
  exact (ConcreteCategory.bijective_of_isIso _).comp
    ((ConcreteCategory.bijective_of_isIso _).comp (LinearEquiv.bijective _))

variable (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology X)
  (ObjectProperty.singleton A).isoClosure)
include hF

/-- On a sheaf that is locally constant with value `A`, the set of points of an open `O` at
which two sections over `O` have different germs is open in `O`. -/
private theorem isOpen_setOf_germ_ne {O : Opens X} (a b : F.presheaf.obj (op O)) :
    IsOpen {p : O | F.presheaf.germ O p p.property a ≠ F.presheaf.germ O p p.property b} := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨W, hpW, φ, hφ⟩ := exists_bijective_germ_of_isLocallyConstantIn hF p
  obtain ⟨m₁, hm₁⟩ := (hφ p hpW).2 (F.presheaf.germ O p p.property a)
  obtain ⟨m₂, hm₂⟩ := (hφ p hpW).2 (F.presheaf.germ O p p.property b)
  obtain ⟨W₁, hp₁, i₁, j₁, e₁⟩ := F.presheaf.germ_eq p p.property hpW a (φ m₁) hm₁.symm
  obtain ⟨W₂, hp₂, i₂, j₂, e₂⟩ := F.presheaf.germ_eq p p.property hpW b (φ m₂) hm₂.symm
  refine Filter.mem_of_superset (((W₁ ⊓ W₂).isOpen.preimage continuous_subtypeVal).mem_nhds
    ⟨hp₁, hp₂⟩) fun q ⟨hq₁, hq₂⟩ hq ↦ hp ?_
  -- near `p`, the germs of `a` and `b` are those of `φ m₁` and `φ m₂`, so `m₁ = m₂`
  have ha : F.presheaf.germ O q q.property a = F.presheaf.germ W q (j₁.le hq₁) (φ m₁) := by
    rw [← Presheaf.germ_res_apply F.presheaf i₁ _ hq₁, e₁, Presheaf.germ_res_apply]
  have hb : F.presheaf.germ O q q.property b = F.presheaf.germ W q (j₂.le hq₂) (φ m₂) := by
    rw [← Presheaf.germ_res_apply F.presheaf i₂ _ hq₂, e₂, Presheaf.germ_res_apply]
  obtain rfl : m₁ = m₂ := (hφ q (j₁.le hq₁)).1 (ha.symm.trans (hq.trans hb))
  exact hm₁.symm.trans hm₂

/-- On a sheaf `F` of `k`-modules that is locally constant with value `A`, two sections over a
preconnected open `O` whose germs agree at one point `y` of `O` have the same germ at every point
of `O`. -/
theorem germ_eq_of_isPreconnected {O : Opens X} (hO : IsPreconnected (O : Set X))
    {a b : F.presheaf.obj (op O)} {y : X} (hy : y ∈ O)
    (h : F.presheaf.germ O y hy a = F.presheaf.germ O y hy b) (x : X) (hx : x ∈ O) :
    F.presheaf.germ O x hx a = F.presheaf.germ O x hx b := by
  have := isPreconnected_iff_preconnectedSpace.1 hO
  -- the set of points where the germs agree is open for any presheaf, and closed by local constancy
  have hT :
      IsClopen {p : O | F.presheaf.germ O p p.property a = F.presheaf.germ O p p.property b} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_setOf_germ_ne hF a b), ?_⟩
    convert (F.presheaf.isOpen_setOf_germ_eq a b).preimage continuous_subtypeVal using 1
    exact Set.ext fun p ↦ ⟨fun h ↦ ⟨p.property, h⟩, fun ⟨_, h⟩ ↦ h⟩
  exact Set.eq_univ_iff_forall.1 (hT.eq_univ ⟨⟨y, hy⟩, h⟩) ⟨x, hx⟩

/-- On a sheaf `F` of `k`-modules that is locally constant with value `A`, two sections over a
preconnected open `O` whose germs agree at one point `y` of `O` are equal. -/
theorem eq_of_isPreconnected_of_germ_eq {O : Opens X} (hO : IsPreconnected (O : Set X))
    {a b : F.presheaf.obj (op O)} {y : X} (hy : y ∈ O)
    (h : F.presheaf.germ O y hy a = F.presheaf.germ O y hy b) : a = b :=
  Presheaf.section_ext F O a b (germ_eq_of_isPreconnected hF hO hy h)

end TopCat.Sheaf
