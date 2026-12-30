/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
import SymplecticGeometry.GroupTheory.GroupAction.Hom
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.SectionExt
import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks

/-!
# Locally constant sheaves of rank one by local generators

Let `k` be a ring and `F` a sheaf of `k`-modules on a topological space `X`. A section `s` of `F`
over an open `U` freely generates the stalks over `U` when, at every point `y` of `U`, the map
`c ↦ c • s_y` from `k` to the stalk `F_y` is a bijection. This file shows that `F` is locally
constant with value `k` exactly when every point has an open neighbourhood with such a section.

One direction trivializes the restriction of `F` to `U` by the section
(`TopCat.Sheaf.constantSheafIsoOfBijective`); there the stalks of the restriction of `F` to `U`
are those of `F` (`TopologicalSpace.Opens.sheafRestrictStalkIso`). The other takes the image of
`1` under the local linear map that `TopCat.Sheaf.exists_linearMap_bijective_germ` gives.

When such local generators are given on the members of an open cover and agree on the overlaps,
they glue, by the sheaf condition (Mathlib's `TopCat.Sheaf.existsUnique_gluing'`), to a global
section that freely generates every stalk, and so trivialize `F` on all of `X`.

## Main definitions

* `TopCat.Sheaf.constantSheafIsoOfIsCompatible`: local generators over an open cover that agree
  on the overlaps give an isomorphism from the constant sheaf with value `k` to `F`.

## Main results

* `TopCat.Sheaf.isLocallyConstantIn_iff_forall_exists_bijective_smul_germ`: `F` is locally
  constant with value `k` if and only if every point has an open neighbourhood `U` with a
  section over `U` that freely generates the stalks at the points of `U`.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.nonempty_stalk_linearEquiv`: every stalk of such a
  sheaf is linearly equivalent to `k`.
* `TopCat.Sheaf.exists_map_eq_and_bijective_smul_germ_of_isCompatible`: local generators over an
  open cover that agree on the overlaps glue to a global section that freely generates every
  stalk.
* `TopCat.Sheaf.constantSheafIsoOfIsCompatible_eq`: that isomorphism is
  `constantSheafIsoOfBijective` for any global section that restricts to each `s i`.
* `TopCat.Sheaf.constantSheafIsoOfIsCompatible_hom_hom_app_toSheafify_app`: over an open `V`
  contained in a member `U i` of the cover, that isomorphism sends the class of `c` to
  `c • s i|_V`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Section II.1][Hartshorne1977]
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {k : Type u} [Ring k]

/-- For an open `U`, a global section `s` of the restriction of `F` to `U` and a point `z` of
`U`, the germ of `s` at `z` freely generates the stalk of the restriction exactly when the germ at
`z` of `s`, as a section of `F` over the image of `U` in `X`, freely generates the stalk of `F`. -/
private theorem bijective_smul_germ_sheafRestrict_iff (F : X.Sheaf (ModuleCat.{u} k))
    (U : Opens X) (s : (U.sheafRestrict.obj F).obj.obj (op ⊤)) (z : U) :
    Function.Bijective (fun c : k ↦ c • TopCat.Presheaf.germ (X := TopCat.of U)
        (U.sheafRestrict.obj F).obj ⊤ z (Opens.mem_top z) s) ↔
      Function.Bijective fun c : k ↦ c • F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj ⊤)
        z ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHomVal.isOpenMap
          U.isOpenEmbedding_ofHomVal.injective).2 (Opens.mem_top z)) s := by
  rw [← (ConcreteCategory.bijective_of_isIso
      (U.sheafRestrictStalkIso F z).hom).bijective_smul_map_iff,
    ← ConcreteCategory.comp_apply, Opens.germ_sheafRestrictStalkIso_hom]
  -- the two sides differ only in the type that `s` is given, by unfolding `Opens.sheafRestrict`
  exact Iff.rfl

/-- A sheaf `F` of `k`-modules on `X` is locally constant with value `k` if and only if every
point `x` has an open neighbourhood `U` with a section `s` over `U` that freely generates the
stalks over `U`: at every point `y` of `U`, `c ↦ c • s_y` is a bijection from `k` onto `F_y`. -/
theorem isLocallyConstantIn_iff_forall_exists_bijective_smul_germ
    (F : X.Sheaf (ModuleCat.{u} k)) :
    F.IsLocallyConstantIn (Opens.grothendieckTopology X)
        (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure ↔
      ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (s : F.presheaf.obj (op U)),
        ∀ y (hy : y ∈ U), Function.Bijective fun c : k ↦ c • F.presheaf.germ U y hy s := by
  refine ⟨fun hF x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨W, hx, M, ⟨N, hN, ⟨j⟩⟩, φ, hφ⟩ := exists_linearMap_bijective_germ hF x
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hN
    -- `c • (φ (j⁻¹ 1))_y` is `(φ (j⁻¹ c))_y`, a composite of two bijections of `c`
    refine ⟨W, hx, φ (j.inv 1), fun y hy ↦ ?_⟩
    convert (hφ y hy).comp (ConcreteCategory.bijective_of_isIso j.inv) using 1
    funext c
    rw [Function.comp_apply, ← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  · rw [Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff']
    intro x
    obtain ⟨U, hx, s, hs⟩ := h x
    refine ⟨U, hx, _, ObjectProperty.le_isoClosure _ _ (ObjectProperty.ofObj_apply _ ()),
      ⟨(constantSheafIsoOfBijective (s := F.presheaf.map (homOfLE <| SetLike.coe_subset_coe.1 <|
        U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset ⊤).op s)
        fun z ↦ (bijective_smul_germ_sheafRestrict_iff F U _ z).2 ?_).symm⟩⟩
    rw [Presheaf.germ_res_apply]
    exact hs z z.property

/-- Every stalk of a sheaf of `k`-modules that is locally constant with value `k` is linearly
equivalent to `k`. -/
theorem _root_.CategoryTheory.Sheaf.IsLocallyConstantIn.nonempty_stalk_linearEquiv
    {F : X.Sheaf (ModuleCat.{u} k)}
    (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology X)
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure) (x : X) :
    Nonempty (F.presheaf.stalk x ≃ₗ[k] k) := by
  obtain ⟨U, hx, s, hs⟩ := (isLocallyConstantIn_iff_forall_exists_bijective_smul_germ F).1 hF x
  exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ _) (hs x hx)).symm⟩

section Gluing

variable {F : X.Sheaf (ModuleCat.{u} k)} {ι : Type*} {U : ι → Opens X}
  {s : ∀ i, F.presheaf.obj (op (U i))}

/-- Sections `s i` of a sheaf of `k`-modules over the members `U i` of an open cover of `X`, which
agree on the overlaps `U i ⊓ U j` and each of which freely generates the stalks at the points of
`U i`, glue to a global section `t` that restricts to `s i` on each `U i` and freely generates
every stalk: `c ↦ c • tₓ` is a bijection from `k` onto `Fₓ` for every `x`. -/
theorem exists_map_eq_and_bijective_smul_germ_of_isCompatible (hU : iSup U = ⊤)
    (hs : Presheaf.IsCompatible F.presheaf U s)
    (hgen : ∀ i x (hx : x ∈ U i),
      Function.Bijective fun c : k ↦ c • F.presheaf.germ (U i) x hx (s i)) :
    ∃ t : F.presheaf.obj (op ⊤), (∀ i, F.presheaf.map (homOfLE le_top).op t = s i) ∧
      ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial t := by
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hU.ge s hs
  refine ⟨t, ht, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Set.mem_univ x))
  -- the germ of `t` at `x` is that of its restriction `s i` to `U i`
  rw [← Presheaf.germ_res_apply F.presheaf (homOfLE le_top) x hi, ht i]
  exact hgen i x hi

/-- Sections `s i` of a sheaf of `k`-modules `F` over the members `U i` of an open cover of `X`,
which agree on the overlaps and each of which freely generates the stalks at the points of `U i`,
trivialize `F`: it is isomorphic to the constant sheaf with value `k`. The isomorphism sends the
class of `c` over an open `V ⊆ U i` to `c • s i|_V`
(`constantSheafIsoOfIsCompatible_hom_hom_app_toSheafify_app`). -/
def constantSheafIsoOfIsCompatible (hU : iSup U = ⊤) (hs : Presheaf.IsCompatible F.presheaf U s)
    (hgen : ∀ i x (hx : x ∈ U i),
      Function.Bijective fun c : k ↦ c • F.presheaf.germ (U i) x hx (s i)) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k k) ≅ F :=
  constantSheafIsoOfBijective
    (exists_map_eq_and_bijective_smul_germ_of_isCompatible hU hs hgen).choose_spec.2

/-- The isomorphism `constantSheafIsoOfIsCompatible` is the trivialization
`constantSheafIsoOfBijective` by any global section `t` that restricts to `s i` on each `U i`: by
the uniqueness of gluing, `t` is the section that the definition glues. -/
theorem constantSheafIsoOfIsCompatible_eq (hU : iSup U = ⊤)
    (hs : Presheaf.IsCompatible F.presheaf U s)
    (hgen : ∀ i x (hx : x ∈ U i),
      Function.Bijective fun c : k ↦ c • F.presheaf.germ (U i) x hx (s i))
    {t : F.presheaf.obj (op ⊤)} (ht : ∀ i, F.presheaf.map (homOfLE le_top).op t = s i)
    (htgen : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial t) :
    constantSheafIsoOfIsCompatible hU hs hgen = constantSheafIsoOfBijective htgen := by
  have h := (exists_map_eq_and_bijective_smul_germ_of_isCompatible hU hs hgen).choose_spec
  obtain rfl : t = _ :=
    (F.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hU.ge s hs).unique ht h.1
  -- after the substitution the two sides are the body of the definition
  rfl

/-- Over an open `V` contained in `U i`, the isomorphism `constantSheafIsoOfIsCompatible` sends
the class of `c` to `c • s i|_V`. -/
theorem constantSheafIsoOfIsCompatible_hom_hom_app_toSheafify_app (hU : iSup U = ⊤)
    (hs : Presheaf.IsCompatible F.presheaf U s)
    (hgen : ∀ i x (hx : x ∈ U i),
      Function.Bijective fun c : k ↦ c • F.presheaf.germ (U i) x hx (s i))
    {i : ι} {V : Opens X} (hV : V ≤ U i) (c : k) :
    (constantSheafIsoOfIsCompatible hU hs hgen).hom.hom.app (op V)
        ((toSheafify (Opens.grothendieckTopology X)
          ((Functor.const _).obj (ModuleCat.of k k))).app (op V) c) =
      c • F.presheaf.map (homOfLE hV).op (s i) := by
  have ht := (exists_map_eq_and_bijective_smul_germ_of_isCompatible hU hs hgen).choose_spec.1 i
  rw [constantSheafIsoOfIsCompatible, constantSheafIsoOfBijective_hom_hom_app_toSheafify_app,
    ← ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

end Gluing

end TopCat.Sheaf

end
