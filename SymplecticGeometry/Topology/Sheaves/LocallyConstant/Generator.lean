/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Stalks
import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks

/-!
# Locally constant sheaves of rank one by local generators

Let `k` be a ring and `F` a sheaf of `k`-modules on a topological space `X`. A section `s` of `F`
over an open `U` freely generates the stalks over `U` when, at every point `y` of `U`, the map
`c ↦ c • s_y` from `k` to the stalk `F_y` is a bijection. This file shows that `F` is locally
constant with value `k` exactly when every point has an open neighbourhood with such a section.

One direction trivializes the restriction of `F` to `U` by the section
(`TopCat.Sheaf.constantSheafIsoOfBijective`). The other carries the constant function `1` of
the sheaf of locally constant functions on `U` to `F`, through a trivialization of `F` on `U`.
In both, the stalks of the restriction of `F` to `U` are those of `F`
(`TopologicalSpace.Opens.sheafRestrictStalkIso`).

## Main results

* `Function.Bijective.bijective_smul_map_iff`: a bijective linear map `f` carries a free
  generator `a` of its source, one for which `c ↦ c • a` is bijective, to a free generator of
  its target, and only free generators to free generators.
* `TopCat.Sheaf.isLocallyConstantIn_iff_forall_exists_bijective_smul_germ`: `F` is locally
  constant with value `k` if and only if every point has an open neighbourhood `U` with a
  section over `U` that freely generates the stalks at the points of `U`.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

/-- For a bijective linear map `f`, the map `c ↦ c • f a` from the scalars is a bijection exactly
when `c ↦ c • a` is. -/
theorem Function.Bijective.bijective_smul_map_iff {R A B G : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [FunLike G A B]
    [LinearMapClass G R A B] {f : G} (hf : Function.Bijective f) (a : A) :
    Function.Bijective (fun c : R ↦ c • f a) ↔ Function.Bijective fun c : R ↦ c • a := by
  have : (fun c : R ↦ c • f a) = f ∘ fun c : R ↦ c • a := funext fun c ↦ (map_smul f c a).symm
  rw [this, hf.of_comp_iff']

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {k : Type u} [Ring k]

/-- The image in `X` of the whole of an open subset `U`, as an open of `U`, lies in `U`. -/
private theorem functor_obj_top_le (U : Opens X) : U.isOpenEmbedding_ofHomVal.functor.obj ⊤ ≤ U :=
  fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.property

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
  rw [Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff']
  refine forall_congr' fun x ↦ ⟨fun ⟨U, hx, M, ⟨N, hN, ⟨j⟩⟩, ⟨i⟩⟩ ↦ ?_, fun ⟨U, hx, s, hs⟩ ↦ ?_⟩
  · obtain rfl := (ObjectProperty.singleton_iff _ _).1 hN
    -- `F|_U` is the sheaf of locally constant `k`-valued functions on `U`
    let i' := i ≪≫ (constantSheaf _ _).mapIso j ≪≫
      constantSheafIsoLocallyConstantModuleCat (TopCat.of U) k k
    let s₀ := locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k k (op ⊤)
      (LocallyConstant.const _ 1)
    refine ⟨U.isOpenEmbedding_ofHomVal.functor.obj ⊤, ⟨⟨x, hx⟩, _root_.trivial, rfl⟩,
      i'.inv.hom.app (op ⊤) s₀, fun y hy ↦ ?_⟩
    obtain ⟨z, -, rfl⟩ := hy
    refine (bijective_smul_germ_sheafRestrict_iff F U _ z).1 ?_
    -- the germ of the image of `s₀` is the image of the germ of `s₀`, which is `1` in `k`
    rw [← Presheaf.stalkFunctor_map_germ_apply,
      (ConcreteCategory.bijective_of_isIso _).bijective_smul_map_iff,
      ← (locallyConstantModuleCatSheafStalkEquiv _ k k z).bijective.bijective_smul_map_iff]
    rw [locallyConstantModuleCatSheafStalkEquiv_germ]
    simp only [s₀, LinearEquiv.symm_apply_apply, LocallyConstant.coe_const, Function.const_apply,
      smul_eq_mul, mul_one]
    exact Function.bijective_id
  · refine ⟨U, hx, _, ObjectProperty.le_isoClosure _ _ (ObjectProperty.ofObj_apply _ ()),
      ⟨(constantSheafIsoOfBijective (s := F.presheaf.map (homOfLE (functor_obj_top_le U)).op s)
        fun z ↦ (bijective_smul_germ_sheafRestrict_iff F U _ z).2 ?_).symm⟩⟩
    rw [Presheaf.germ_res_apply]
    exact hs z z.property

end TopCat.Sheaf

end
