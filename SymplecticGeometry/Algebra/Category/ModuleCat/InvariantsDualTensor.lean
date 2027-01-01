/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.RepresentationTheory.Basic
public import SymplecticGeometry.Algebra.Category.ModuleCat.FixedSubmodule
public import SymplecticGeometry.Algebra.Category.ModuleCat.FiniteProjective.Ihom

/-!
# Invariants of a tensor product with a dual as invariant homomorphisms

Let `k` be a commutative ring, `G` a group, `σ` a representation of `G` on a finitely generated
projective `k`-module `L`, and `D : SingleObj G ⥤ ModuleCat k` an action of `G` on a module
identified with the dual `L^∨ = Module.Dual k L`, on which `G` acts by the contragredient
`σ.dual`. For an action `F` of `G` on a module `X = F.obj *`, Mathlib's contraction
`dualTensorHom : L^∨ ⊗ X → Hom(L, X)`, `λ ⊗ x ↦ (v ↦ λ(v) • x)`, is bijective
(`dualTensorHomEquiv`), and intertwines the diagonal action of `g` on `X ⊗ L^∨` with the action
`ψ ↦ F(g) ∘ ψ ∘ σ(g⁻¹)` on `Hom(L, X)`: this is Mathlib's `Representation.dualTensorHom_comm`,
and Tau Ceti's `Representation.Equiv.dualTensorHomOfProjective`, for actions given as functors. So
the invariants of `X ⊗ L^∨`, the limit of the action `F ⊗ D`, are the homomorphisms `L → X` that
every `ψ ↦ F(g) ∘ ψ ∘ σ(g⁻¹)` fixes, naturally in `F`.

## Main declarations

* `ModuleCat.ihomConjAction σ g`: the natural endomorphism `ψ ↦ F(g) ∘ ψ ∘ σ(g⁻¹)` of the functor
  `F ↦ Hom(L, F.obj *)`.
* `ModuleCat.tensorDualIsoIhom e`: the isomorphism `F.obj * ⊗ D.obj * ≅ Hom(L, F.obj *)`, natural
  in `F`, built from `ModuleCat.tensorDualIhomNatIso`, and
  `ModuleCat.tensorDualIsoIhom_hom_comm`: it intertwines the two actions.
* `CategoryTheory.Functor.limTensorDualIsoFixedSubfunctor`: for a family of actions
  `M : C ⥤ (SingleObj G ⥤ ModuleCat k)`, the isomorphism, natural in `c`, from the limit of the
  action `M.obj c ⊗ D` to the subfunctor of fixed elements of `c ↦ Hom(L, (M.obj c).obj *)`, and
  `CategoryTheory.Functor.limTensorDualIsoFixedSubfunctor_hom_app_apply`: it maps an invariant
  `∑ mᵢ ⊗ λᵢ` to `v ↦ ∑ λᵢ(v) • mᵢ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u

namespace ModuleCat

variable {k : Type u} [CommRing k] {G : Type*} {L : ModuleCat.{u} k}

section Group

variable [Group G] (σ : Representation k G L)

/-- The action `ψ ↦ F(g) ∘ ψ ∘ σ(g⁻¹)` of `g ∈ G` on `Hom(L, F.obj *)`, as a natural endomorphism
of the functor `F ↦ Hom(L, F.obj *)` on actions `F : SingleObj G ⥤ ModuleCat k`. -/
noncomputable def ihomConjAction (g : G) :
    (evaluation (SingleObj G) (ModuleCat.{u} k)).obj (SingleObj.star G) ⋙ ihom L ⟶
      (evaluation (SingleObj G) (ModuleCat.{u} k)).obj (SingleObj.star G) ⋙ ihom L :=
  Functor.whiskerRight ((evaluation _ _).map (X := SingleObj.star G) (Y := SingleObj.star G) g)
      (ihom L) ≫
    Functor.whiskerLeft _ (pre (ofHom (σ g⁻¹)))

theorem ihomConjAction_app (g : G) (F : SingleObj G ⥤ ModuleCat.{u} k) :
    (ihomConjAction σ g).app F =
      (ihom L).map (F.map (X := SingleObj.star G) (Y := SingleObj.star G) g) ≫
        (pre (ofHom (σ g⁻¹))).app _ :=
  (rfl)

theorem ihomConjAction_app_apply_apply (g : G) (F : SingleObj G ⥤ ModuleCat.{u} k)
    (ψ : L ⟶ F.obj (SingleObj.star G)) (v : L) :
    ((ihomConjAction σ g).app F ψ).hom v =
      F.map (X := SingleObj.star G) (Y := SingleObj.star G) g (ψ (σ g⁻¹ v)) :=
  (rfl)

end Group

variable [Module.Finite k L] [Module.Projective k L]

section Monoid

variable [Monoid G] {D : SingleObj G ⥤ ModuleCat.{u} k}
  (e : D.obj (SingleObj.star G) ≅ of k (Module.Dual k L))

/-- For an identification `e` of `D.obj *` with the dual of a finitely generated projective `L`,
the isomorphism `F.obj * ⊗ D.obj * ≅ Hom(L, F.obj *)`, natural in `F`, that maps `m ⊗ d` to
`v ↦ e(d)(v) • m` (`tensorDualIsoIhom_hom_app_tmul_apply`): `e` followed by the contraction
`ModuleCat.tensorDualIhomNatIso L`, which is the braiding followed by Tau Ceti's
`ModuleCat.dualTensorIhomIso`. -/
noncomputable def tensorDualIsoIhom :
    tensorRight D ⋙ (evaluation _ _).obj (SingleObj.star G) ≅
      (evaluation _ _).obj (SingleObj.star G) ⋙ ihom L :=
  Functor.isoWhiskerLeft ((evaluation _ _).obj (SingleObj.star G))
    ((tensoringRight _).mapIso e ≪≫ tensorDualIhomNatIso L)

theorem tensorDualIsoIhom_hom_app (F : SingleObj G ⥤ ModuleCat.{u} k) :
    (tensorDualIsoIhom e).hom.app F = F.obj (SingleObj.star G) ◁ e.hom ≫
      (tensorDualIhomNatIso L).hom.app _ := by
  simp only [tensorDualIsoIhom, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.mapIso_hom,
    Functor.whiskerLeft_app, NatTrans.comp_app, Functor.flip_map_app, curriedTensor_obj_map,
    evaluation_obj_obj]

theorem tensorDualIsoIhom_hom_app_tmul_apply (F : SingleObj G ⥤ ModuleCat.{u} k)
    (m : F.obj (SingleObj.star G)) (d : D.obj (SingleObj.star G)) (v : L) :
    (((tensorDualIsoIhom e).hom.app F).hom (m ⊗ₜ d)).hom v = e.hom d v • m := by
  rw [tensorDualIsoIhom_hom_app, hom_comp, LinearMap.comp_apply,
    MonoidalCategory.whiskerLeft_apply]
  -- the outer application is typed at the object of `evaluation _ _ ⋙ ihom L`, not of `ihom L`,
  -- so `rw` with the component lemma fails; it applies up to unfolding `Functor.comp_obj`
  exact tensorDualIhomNatIso_hom_app_tmul L _ m (e.hom d) v

/-- The isomorphism `tensorDualIsoIhom e` maps `x ∈ F.obj * ⊗ D.obj *` to the image under
Mathlib's contraction `dualTensorHom` of `x`, read in `L^∨ ⊗ F.obj *` through `e`. -/
theorem tensorDualIsoIhom_hom_app_apply (F : SingleObj G ⥤ ModuleCat.{u} k)
    (x : (F ⊗ D).obj (SingleObj.star G)) :
    (((tensorDualIsoIhom e).hom.app F).hom x).hom =
      dualTensorHom k L _ (TensorProduct.comm _ _ _ (LinearMap.lTensor _ e.hom.hom x)) := by
  have : homLinearEquiv.toLinearMap ∘ₗ ((tensorDualIsoIhom e).hom.app F).hom =
      dualTensorHom k L _ ∘ₗ (TensorProduct.comm _ _ _).toLinearMap ∘ₗ
        LinearMap.lTensor _ e.hom.hom :=
    TensorProduct.ext' fun m d ↦ LinearMap.ext fun v ↦
      -- `homLinearEquiv` is `ModuleCat.Hom.hom`
      tensorDualIsoIhom_hom_app_tmul_apply e F m d v
  exact LinearMap.congr_fun this x

end Monoid

variable [Group G] {σ : Representation k G L} {D : SingleObj G ⥤ ModuleCat.{u} k}
  {e : D.obj (SingleObj.star G) ≅ of k (Module.Dual k L)}

/-- **The contraction is equivariant.** If `e` identifies the action `D` with the contragredient
`σ.dual`, then `tensorDualIsoIhom e` intertwines the diagonal action `F(g) ⊗ D(g)` on
`F.obj * ⊗ D.obj *` with the action `ψ ↦ F(g) ∘ ψ ∘ σ(g⁻¹)` on `Hom(L, F.obj *)`. -/
theorem tensorDualIsoIhom_hom_comm
    (he : ∀ g : G, D.map (X := SingleObj.star G) (Y := SingleObj.star G) g ≫ e.hom =
      e.hom ≫ ofHom (σ.dual g)) (g : G) :
    Functor.whiskerLeft (tensorRight D)
        ((evaluation _ _).map (X := SingleObj.star G) (Y := SingleObj.star G) g) ≫
        (tensorDualIsoIhom e).hom =
      (tensorDualIsoIhom e).hom ≫ ihomConjAction σ g := by
  ext F : 2
  have hF := (tensorDualIhomNatIso L).hom.naturality (F.map (X := SingleObj.star G)
    (Y := SingleObj.star G) g)
  -- `σ.dual g` is the dual map of `σ g⁻¹` by definition
  have hσ : F.obj (SingleObj.star G) ◁ ofHom (σ.dual g) ≫ (tensorDualIhomNatIso L).hom.app _ =
      (tensorDualIhomNatIso L).hom.app _ ≫ (pre (ofHom (σ g⁻¹))).app _ := by
    rw [tensorDualIhomNatIso_hom_app, BraidedCategory.braiding_naturality_right_assoc,
      Category.assoc]
    exact (β_ _ _).hom ≫= dualTensorIhomIso_naturality_left L L (ofHom (σ g⁻¹)) _
  simp only [Functor.flip_obj_map, curriedTensor_map_app] at hF
  rw [NatTrans.comp_app, NatTrans.comp_app, tensorDualIsoIhom_hom_app, ihomConjAction_app]
  simp only [Functor.whiskerLeft_app, evaluation_map_app, Functor.flip_obj_obj,
    curriedTensor_obj_obj, Monoidal.tensorObj_map]
  rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, he g, whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc, hσ, reassoc_of% hF]
  simp only [Category.assoc]

end ModuleCat

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] {k : Type u} [CommRing k] {G : Type*} [Group G]
  (M : C ⥤ (SingleObj G ⥤ ModuleCat.{u} k)) {L : ModuleCat.{u} k} [Module.Finite k L]
  [Module.Projective k L] {σ : Representation k G L} {D : SingleObj G ⥤ ModuleCat.{u} k}
  {e : D.obj (SingleObj.star G) ≅ ModuleCat.of k (Module.Dual k L)}

/-- **The invariants of `M ⊗ L^∨` are the invariant homomorphisms `L → M`.** Let
`M : C ⥤ (SingleObj G ⥤ ModuleCat k)` be a family of actions of `G`, and `e` an identification of
the action `D` with the contragredient `σ.dual` of a representation `σ` of `G` on a finitely
generated projective module `L`. Then the limit of the action `M.obj c ⊗ D`, in which `g` acts by
`(M.obj c).map g ⊗ D.map g`, is, naturally in `c`, the submodule of `Hom(L, (M.obj c).obj *)` of
the homomorphisms that every `ψ ↦ (M.obj c)(g) ∘ ψ ∘ σ(g⁻¹)` fixes. It maps an invariant
`∑ mᵢ ⊗ λᵢ` to `v ↦ ∑ e(λᵢ)(v) • mᵢ` (`limTensorDualIsoFixedSubfunctor_hom_app_apply`). -/
noncomputable def limTensorDualIsoFixedSubfunctor
    (he : ∀ g : G, D.map (X := SingleObj.star G) (Y := SingleObj.star G) g ≫ e.hom =
      e.hom ≫ ModuleCat.ofHom (σ.dual g)) :
    M ⋙ tensorRight D ⋙ lim ≅
      (M ⋙ (evaluation _ _).obj (SingleObj.star G) ⋙ ihom L).fixedSubfunctor
        (fun g ↦ whiskerLeft M (ModuleCat.ihomConjAction σ g)) :=
  limIsoFixedSubfunctor (M ⋙ tensorRight D) ≪≫
    fixedSubfunctorIso (isoWhiskerLeft M (ModuleCat.tensorDualIsoIhom e)) fun g ↦ by
      rw [isoWhiskerLeft_hom, ← whiskerLeft_comp, ← ModuleCat.tensorDualIsoIhom_hom_comm he]
      rfl

/-- The isomorphism `limTensorDualIsoFixedSubfunctor M he` maps an invariant `x` of
`(M.obj c).obj * ⊗ D.obj *` to the image under Mathlib's contraction `dualTensorHom` of `x`, read
in `L^∨ ⊗ (M.obj c).obj *` through `e`: it maps `∑ mᵢ ⊗ λᵢ` to `v ↦ ∑ e(λᵢ)(v) • mᵢ`. -/
theorem limTensorDualIsoFixedSubfunctor_hom_app_apply
    (he : ∀ g : G, D.map (X := SingleObj.star G) (Y := SingleObj.star G) g ≫ e.hom =
      e.hom ≫ ModuleCat.ofHom (σ.dual g)) (c : C)
    (x : ↑((M ⋙ tensorRight D ⋙ lim).obj c)) :
    (((M.limTensorDualIsoFixedSubfunctor he).hom.app c x).val).hom =
      dualTensorHom k L _ (TensorProduct.comm _ _ _ (LinearMap.lTensor _ e.hom.hom
        (limit.π ((M ⋙ tensorRight D).obj c) (SingleObj.star G) x))) := by
  simp only [limTensorDualIsoFixedSubfunctor, Iso.trans_hom, NatTrans.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply, limIsoFixedSubfunctor_hom_app,
    coe_fixedSubfunctorIso_hom_app_apply, isoWhiskerLeft_hom, whiskerLeft_app]
  rw [ModuleCat.tensorDualIsoIhom_hom_app_apply, coe_limIsoFixedSubmodule_hom_apply]

end CategoryTheory.Functor

end
