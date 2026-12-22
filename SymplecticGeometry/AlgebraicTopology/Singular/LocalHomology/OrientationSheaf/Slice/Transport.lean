/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.Topology.Sheaves.Compose

/-!
# The slice isomorphism of sheaves under maps linear in the normal coordinate

TODO
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

section Homeomorph

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H')
  [ChartedSpace H' N]

/-- For a homeomorphism `f : M → N` and a morphism of sheaves `S : G ⟶ orientationSheaf k M I` on
`M`, the stalk map at `f x` of the pushforward of `S` along `f` followed by
`orientationSheafPushforwardIsoOfIsHomeomorph` is the comparison map
`TopCat.Presheaf.stalkPushforward` from the stalk of `f_* G` at `f x` to that of `G` at `x`,
followed by the stalk map of `S` at `x` and the stalk isomorphism
`orientationSheafStalkIsoOfIsHomeomorph` at `x`. -/
theorem stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom
    (f : C(M, N)) (hf : IsHomeomorph f) {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)}
    (S : G ⟶ orientationSheaf k M I) (x : M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (f x)).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom f)).map S ≫
          (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom).hom =
      G.presheaf.stalkPushforward (ModuleCat.{w} k) (TopCat.ofHom f) x ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map S.hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  refine (TopCat.Presheaf.stalkFunctor_map_germ _ _ _ _).trans ?_
  refine Eq.trans ?_ (TopCat.Presheaf.stalkPushforward_germ_assoc (ModuleCat.{w} k)
    (TopCat.ofHom f) G.presheaf V x hV _).symm
  refine Eq.trans ?_ (TopCat.Presheaf.stalkFunctor_map_germ_assoc
    ((Opens.map (TopCat.ofHom f)).obj V) x hV S.hom _).symm
  refine Eq.trans ?_ (whisker_eq _
    (germ_orientationSheafStalkIsoOfIsHomeomorph_hom k I I' f hf V x hV).symm)
  -- the composite of the two sheaf morphisms acts on sections as the composite of their actions
  exact Category.assoc _ _ _

end Homeomorph

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

variable (k : Type w) [CommRing k]

theorem linearMapEquivOfEquivTensor_orientationSheafStalkEquiv_homeomorph [ChartedSpace H' C]
    (h : IsNormalCoordinate I I' ν C)
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (L : F ≃L[ℝ] F) (hν : ∀ y, ν (φ y) = L (ν y))
    (x : C) (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C)
    (g : k ⊗[ℤ] orientationModule F →ₗ[k] (orientationSheaf k T I).presheaf.stalk (x : T)) :
    Module.Invertible.linearMapEquivOfEquivTensor
        (h.orientationSheafStalkEquiv k (φ.subtype (fun y ↦ (hC y).symm) x)
          ((φ.isLocalHomeomorph.mem_modelWithCorners_interior_iff I I rfl _).2 hxT)
          (((φ.subtype (fun y ↦ (hC y).symm)).isLocalHomeomorph.mem_modelWithCorners_interior_iff
            I' I' rfl _).2 hxC))
        ((orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph
            x).hom.hom ∘ₗ g ∘ₗ
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap) =
      (orientationSheafStalkIsoOfIsHomeomorph k I' I'
          (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap (Homeomorph.isHomeomorph _) x).hom.hom
        (Module.Invertible.linearMapEquivOfEquivTensor
          (h.orientationSheafStalkEquiv k x hxT hxC) g) := by
  refine (LinearEquiv.eq_symm_apply _).1 (LinearMap.ext fun m ↦ ?_)
  refine Eq.trans ?_ (Module.Invertible.linearMapEquivOfEquivTensor_symm_apply
    (h.orientationSheafStalkEquiv k (φ.subtype (fun y ↦ (hC y).symm) x)
      ((φ.isLocalHomeomorph.mem_modelWithCorners_interior_iff I I rfl _).2 hxT)
      (((φ.subtype (fun y ↦ (hC y).symm)).isLocalHomeomorph.mem_modelWithCorners_interior_iff
        I' I' rfl _).2 hxC)) _ m).symm
  rw [LinearEquiv.eq_symm_apply]
  refine (h.orientationSheafStalkEquiv_homeomorph_apply k φ hC L hν x hxT hxC _).trans ?_
  refine (congrArg (TensorProduct.map _ _) (Module.Invertible.apply_linearMapEquivOfEquivTensor
    (h.orientationSheafStalkEquiv k x hxT hxC) g _)).trans ?_
  rw [TensorProduct.map_tmul]
  exact congrArg (· ⊗ₜ _) (LinearEquiv.apply_symm_apply _ m)


omit [FiniteDimensional ℝ F] in
/-- The base change morphism of the square `i ∘ φ_C = φ ∘ i`, on the stalks at `φ_C x`, followed
by the stalk isomorphism of `φ` at `x`, is the stalk map at `φ x` of the transport of `φ` on `T`,
read through `TopCat.Sheaf.stalkPullbackIso` on both sides. -/
private theorem stalkPullbackIso_inv_comp_stalkFunctor_map_orientationSheafPushforwardIso
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (x : C) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap)).obj
          (orientationSheaf k T I)) (φ.subtype (fun y ↦ (hC y).symm) x)).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φ x)).map
        (orientationSheafPushforwardIsoOfIsHomeomorph k I I φ.toContinuousMap
          φ.isHomeomorph).hom.hom =
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φ.subtype (fun y ↦ (hC y).symm) x)).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C)) (i := TopCat.ofHom φ.toContinuousMap)
          (i' := TopCat.ofHom (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl).app
            (orientationSheaf k T I)).hom ≫
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)).presheaf.stalkPushforward (ModuleCat.{w} k)
        (TopCat.ofHom (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap) x ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
        (orientationSheaf k T I) x).inv ≫
      (orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph x).hom := by
  have hb := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app
    (ModuleCat.{w} k) (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
    (i := TopCat.ofHom φ.toContinuousMap)
    (i' := TopCat.ofHom (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap)
    (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl (orientationSheaf k T I) x
  refine Eq.trans ?_ ((reassoc_of% hb)
    (orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph x).hom).symm
  refine whisker_eq _ (TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_)
  -- on germs: the identification of the stalks of `φ_* (orientationSheaf k T I)` at the equal
  -- points `i (φ_C x)` and `φ (i x)`, then `stalkPushforward`, give back the germ
  refine (TopCat.Presheaf.stalkFunctor_map_germ _ _ _ _).trans ?_
  refine (germ_orientationSheafStalkIsoOfIsHomeomorph_hom k I I φ.toContinuousMap
    φ.isHomeomorph U x hU).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine eq_whisker ?_ _
  exact ((TopCat.Presheaf.germ_stalkSpecializes_assoc _ _ _ _).trans
    (TopCat.Presheaf.stalkPushforward_germ _ _ _ _ _ _)).symm

theorem sheafCompose_map_pullbackPushforwardBaseChange_comp_sliceOrientationSheafIso_hom
    (h : IsNormalCoordinate I I' ν C)
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (L : F ≃L[ℝ] F) (hν : ∀ y, ν (φ y) = L (ν y)) :
    letI := h.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C)) (i := TopCat.ofHom φ.toContinuousMap)
          (i' := TopCat.ofHom (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl).app (orientationSheaf k T I)) ≫
      ((Opens.map (TopCat.ofHom (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap)).sheafPushforwardContinuousCompSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) _ _).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap)).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPushforwardIsoOfIsHomeomorph k I' I'
          (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap (Homeomorph.isHomeomorph _)).hom =
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
          (orientationSheafPushforwardIsoOfIsHomeomorph k I I φ.toContinuousMap
            φ.isHomeomorph).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (h.sliceOrientationSheafIso k).hom := by
  let := h.chartedSpace
  set φC := φ.subtype (fun y ↦ (hC y).symm) with hφC
  refine orientationSheaf_hom_ext k C I' fun y ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x : C, φC x = y.val := ⟨φC.symm y, φC.apply_symm_apply _⟩
  have hxC : x ∈ I'.interior C :=
    (φC.isLocalHomeomorph.mem_modelWithCorners_interior_iff I' I' rfl x).1 (hx ▸ y.property)
  have hxT : (x : T) ∈ I.interior T := (h.mem_interior_iff _).1 hxC
  obtain ⟨y, hy⟩ := y
  subst hx
  set Λ := ModuleCat.of k (k ⊗[ℤ] orientationModule F)
  set ι := TopCat.ofHom (ContinuousMap.subtypeVal C)
  set u := (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap
  set BC := (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
    (f' := ι) (i := TopCat.ofHom φ.toContinuousMap) (i' := TopCat.ofHom φC.toContinuousMap)
    (f := ι) rfl).app (orientationSheaf k T I)
  -- the base change morphism on stalks, followed by the transport of `T`
  have key :=
    stalkPullbackIso_inv_comp_stalkFunctor_map_orientationSheafPushforwardIso k (I := I) φ hC x
  refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  -- the stalk of the twisted pullback of `φ_* (orientationSheaf k T I)`, read as linear maps
  set g₀ := (TopCat.Presheaf.stalkCompIso (ihom Λ) (φC x)
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap)).obj
        (orientationSheaf k T I))).presheaf).hom t
  set g := g₀ ≫ (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φC x)).map BC.hom ≫
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj (orientationSheaf k T I)).presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.ofHom φC.toContinuousMap) x ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) ι (orientationSheaf k T I) x).inv
  have hP : (TopCat.Presheaf.stalkCompIso (ihom Λ) (φC x)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj (orientationSheaf k T I)).presheaf).hom
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φC x)).map
          ((sheafCompose_map _ (pre (ModuleCat.ofHom u))).app
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj (orientationSheaf k T I))).hom
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φC x)).map
            ((sheafCompose _ (ihom Λ)).map ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).map
              (orientationSheafPushforwardIsoOfIsHomeomorph k I I φ.toContinuousMap
                φ.isHomeomorph).hom)).hom t)) ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) ι (orientationSheaf k T I) (φC x)).inv =
      ModuleCat.ofHom u ≫ g ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph x).hom := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    have h1 := TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply
      (φC x) Λ (ModuleCat.ofHom u)
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj (orientationSheaf k T I))
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φC x)).map
            ((sheafCompose _ (ihom Λ)).map ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).map
              (orientationSheafPushforwardIsoOfIsHomeomorph k I I φ.toContinuousMap
                φ.isHomeomorph).hom)).hom t) m
    have h2 := ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom (ihom Λ) (φC x)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).map
          (orientationSheafPushforwardIsoOfIsHomeomorph k I I φ.toContinuousMap
            φ.isHomeomorph).hom)) t
    have h3 := ConcreteCategory.congr_hom
      (TopCat.Sheaf.stalkPullbackIso_inv_naturality ι
        (orientationSheafPushforwardIsoOfIsHomeomorph k I I φ.toContinuousMap
            φ.isHomeomorph).hom (φC x)) (g₀.hom (u m))
    have h4 := ConcreteCategory.congr_hom key (g₀.hom (u m))
    exact (congrArg (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) ι (orientationSheaf k T I)
      (φC x)).inv.hom (h1.trans (congrArg (fun f ↦ ModuleCat.Hom.hom f (u m)) h2))).trans
        (h3.trans h4)
  -- the side of `C`: the stalk map at `φ_C x` of the last three steps
  have hd : (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φC x)).map
      (((Opens.map (TopCat.ofHom φC.toContinuousMap)).sheafPushforwardContinuousCompSheafComposeIso
          (ihom Λ) _ _).hom.app ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj
            (orientationSheaf k T I)) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φC.toContinuousMap)).map
          (h.sliceOrientationSheafIso k).hom ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k I' I' φC.toContinuousMap
          (Homeomorph.isHomeomorph _)).hom).hom =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φC x)).map
          (((Opens.map (TopCat.ofHom φC.toContinuousMap)).sheafPushforwardContinuousCompSheafComposeIso
            (ihom Λ) _ _).hom.app ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj
              (orientationSheaf k T I))).hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k) (TopCat.ofHom φC.toContinuousMap)
          ((sheafCompose _ (ihom Λ)).obj ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj
            (orientationSheaf k T I))).obj x ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map (h.sliceOrientationSheafIso k).hom.hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I' I' φC.toContinuousMap
          (Homeomorph.isHomeomorph _) x).hom :=
    (Functor.map_comp _ _ _).trans (whisker_eq _
      (stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom k I' I'
        φC.toContinuousMap _ (h.sliceOrientationSheafIso k).hom x))
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  refine (ConcreteCategory.congr_hom hd _).trans ?_
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom h k ⟨φC x, hy⟩]
  refine Eq.trans ?_ (congrArg (fun f ↦ Module.Invertible.linearMapEquivOfEquivTensor
    (h.orientationSheafStalkEquiv k (φC x) ((h.mem_interior_iff _).1 hy) hy)
    (ModuleCat.Hom.hom f)) hP).symm
  refine Eq.trans ?_
    (linearMapEquivOfEquivTensor_orientationSheafStalkEquiv_homeomorph k h φ hC L hν x hxT hxC
      g.hom).symm
  simp only [ConcreteCategory.comp_apply]
  refine congrArg (orientationSheafStalkIsoOfIsHomeomorph k I' I' φC.toContinuousMap
    (Homeomorph.isHomeomorph _) x).hom.hom ?_
  refine (stalkFunctor_map_sliceOrientationSheafIso_hom h k ⟨x, hxC⟩ _).trans ?_
  refine congrArg _ (congrArg ModuleCat.Hom.hom ?_)
  have hA := ConcreteCategory.congr_hom
    (TopCat.Sheaf.stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_comp
      (ihom Λ) (TopCat.ofHom φC.toContinuousMap)
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj (orientationSheaf k T I)) x)
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φC x)).map
      ((sheafCompose _ (ihom Λ)).map BC).hom t)
  have hB := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom (ihom Λ) (φC x)
      BC) t
  refine (congrArg (· ≫ (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) ι (orientationSheaf k T I)
    x).inv) (hA.trans (congrArg (ConcreteCategory.hom ((ihom Λ).map
      (TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k) (TopCat.ofHom φC.toContinuousMap)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj (orientationSheaf k T I)).presheaf x)))
      hB))).trans ?_
  -- `ihom Λ` acts on morphisms by postcomposition (`ModuleCat.ihom_map_hom_apply`)
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end IsNormalCoordinate

end SymplecticGeometry

end
