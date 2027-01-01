/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
public import SymplecticGeometry.Topology.Category.TopCat.Homeomorph
public import SymplecticGeometry.Topology.Sheaves.BaseChange.Iso

/-!
# The orientation sheaf along a boundary read through a homeomorphism

Let `M` be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional
`f` on a space `E` of dimension `n + 1`, with the half-space model
`I = f.halfSpaceModelWithCorners hf` and its boundary `∂M` charted on `ker f`. The library's
`SymplecticGeometry.orientationSheafBoundaryIso` identifies the inverse image of the orientation
sheaf `𝔬_M` along the inclusion `∂M → M` with the orientation sheaf of `∂M`.

Often the boundary is met as another space `B`, with charts of its own on a model `J` whose
vector space has dimension `n`, through a continuous map `ι : B → M` and a homeomorphism
`e : ∂M ≃ₜ B` with `ι (e y) = y`. This file carries `orientationSheafBoundaryIso` to that
setting once, as `SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph`, an isomorphism
`ι^* 𝔬_M ≅ 𝔬_B`: the factorization of `ι` as `e⁻¹` followed by the inclusion
(`TopCat.Sheaf.pullbackCompIsoOfEq`), the identification of the inverse image along `e⁻¹` with
the pushforward along `e` (`TopCat.Sheaf.pullbackInvIsoPushforwardHom`), the pushforward of
`orientationSheafBoundaryIso`, and the transport of orientation sheaves across the two models
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`.

On stalks, at the point `e y` of `B`, its map is the passage from the stalk of `𝔬_M` at `ι (e y)`
to that at `y`, followed by the stalk isomorphism `SymplecticGeometry.orientationSheafStalkIso` at
`y` and the transport `SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph` along
`e`
(`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIsoOfHomeomorph_hom`).

Its adjoint transpose for `TopCat.Sheaf.pullbackPushforwardAdjunction` is a morphism
`𝔬_M ⟶ ι_* 𝔬_B`, `SymplecticGeometry.orientationSheafBoundaryMapOfHomeomorph`. It is
`SymplecticGeometry.orientationSheafBoundaryMap`, read as a pushforward along `e` followed by `ι`
and carried to the charts of `B` (`orientationSheafBoundaryMapOfHomeomorph_eq`). On germs, at the
point `e y` of `B`, it is the germ at `y` of `orientationSheafBoundaryMap` followed by
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph`
(`orientationSheafBoundaryMapOfHomeomorph_app_germ`),
and it is an isomorphism on the stalks at the points of the range of `ι`.

## Main definitions and results

* `SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph`: the isomorphism `ι^* 𝔬_M ≅ 𝔬_B`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIsoOfHomeomorph_hom`: its
  stalk maps.
* `SymplecticGeometry.orientationSheafBoundaryMapOfHomeomorph`: its adjoint transpose
  `𝔬_M ⟶ ι_* 𝔬_B` (`orientationSheafBoundaryIsoOfHomeomorph_hom`), as a composite
  (`orientationSheafBoundaryMapOfHomeomorph_eq`), on germs
  (`orientationSheafBoundaryMapOfHomeomorph_app_germ`) and on stalks
  (`isIso_stalkFunctor_map_orientationSheafBoundaryMapOfHomeomorph`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory Module Topology

open scoped Manifold

universe w

namespace SymplecticGeometry

variable {n : ℕ} (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M]
  (hn : finrank ℝ E = n + 1)
  {B : Type w} [TopologicalSpace B] [T2Space B]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [ChartedSpace H' B]
  (hE : finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) = finrank ℝ E')
  (e : (f.halfSpaceModelWithCorners hf).boundary M ≃ₜ B) {ι : C(B, M)}

/-- **The orientation sheaf along a boundary read through a homeomorphism.** Let `M` be a
Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a space
`E` of dimension `n + 1`, with the half-space model `I = f.halfSpaceModelWithCorners hf` and its
boundary `∂M` charted on `ker f`. Let `B` be a Hausdorff space charted on a model `J` whose vector
space has the dimension `n` of `ker f`, `e : ∂M ≃ₜ B` a homeomorphism and `ι : B → M` a
continuous map with `ι (e y) = y`. This is the isomorphism of sheaves on `B` from the inverse
image of the orientation sheaf of `M` along `ι` to the orientation sheaf of `B`: the library's
`orientationSheafBoundaryIso`, read for `ι` through its factorization by `e`
(`TopCat.Sheaf.pullbackCompIsoOfEq`, `TopCat.Sheaf.pullbackInvIsoPushforwardHom`) and carried to
the charts of `B` by `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`. -/
def orientationSheafBoundaryIsoOfHomeomorph (hι : ∀ y, ι (e y) = y) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ι)).obj
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) ≅
      orientationSheaf k B J :=
  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
      (TopCat.ofHom_eq_isoOfHomeo_inv_comp_ofHom_subtypeVal e hι).symm).app _).symm ≪≫
    (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e)).app _ ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e).hom).mapIso
      (orientationSheafBoundaryIso k M hf hn) ≪≫
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _ J hE e

theorem orientationSheafBoundaryIsoOfHomeomorph_def (hι : ∀ y, ι (e y) = y) :
    orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι =
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (TopCat.ofHom_eq_isoOfHomeo_inv_comp_ofHom_subtypeVal e hι).symm).app _).symm ≪≫
        (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e)).app _ ≪≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e).hom).mapIso
          (orientationSheafBoundaryIso k M hf hn) ≪≫
        orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _ J hE e :=
  (rfl)

/-- **The stalk maps of `orientationSheafBoundaryIsoOfHomeomorph`.** At the point `e y` of `B`,
`y` a point of `∂M`, read on the source through the stalk of the inverse image along `ι`
(`TopCat.Sheaf.stalkPullbackIso`), the map on stalks of `orientationSheafBoundaryIsoOfHomeomorph`
is the passage from the stalk of the orientation sheaf of `M` at `ι (e y)` to that at the equal
point `y`, followed by the stalk isomorphism `orientationSheafStalkIso` at `y` and the transport
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph` of stalks along `e`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIsoOfHomeomorph_hom
    (hι : ∀ y, ι (e y) = y) (y : (f.halfSpaceModelWithCorners hf).boundary M) :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom ι)
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) (e y)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (e y)).map
        (orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι).hom.hom =
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
          (specializes_of_eq (hι y).symm) ≫
        (orientationSheafStalkIso k M hf hn y).hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _ J hE e y).hom := by
  rw [orientationSheafBoundaryIsoOfHomeomorph_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  -- the transport of `orientationSheafBoundaryIso` along `e`, on stalks
  have htr :=
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
      k _ J hE e (orientationSheafBoundaryIso k M hf hn).hom (e y)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at htr
  open _root_.TopCat.Sheaf in
  rw [stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    htr,
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom_hom_assoc]
  -- what is left is the passage between the stalks at points of `M` and of `∂M` that are equal
  have hpt (p : (f.halfSpaceModelWithCorners hf).boundary M) (hp : p = y) (a : M) (pa : a = p)
      (r : (y : M) ⤳ a) (he : e p = e y) :
      eqToHom (congrArg
          (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.stalk pa) ≫
        (orientationSheafStalkIso k M hf hn p).hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _ J hE e p).hom ≫
        eqToHom (congrArg (orientationSheaf k B J).presheaf.stalk he) =
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes r ≫
        (orientationSheafStalkIso k M hf hn y).hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _ J hE e y).hom := by
    subst hp pa
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
      TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  -- `exact`: the goal has the stalks at the images of the points under `TopCat.ofHom ι` and
  -- `(TopCat.isoOfHomeo e).inv`, which are the points of `hpt` only by unfolding
  exact hpt _ (by simp) _ (by simp [hι]) _ (by simp)

/-- **The boundary map of the orientation sheaf read through a homeomorphism.** With `M`, `B`,
`e : ∂M ≃ₜ B` and `ι : B → M` as in `orientationSheafBoundaryIsoOfHomeomorph`, this is the morphism
of sheaves on `M` from the orientation sheaf of `M` to the pushforward along `ι` of the orientation
sheaf of `B` that the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to
`orientationSheafBoundaryIsoOfHomeomorph`. It is `orientationSheafBoundaryMap`, carried to `B`
along `e` (`orientationSheafBoundaryMapOfHomeomorph_eq`). -/
def orientationSheafBoundaryMapOfHomeomorph (hι : ∀ y, ι (e y) = y) :
    orientationSheaf k M (f.halfSpaceModelWithCorners hf) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom ι)).obj (orientationSheaf k B J) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction _ _).homEquiv _ _
    (orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι).hom

theorem orientationSheafBoundaryMapOfHomeomorph_def (hι : ∀ y, ι (e y) = y) :
    orientationSheafBoundaryMapOfHomeomorph k M hf hn J hE e hι =
      (TopCat.Sheaf.pullbackPushforwardAdjunction _ _).homEquiv _ _
        (orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι).hom :=
  (rfl)

/-- `orientationSheafBoundaryIsoOfHomeomorph` is the adjoint transpose of
`orientationSheafBoundaryMapOfHomeomorph` for `TopCat.Sheaf.pullbackPushforwardAdjunction`. -/
theorem orientationSheafBoundaryIsoOfHomeomorph_hom (hι : ∀ y, ι (e y) = y) :
    (orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι).hom =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction _ _).homEquiv _ _).symm
        (orientationSheafBoundaryMapOfHomeomorph k M hf hn J hE e hι) := by
  rw [orientationSheafBoundaryMapOfHomeomorph_def, Equiv.symm_apply_apply]

/-- **`orientationSheafBoundaryMapOfHomeomorph` on germs.** For a point `y` of `∂M` and a section
`s` of the orientation sheaf of `M` over an open `U ∋ y`, the germ at `e y` of the image of `s`, a
section of the orientation sheaf of `B` over `ι⁻¹ U`, is the germ at `y` of the image of `s` under
`orientationSheafBoundaryMap`, sent to the stalk of `B` at `e y` by
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph`. -/
theorem orientationSheafBoundaryMapOfHomeomorph_app_germ (hι : ∀ y, ι (e y) = y)
    (U : TopologicalSpace.Opens M) (y : (f.halfSpaceModelWithCorners hf).boundary M)
    (hy : (y : M) ∈ U) :
    (orientationSheafBoundaryMapOfHomeomorph k M hf hn J hE e hι).hom.app (Opposite.op U) ≫
      (orientationSheaf k B J).presheaf.germ
        ((TopologicalSpace.Opens.map (TopCat.ofHom ι)).obj U) (e y)
        (TopologicalSpace.Opens.mem_map.2 (by simpa [hι] using hy)) =
    (orientationSheafBoundaryMap k M hf hn).hom.app (Opposite.op U) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((TopologicalSpace.Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U) y hy ≫
      (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _ J hE e y).hom := by
  have h := TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm (TopCat.ofHom ι)
    (orientationSheafBoundaryMapOfHomeomorph k M hf hn J hE e hι) (e y) U (by simpa [hι] using hy)
  rw [← orientationSheafBoundaryIsoOfHomeomorph_hom,
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIsoOfHomeomorph_hom,
    TopCat.Presheaf.germ_stalkSpecializes_assoc, germ_orientationSheafStalkIso_hom_assoc] at h
  exact h.symm

/-- `orientationSheafBoundaryMapOfHomeomorph_app_germ` followed by a morphism `h` out of the stalk
of `B` at `e y`, with both composites associated to the right. -/
theorem orientationSheafBoundaryMapOfHomeomorph_app_germ_assoc (hι : ∀ y, ι (e y) = y)
    (U : TopologicalSpace.Opens M) (y : (f.halfSpaceModelWithCorners hf).boundary M)
    (hy : (y : M) ∈ U) {Z : ModuleCat.{w} k}
    (h : (orientationSheaf k B J).presheaf.stalk (e y) ⟶ Z) :
    (orientationSheafBoundaryMapOfHomeomorph k M hf hn J hE e hι).hom.app (Opposite.op U) ≫
      (orientationSheaf k B J).presheaf.germ
        ((TopologicalSpace.Opens.map (TopCat.ofHom ι)).obj U) (e y)
        (TopologicalSpace.Opens.mem_map.2 (by simpa [hι] using hy)) ≫ h =
    (orientationSheafBoundaryMap k M hf hn).hom.app (Opposite.op U) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((TopologicalSpace.Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U) y hy ≫
      (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _ J hE e y).hom ≫ h :=
  -- not generated by `@[reassoc]`: the sections of the pushforward along `ι` over `U` are those
  -- over `ι⁻¹ U` only by unfolding, so `Category.assoc` does not match the left side
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (orientationSheafBoundaryMapOfHomeomorph_app_germ k M hf hn J hE e hι U y hy)
      h).trans <|
    (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

/-- A step of `orientationSheafBoundaryMapOfHomeomorph_eq`: the germ at `e y` of the image of a
section under `orientationSheafBoundaryMap`, carried to `B` along `e`, is the germ at `y` of its
image under `orientationSheafBoundaryMap`, sent to the stalk of `B` by
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph`. -/
private theorem orientationSheafBoundaryMap_comp_app_germ (hι : ∀ y, ι (e y) = y)
    (U : TopologicalSpace.Opens M) (y : (f.halfSpaceModelWithCorners hf).boundary M)
    (hy : (y : M) ∈ U) :
    (orientationSheafBoundaryMap k M hf hn ≫
        (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
          (TopCat.isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal e hι)).inv.app _ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom ι)).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _ J hE e).hom).hom.app
        (Opposite.op U) ≫
      (orientationSheaf k B J).presheaf.germ
        ((TopologicalSpace.Opens.map (TopCat.ofHom ι)).obj U) (e y)
        (TopologicalSpace.Opens.mem_map.2 (by simpa [hι] using hy)) =
    (orientationSheafBoundaryMap k M hf hn).hom.app (Opposite.op U) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((TopologicalSpace.Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U) y hy ≫
      (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _ J hE e y).hom := by
  have hc := TopCat.isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal e hι
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app]
  -- the composites meet at objects that agree only after unfolding the pushforward, where
  -- `simp only [Category.assoc]` does not see them
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ (germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom k _ J hE e
    _ y (TopologicalSpace.Opens.mem_map.2 (by simpa [hι] using hy))).symm).trans ?_
  have hP := TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app_hom_app_germ_assoc hc
    (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
      𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) U y hy
    (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _ J hE e y).hom
  rw [TopCat.Sheaf.pushforwardObjObjIso_hom_def, TopCat.Sheaf.pushforwardObjObjIso_hom_def,
    TopCat.Sheaf.pushforwardObjObjIso_hom_def] at hP
  -- the identities of `pushforwardObjObjIso_hom_def` sit between section objects that are equal
  -- only by unfolding the pushforward and `Sheaf.presheaf`, where `rw [Category.id_comp]` does
  -- not find them
  exact (whisker_eq _ ((Category.id_comp _).trans (Category.id_comp _))).symm.trans
    (hP.trans (Category.id_comp _))

/-- **`orientationSheafBoundaryMapOfHomeomorph` is `orientationSheafBoundaryMap` carried along
`e`.** It is `orientationSheafBoundaryMap`, into the pushforward of the orientation sheaf of `∂M`
along the inclusion `∂M → M`, read as a pushforward along `e` followed by `ι`
(`TopCat.Sheaf.pushforwardCompIsoOfEq`), followed by the pushforward along `ι` of the transport
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` of orientation sheaves along `e`. -/
theorem orientationSheafBoundaryMapOfHomeomorph_eq (hι : ∀ y, ι (e y) = y) :
    orientationSheafBoundaryMapOfHomeomorph k M hf hn J hE e hι =
      orientationSheafBoundaryMap k M hf hn ≫
        (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
          (TopCat.isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal e hι)).inv.app _ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom ι)).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _ J hE e).hom := by
  refine ((TopCat.Sheaf.pullbackPushforwardAdjunction _ _).homEquiv _ _).symm.injective
    (TopCat.Sheaf.hom_ext_of_stalkFunctor_map fun b ↦ ?_)
  obtain ⟨y, rfl⟩ := e.surjective b
  rw [← cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom ι)
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) (e y)).hom]
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  have hy : (y : M) ∈ U := by simpa [hι] using hU
  rw [TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm,
    TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm]
  exact (orientationSheafBoundaryMapOfHomeomorph_app_germ k M hf hn J hE e hι U y hy).trans
    (orientationSheafBoundaryMap_comp_app_germ k M hf hn J hE e hι U y hy).symm

/-- **`orientationSheafBoundaryMapOfHomeomorph` is an isomorphism on stalks** at every point
`ι b` of the range of `ι`: its adjoint transpose `orientationSheafBoundaryIsoOfHomeomorph` is an
isomorphism, and `ι`, which is the inclusion of `∂M` after `e⁻¹`, is inducing. -/
theorem isIso_stalkFunctor_map_orientationSheafBoundaryMapOfHomeomorph (hι : ∀ y, ι (e y) = y)
    (b : B) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (TopCat.ofHom ι b)).map
      (orientationSheafBoundaryMapOfHomeomorph k M hf hn J hE e hι).hom) := by
  have : IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction _ _).homEquiv _ _).symm
      (orientationSheafBoundaryMapOfHomeomorph k M hf hn J hE e hι)) := by
    rw [← orientationSheafBoundaryIsoOfHomeomorph_hom]
    infer_instance
  refine TopCat.Sheaf.isIso_stalkFunctor_map_of_isIso_homEquiv_symm (f := TopCat.ofHom ι) ?_ _ b
  rw [TopCat.ofHom_eq_isoOfHomeo_inv_comp_ofHom_subtypeVal e hι]
  exact IsInducing.subtypeVal.comp e.symm.isInducing

end SymplecticGeometry

end
