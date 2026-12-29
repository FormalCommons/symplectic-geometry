/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
public import SymplecticGeometry.Topology.Sheaves.BaseChange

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

## Main definitions and results

* `SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph`: the isomorphism `ι^* 𝔬_M ≅ 𝔬_B`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIsoOfHomeomorph_hom`: its
  stalk maps.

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
      (by ext b; obtain ⟨y, rfl⟩ := e.surjective b; simp [hι])).app _).symm ≪≫
    (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e)).app _ ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e).hom).mapIso
      (orientationSheafBoundaryIso k M hf hn) ≪≫
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _ J hE e

theorem orientationSheafBoundaryIsoOfHomeomorph_def (hι : ∀ y, ι (e y) = y) :
    orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι =
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (by ext b; obtain ⟨y, rfl⟩ := e.surjective b; simp [hι])).app _).symm ≪≫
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

end SymplecticGeometry

end
