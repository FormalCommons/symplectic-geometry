/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph

/-!
# The slice isomorphism under a local homeomorphism, on `HalfSpaceOrSelf` models

`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'`
(`Slice/LocalHomeomorph.lean`) compares the slice isomorphisms of a normal coordinate `ν` of a
slice `C ⊆ T` and of `ν ∘ f` on `f⁻¹(C) ⊆ T'`, for a local homeomorphism `f : T' → T`, read on a
space `C''` through a local homeomorphism `φ : C'' → f⁻¹(C)`. It asks `T'` and `T` to be charted
on one model space, and `C''` and the slices on another.

Here the ambient spaces are charted on `HalfSpaceOrSelf m` and `HalfSpaceOrSelf n`, and `C''` and
the slices on `HalfSpaceOrSelf m'` and `HalfSpaceOrSelf n'`, with `m = n` and `m' = n'` given as
equations, which need not hold by unfolding. The comparisons of orientation sheaves along `f`,
along `f_C ∘ φ` and along `φ` are then those of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`
(`OrientationSheaf/Equivariant.lean`):
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`.

After substituting the equations, these comparisons are those of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`
(`orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl`), and the statement is the one above.
The comparisons around a commutative square of local homeomorphisms in this setting are
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps,
  here for slices of spaces charted on half-spaces of dimensions equal by a proof) and
  Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Manifold Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {m n m' n' : ℕ}
  {T : Type w} [TopologicalSpace T] [ChartedSpace (HalfSpaceOrSelf.{w} n) T] [T2Space T]
  {T' : Type w} [TopologicalSpace T'] [ChartedSpace (HalfSpaceOrSelf.{w} m) T'] [T2Space T']
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}
  (h : IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} n)
    (modelWithCornersHalfSpaceOrSelf.{w} n') ν C)
  (k : Type w) [CommRing k]

/-- **The slice isomorphism of sheaves under a local homeomorphism, on `HalfSpaceOrSelf` models of
equal dimensions.** The statement of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'` for
`T'` and `T` charted on `HalfSpaceOrSelf m` and `HalfSpaceOrSelf n` with `m = n`, and for `C''`
and the slices `C` and `f⁻¹(C)` charted on `HalfSpaceOrSelf m'` and `HalfSpaceOrSelf n'` with
`m' = n'`. Write `g = f_C ∘ φ : C'' → C` and `j = i' ∘ φ : C'' → T'`. Two morphisms
`g^* Hom(Λ, i^* (orientationSheaf k T _)) ⟶ orientationSheaf k C'' _` agree:

* `g^*` of `sliceOrientationSheafIso` of `ν`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` along `g`;
* the twist moved past `g^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `g^* i^* ≅ j^* f^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by `j^*` of
  the comparison `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` along `f` and by the
  identification `j^* ≅ φ^* i'^*`; then the twist moved back before `φ^*`, `φ^*` of
  `sliceOrientationSheafIso` of `ν ∘ f`, and the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` along `φ`. -/
theorem
    pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq
    (hmn : m = n) (hmn' : m' = n') {f : C(T', T)} (hf : IsLocalHomeomorph f)
    (h' : IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} m)
      (modelWithCornersHalfSpaceOrSelf.{w} n') (ν ∘ f) (f ⁻¹' C))
    {C'' : Type w} [TopologicalSpace C''] [T2Space C''] [ChartedSpace (HalfSpaceOrSelf.{w} m') C'']
    {φ : C(C'', f ⁻¹' C)} (hφ : IsLocalHomeomorph φ) {g : C(C'', C)} (hg : IsLocalHomeomorph g)
    {j : C(C'', T')} (hgφ : (f.restrictPreimage C).comp φ = g)
    (hjφ : (ContinuousMap.subtypeVal (f ⁻¹' C)).comp φ = j) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hmn' g hg).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (TopCat.ofHom g)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T (modelWithCornersHalfSpaceOrSelf.{w} n))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom j ≫ TopCat.ofHom f) (by subst hgφ hjφ; rfl)).hom.app
            (orientationSheaf k T (modelWithCornersHalfSpaceOrSelf.{w} n)) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
            (g := TopCat.ofHom f) rfl).inv.app
            (orientationSheaf k T (modelWithCornersHalfSpaceOrSelf.{w} n)) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hmn f hf).hom ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom φ)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C))) (h := TopCat.ofHom j)
            (by subst hjφ; rfl)).inv.app
            (orientationSheaf k T' (modelWithCornersHalfSpaceOrSelf.{w} m))) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (TopCat.ofHom φ)).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)))).obj
          (orientationSheaf k T' (modelWithCornersHalfSpaceOrSelf.{w} m))) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ)).map
        (h'.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hmn' φ hφ).hom := by
  let := h.chartedSpace
  let := h'.chartedSpace
  subst hmn hmn'
  simp only [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl]
  exact h.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
    k hf h' _ hφ hg hgφ hjφ

end IsNormalCoordinate

end SymplecticGeometry

end
