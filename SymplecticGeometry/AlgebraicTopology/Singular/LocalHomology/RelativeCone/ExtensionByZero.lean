/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.InteriorUnion
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.OnePoint
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero

/-!
# The cohomology of the relative cone in degree `0` as an extension by zero

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `X ⊆ M` closed, `N` a tame boundary
subset of `M`, `k` a ring and `𝔬 = orientationSheaf k M I` the orientation sheaf of `M`, for a
model `I` on a space of dimension `n + 1` that gives `M` the interior `M°` of `𝓡∂ (n + 1)`. Write
`W = M° ∪ int N` (`ModelWithCorners.interiorUnionInteriorOpens`) with inclusion `j : W → M`,
`i : X → M` for the inclusion, and `f = OnePoint.coeHom X : X → OnePoint X` for the open embedding
of `X` in its one-point compactification. This file defines the sheaf
`relativeConeOrientationSheaf = f_! i^* j_! j^* 𝔬` on `OnePoint X`, where `j_!` and `f_!` are
extensions by zero and `i^*` is the sheaf pullback, and shows that the cohomology in degree `0` of
the relative cone `relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)` on `OnePoint X` is its
K-presheaf.

The isomorphism is assembled from three pieces. The stalk of the sheaf
`𝒢_X = relativeConeOnePointHomologyZeroSheaf` at the point at infinity vanishes
(`SymplecticGeometry.isZero_stalk_infty_relativeConeOnePointHomologyZeroSheaf`), so `𝒢_X` is the
extension by zero `f_! f^* 𝒢_X` of its pullback to `X`
(`Topology.IsOpenEmbedding.extendByZeroObjPullbackObjIso`). That pullback is `i^*` of the sheaf
`𝒢` of the cohomology of the relative cone on `M`
(`SymplecticGeometry.relativeConeOnePointHomologyZeroSheafPullbackIso`), and `𝒢 ≅ j_! j^* 𝔬`
(`SymplecticGeometry.relativeConeHomologyZeroSheafIso`). Finally, the equivalence of sheaves and
K-sheaves (`TopCat.sheafEquivKSheaf`) turns the isomorphism of sheaves into one of K-presheaves.

This is Pardon's identification, in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in
arXiv:1309.2370v4)], of the cohomology in degree `0` of the cone with the orientation sheaf
extended by zero, written on `OnePoint X` with coefficients extended by zero from `X`.

## Main definitions

* `SymplecticGeometry.relativeConeOrientationSheaf`: the sheaf `f_! i^* j_! j^* 𝔬` on `OnePoint X`.
* `SymplecticGeometry.relativeConeOnePointHomologyZeroSheafIso`: the isomorphism of sheaves
  `𝒢_X ≅ relativeConeOrientationSheaf` on `OnePoint X`.
* `SymplecticGeometry.relativeConeHomologyZeroIso`: the cohomology in degree `0` of
  `relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)` is isomorphic to the K-presheaf of
  `f_! i^* j_! j^* 𝔬`.
* `SymplecticGeometry.onePointOrientationRelBoundarySheaf`: for `M` charted on the half-space
  where a nonzero functional is nonnegative, the sheaf `f_! i^* 𝔬_(M rel ∂)` on `OnePoint X`,
  with `𝔬_(M rel ∂)` the orientation sheaf of `M` relative to its boundary, and
  `SymplecticGeometry.relativeConeOrientationSheafEmptyIso`: for `N = ∅`, it is
  `relativeConeOrientationSheaf`, since `W` is then the interior of `M` and
  `j_! j^* 𝔬 ≅ 𝔬_(M rel ∂)` (`SymplecticGeometry.orientationRelBoundarySheafIso`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology HomologicalComplex
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {X N : Set M}
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (k : Type w) [Ring k]

variable (n) (I) (X N) in
/-- The sheaf `f_! i^* j_! j^* 𝔬` on `OnePoint X`, for subsets `X` and `N` of `M`: the orientation
sheaf `𝔬 = orientationSheaf k M I` restricted to the open subset `W = M° ∪ int N`
(`ModelWithCorners.interiorUnionInteriorOpens`, with `M°` the interior of `M` for `𝓡∂ (n + 1)`),
extended by zero along the inclusion `j : W → M`, pulled back along the inclusion `i : X → M`,
and extended by zero along the open embedding `f = OnePoint.coeHom X : X → OnePoint X`. -/
def relativeConeOrientationSheaf : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (OnePoint X)) :=
  (OnePoint.isOpenEmbedding_coeHom.extendByZero (ModuleCat.{w} k)).obj
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
      ((((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).extendByZero
          (ModuleCat.{w} k)).obj
        (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
          Opens (TopCat.of M)).sheafRestrict.obj (orientationSheaf k M I))))

variable (n) (I) (X N) in
lemma relativeConeOrientationSheaf_def :
    relativeConeOrientationSheaf n X N I k =
      (OnePoint.isOpenEmbedding_coeHom.extendByZero (ModuleCat.{w} k)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
          ((((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).extendByZero
              (ModuleCat.{w} k)).obj
            (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
              Opens (TopCat.of M)).sheafRestrict.obj (orientationSheaf k M I)))) :=
  (rfl)

/-- **The cohomology sheaf of the relative cone on `OnePoint X` is `f_! i^* j_! j^* 𝔬`.** For a
closed subset `X` of a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`,
a ring `k` and a model `I` on a space of dimension `n + 1` that gives `M` the interior of
`𝓡∂ (n + 1)`, the sheaf `relativeConeOnePointHomologyZeroSheaf (ModuleCat.of k k) hX hN` on
`OnePoint X` is isomorphic to `relativeConeOrientationSheaf n X N I k`, the extension by zero
along `f : X → OnePoint X` of the sheaf pullback along `i : X → M` of `j_! j^* 𝔬`, where
`𝔬 = orientationSheaf k M I` and `j` is the inclusion of `W = M° ∪ int N`. -/
def relativeConeOnePointHomologyZeroSheafIso (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeOnePointHomologyZeroSheaf (ModuleCat.of k k) hX hN ≅
      relativeConeOrientationSheaf n X N I k :=
  (OnePoint.isOpenEmbedding_coeHom.extendByZeroObjPullbackObjIso fun _ hy ↦
      OnePoint.notMem_range_coe_iff.1 (OnePoint.coe_coeHom (X := X) ▸ hy) ▸
        isZero_stalk_infty_relativeConeOnePointHomologyZeroSheaf _ hX hN).symm ≪≫
    (OnePoint.isOpenEmbedding_coeHom.extendByZero _).mapIso
      (relativeConeOnePointHomologyZeroSheafPullbackIso _ hX hN ≪≫
        (TopCat.Sheaf.pullback _ _).mapIso (relativeConeHomologyZeroSheafIso k hE hI hN)) ≪≫
    eqToIso (relativeConeOrientationSheaf_def n X N I k).symm

lemma relativeConeOnePointHomologyZeroSheafIso_def (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeOnePointHomologyZeroSheafIso k hE hI hX hN =
      (OnePoint.isOpenEmbedding_coeHom.extendByZeroObjPullbackObjIso fun _ hy ↦
          OnePoint.notMem_range_coe_iff.1 (OnePoint.coe_coeHom (X := X) ▸ hy) ▸
            isZero_stalk_infty_relativeConeOnePointHomologyZeroSheaf _ hX hN).symm ≪≫
        (OnePoint.isOpenEmbedding_coeHom.extendByZero _).mapIso
          (relativeConeOnePointHomologyZeroSheafPullbackIso _ hX hN ≪≫
            (TopCat.Sheaf.pullback _ _).mapIso (relativeConeHomologyZeroSheafIso k hE hI hN)) ≪≫
        eqToIso (relativeConeOrientationSheaf_def n X N I k).symm :=
  (rfl)

/-- **The cohomology in degree `0` of the relative cone.** For a closed subset `X` of a Hausdorff
`(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, a ring `k` and a model `I` on a
space of dimension `n + 1` that gives `M` the interior of `𝓡∂ (n + 1)`, the cohomology in degree
`0` of the relative cone `relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)` on `OnePoint X`
is isomorphic, as a K-presheaf, to the K-presheaf of the sheaf
`relativeConeOrientationSheaf n X N I k = f_! i^* j_! j^* 𝔬` on `OnePoint X`. Here
`𝔬 = orientationSheaf k M I`, `j` is the inclusion of `W = M° ∪ int N`,
`i : X → M` and `f : X → OnePoint X` are the inclusions, `j_!` and `f_!` are extensions by zero
and `i^*` is the sheaf pullback. It is the image under the equivalence of sheaves and K-sheaves of
`relativeConeOnePointHomologyZeroSheafIso`. -/
def relativeConeHomologyZeroIso (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1) ⋙
        homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ≅
      (relativeConeOrientationSheaf n X N I k).presheaf.toKPresheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  eqToIso (relativeConeOnePointHomologyZeroKSheaf_obj _ hX hN).symm ≪≫
    (ObjectProperty.ι _).mapIso
      (((TopCat.sheafEquivKSheaf _ _).counitIso.app _).symm ≪≫
        (TopCat.sheafEquivKSheaf _ _).functor.mapIso
          (eqToIso (relativeConeOnePointHomologyZeroSheaf_def _ hX hN).symm ≪≫
            relativeConeOnePointHomologyZeroSheafIso k hE hI hX hN)) ≪≫
    eqToIso (TopCat.sheafEquivKSheaf_functor_obj_obj _ _ _)

lemma relativeConeHomologyZeroIso_def (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroIso k hE hI hX hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      eqToIso (relativeConeOnePointHomologyZeroKSheaf_obj _ hX hN).symm ≪≫
        (ObjectProperty.ι _).mapIso
          (((TopCat.sheafEquivKSheaf _ _).counitIso.app _).symm ≪≫
            (TopCat.sheafEquivKSheaf _ _).functor.mapIso
              (eqToIso (relativeConeOnePointHomologyZeroSheaf_def _ hX hN).symm ≪≫
                relativeConeOnePointHomologyZeroSheafIso k hE hI hX hN)) ≪≫
        eqToIso (TopCat.sheafEquivKSheaf_functor_obj_obj _ _ _) :=
  (rfl)

/-! ### The case `N = ∅`

For `N = ∅`, the open set `W = M° ∪ int N` is the interior of `M`, so for `M` charted on a
half-space `{x | 0 ≤ f x}` the sheaf `j_! j^* 𝔬` is the orientation sheaf of `M` relative to its
boundary (`orientationRelBoundarySheafIso`). -/

section Empty

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M]

variable (X) in
/-- The sheaf `ι_! i^* 𝔬_(M rel ∂)` on `OnePoint X`, for `X ⊆ M` and `M` charted on the
half-space `{x | 0 ≤ f x}` with `f ≠ 0`: the orientation sheaf `𝔬_(M rel ∂)` of `M` relative to
its boundary (`orientationRelBoundarySheaf`), pulled back along the inclusion `i : X → M` and
extended by zero along the open embedding `ι = OnePoint.coeHom X : X → OnePoint X`. -/
def onePointOrientationRelBoundarySheaf (hf : f ≠ 0) :
    TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (OnePoint X)) :=
  (OnePoint.isOpenEmbedding_coeHom.extendByZero (ModuleCat.{w} k)).obj
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
      (orientationRelBoundarySheaf k M hf))

variable (X) in
lemma onePointOrientationRelBoundarySheaf_def (hf : f ≠ 0) :
    onePointOrientationRelBoundarySheaf X k hf =
      (OnePoint.isOpenEmbedding_coeHom.extendByZero (ModuleCat.{w} k)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
          (orientationRelBoundarySheaf k M hf)) :=
  (rfl)

variable (X) in
/-- For `N = ∅` and `M` charted on a half-space `{x | 0 ≤ f x}`, `f ≠ 0`, whose model gives `M`
the interior of `𝓡∂ (n + 1)`, the sheaf `relativeConeOrientationSheaf n X ∅ _ k = ι_! i^* j_! j^* 𝔬`
is `ι_! i^* 𝔬_(M rel ∂)`: here `j` is the inclusion of the interior of `M`, and
`j_! j^* 𝔬 ≅ 𝔬_(M rel ∂)` by `orientationRelBoundarySheafIso`. -/
def relativeConeOrientationSheafEmptyIso (hf : f ≠ 0)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    relativeConeOrientationSheaf n X ∅ (f.halfSpaceModelWithCorners hf) k ≅
      onePointOrientationRelBoundarySheaf X k hf :=
  eqToIso (relativeConeOrientationSheaf_def n X ∅ _ k) ≪≫
    (OnePoint.isOpenEmbedding_coeHom.extendByZero _).mapIso
      ((TopCat.Sheaf.pullback _ _).mapIso
        (eqToIso (by rw [ModelWithCorners.interiorUnionInteriorOpens_empty, hI]) ≪≫
          (orientationRelBoundarySheafIso k M hf).symm)) ≪≫
    eqToIso (onePointOrientationRelBoundarySheaf_def X k hf).symm

variable (X) in
lemma relativeConeOrientationSheafEmptyIso_def (hf : f ≠ 0)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    relativeConeOrientationSheafEmptyIso X k hf hI =
      eqToIso (relativeConeOrientationSheaf_def n X ∅ _ k) ≪≫
        (OnePoint.isOpenEmbedding_coeHom.extendByZero _).mapIso
          ((TopCat.Sheaf.pullback _ _).mapIso
            (eqToIso (by rw [ModelWithCorners.interiorUnionInteriorOpens_empty, hI]) ≪≫
              (orientationRelBoundarySheafIso k M hf).symm)) ≪≫
        eqToIso (onePointOrientationRelBoundarySheaf_def X k hf).symm :=
  (rfl)

end Empty

end SymplecticGeometry

end
