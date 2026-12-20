/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.OnePoint
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero

/-!
# The cohomology of local chains in degree `0` as an extension by zero

Let `M` be a Hausdorff space modelled on a finite-dimensional real normed space `E` with
`finrank ℝ E = n`, a topological `n`-manifold without boundary (dimension `0` included), `X ⊆ M`
closed, `k` a ring and `𝔬 = orientationSheaf k M 𝓘(ℝ, E)` the orientation sheaf of `M`. Write
`i : X → M` for the inclusion and `f = OnePoint.coeHom X : X → OnePoint X` for the open embedding
of `X` in its one-point compactification. This file defines the sheaf
`onePointOrientationSheaf E X k = f_! i^* 𝔬` on `OnePoint X`, where `f_!` is the extension by zero
and `i^*` the sheaf pullback, and shows that the cohomology in degree `0` of the local chains along
`X`, `localChainKPresheaf (ModuleCat.of k k) (relativeConeSupport X) n` on `OnePoint X`, is its
K-presheaf.

The proof is that of `SymplecticGeometry.relativeConeHomologyZeroIso`, for the relative cone, with
the orientation sheaf of a manifold without boundary in place of `j_! j^* 𝔬`. The stalk of the
sheaf `𝒢_X = localChainOnePointHomologyZeroSheaf` at the point at infinity vanishes
(`SymplecticGeometry.isZero_stalk_infty_localChainOnePointHomologyZeroSheaf`), so `𝒢_X` is the
extension by zero `f_! f^* 𝒢_X` of its pullback to `X`
(`Topology.IsOpenEmbedding.extendByZeroObjPullbackObjIso`). That pullback is `i^*` of the sheaf of
Tau Ceti's orientation K-sheaf `TauCeti.orientationKSheaf` on `M`
(`SymplecticGeometry.localChainOnePointHomologyZeroSheafPullbackIso`), which is isomorphic to `𝔬`
(`SymplecticGeometry.orientationSheafIso`). Finally, the equivalence of sheaves and K-sheaves
(`TopCat.sheafEquivKSheaf`) turns the isomorphism of sheaves into one of K-presheaves.

This is Pardon's identification, in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in
arXiv:1309.2370v4)], of the cohomology in degree `0` of local chains with the orientation sheaf,
for a manifold without boundary, written on `OnePoint X` with coefficients extended by zero from
`X`.

## Main definitions

* `SymplecticGeometry.onePointOrientationSheaf E X k`: the sheaf `f_! i^* 𝔬` on `OnePoint X`.
* `SymplecticGeometry.localChainOnePointHomologyZeroSheafIso`: the isomorphism of sheaves
  `𝒢_X ≅ onePointOrientationSheaf E X k` on `OnePoint X`.
* `SymplecticGeometry.localChainOnePointHomologyZeroIso`: the cohomology in degree `0` of
  `localChainKPresheaf (ModuleCat.of k k) (relativeConeSupport X) n` on `OnePoint X` is isomorphic
  to the K-presheaf of `f_! i^* 𝔬`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology HomologicalComplex Module TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] {X : Set M}
  (k : Type w) [Ring k]

variable (E) (X) in
/-- The sheaf `f_! i^* 𝔬` on `OnePoint X`, for a subset `X` of a Hausdorff space `M` charted on a
finite-dimensional real normed space `E`: the orientation sheaf `𝔬 = orientationSheaf k M 𝓘(ℝ, E)`
of `M`, pulled back along the inclusion `i : X → M`, and extended by zero along the open embedding
`f = OnePoint.coeHom X : X → OnePoint X`. -/
def onePointOrientationSheaf : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (OnePoint X)) :=
  (OnePoint.isOpenEmbedding_coeHom.extendByZero (ModuleCat.{w} k)).obj
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
      (orientationSheaf k M 𝓘(ℝ, E)))

variable (E) (X) in
lemma onePointOrientationSheaf_def :
    onePointOrientationSheaf E X k =
      (OnePoint.isOpenEmbedding_coeHom.extendByZero (ModuleCat.{w} k)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
          (orientationSheaf k M 𝓘(ℝ, E))) :=
  (rfl)

/-- **The degree-`0` sheaf of local chains on `OnePoint X` is `f_! i^* 𝔬`.** For a closed subset
`X` of a Hausdorff space `M` charted on a real normed space `E` of finite dimension `n`, a
topological `n`-manifold without boundary, and a ring `k`, the sheaf
`localChainOnePointHomologyZeroSheaf (ModuleCat.of k k) hX hn` on `OnePoint X` is isomorphic to
`onePointOrientationSheaf E X k`, the extension by zero along `f : X → OnePoint X` of the sheaf
pullback along the inclusion `i : X → M` of the orientation sheaf `orientationSheaf k M 𝓘(ℝ, E)`.
-/
def localChainOnePointHomologyZeroSheafIso (hX : IsClosed X) (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroSheaf (ModuleCat.of k k) hX hn ≅
      onePointOrientationSheaf E X k :=
  (OnePoint.isOpenEmbedding_coeHom.extendByZeroObjPullbackObjIso fun _ hy ↦
      OnePoint.notMem_range_coe_iff.1 (OnePoint.coe_coeHom (X := X) ▸ hy) ▸
        isZero_stalk_infty_localChainOnePointHomologyZeroSheaf _ hX hn).symm ≪≫
    (OnePoint.isOpenEmbedding_coeHom.extendByZero _).mapIso
      (localChainOnePointHomologyZeroSheafPullbackIso _ hX hn ≪≫
        (TopCat.Sheaf.pullback _ _).mapIso (orientationSheafIso k M).symm) ≪≫
    eqToIso (onePointOrientationSheaf_def E X k).symm

lemma localChainOnePointHomologyZeroSheafIso_def (hX : IsClosed X) (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroSheafIso k hX hn =
      (OnePoint.isOpenEmbedding_coeHom.extendByZeroObjPullbackObjIso fun _ hy ↦
          OnePoint.notMem_range_coe_iff.1 (OnePoint.coe_coeHom (X := X) ▸ hy) ▸
            isZero_stalk_infty_localChainOnePointHomologyZeroSheaf _ hX hn).symm ≪≫
        (OnePoint.isOpenEmbedding_coeHom.extendByZero _).mapIso
          (localChainOnePointHomologyZeroSheafPullbackIso _ hX hn ≪≫
            (TopCat.Sheaf.pullback _ _).mapIso (orientationSheafIso k M).symm) ≪≫
        eqToIso (onePointOrientationSheaf_def E X k).symm :=
  (rfl)

/-- **The cohomology in degree `0` of local chains along a closed subset.** For a closed subset
`X` of a Hausdorff space `M` charted on a real normed space `E` of finite dimension `n`, a
topological `n`-manifold without boundary (dimension `0` included), and a ring `k`, the cohomology
in degree `0` of the local chains `K ↦ C_(n - •)(M, M ∖ (K ∩ X))` on `OnePoint X`,
`localChainKPresheaf (ModuleCat.of k k) (relativeConeSupport X) n`, is isomorphic, as a
K-presheaf, to the K-presheaf of the sheaf `onePointOrientationSheaf E X k = f_! i^* 𝔬` on
`OnePoint X`. Here `𝔬 = orientationSheaf k M 𝓘(ℝ, E)`, `i : X → M` and `f : X → OnePoint X` are
the inclusions, `f_!` is the extension by zero and `i^*` the sheaf pullback. It is the image under
the equivalence of sheaves and K-sheaves of `localChainOnePointHomologyZeroSheafIso`. -/
def localChainOnePointHomologyZeroIso (hX : IsClosed X) (hn : finrank ℝ E = n) :
    localChainKPresheaf (X := TopCat.of (OnePoint X)) (ModuleCat.of k k) (relativeConeSupport X)
          n ⋙
        homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ≅
      (onePointOrientationSheaf E X k).presheaf.toKPresheaf :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  eqToIso (localChainOnePointHomologyZeroKSheaf_obj _ hX hn).symm ≪≫
    (ObjectProperty.ι _).mapIso
      (((TopCat.sheafEquivKSheaf _ _).counitIso.app _).symm ≪≫
        (TopCat.sheafEquivKSheaf _ _).functor.mapIso
          (eqToIso (localChainOnePointHomologyZeroSheaf_def _ hX hn).symm ≪≫
            localChainOnePointHomologyZeroSheafIso k hX hn)) ≪≫
    eqToIso (TopCat.sheafEquivKSheaf_functor_obj_obj _ _ _)

lemma localChainOnePointHomologyZeroIso_def (hX : IsClosed X) (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroIso k hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      eqToIso (localChainOnePointHomologyZeroKSheaf_obj _ hX hn).symm ≪≫
        (ObjectProperty.ι _).mapIso
          (((TopCat.sheafEquivKSheaf _ _).counitIso.app _).symm ≪≫
            (TopCat.sheafEquivKSheaf _ _).functor.mapIso
              (eqToIso (localChainOnePointHomologyZeroSheaf_def _ hX hn).symm ≪≫
                localChainOnePointHomologyZeroSheafIso k hX hn)) ≪≫
        eqToIso (TopCat.sheafEquivKSheaf_functor_obj_obj _ _ _) :=
  (rfl)

end SymplecticGeometry

end
