/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.FlatCoefficients
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Closed

/-!
# `𝓗⁰` of relative cones with flat coefficients, through the orientation line

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
orientation line `L = k ⊗ o_F`, `N` a subset of a space `M`, and `Z` a monotone map from the
compact sets of a space `W` to the closed subsets of `M`. For a flat `k`-module `V` and a natural
isomorphism `e : H ⊗ V ≅ Hom_k(L, H) ⊗ P` of functors of a `k`-module `H`, this file builds the
isomorphism of K-presheaves on `W`

`H⁰(cone of univ ×ˢ N ⊆ F × M along {0} ×ˢ Z K, degree b + p; V) ≅
  H⁰(cone of N ⊆ M along Z K, degree p; k) ⊗ P`,

`SymplecticGeometry.relativeConeOrientationLineCrossTensorIso`, for every cone degree `p : ℕ`. It
is the inverse of the change of coefficients on relative cones
(`SymplecticGeometry.relativeConeHomologyZeroTensorIso`), then `e`, then the inverse of the cross
product with the orientation line on relative cones
(`SymplecticGeometry.relativeConeOrientationLineCrossOf`) tensored with `P`; that cross product is
an isomorphism at closed supports by
`SymplecticGeometry.isIso_relativeConeOrientationLineCrossOf`.

It is the form for relative cones of `SymplecticGeometry.orientationLineCrossTensorIso`, on local
homology, and follows its construction; like it, it comes with its composite with the cross
product (`SymplecticGeometry.relativeConeOrientationLineCrossTensorIso_hom_app_comp`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Sections 3.A and 3.B.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Lemma A.6.4, for the relative
  cone.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set Module TopologicalSpace
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

variable {M : Type w} [TopologicalSpace M] (N : Set M) (p : ℕ) {W : TopCat.{w}}
  (Z : Compacts W →o Set M) {V P : ModuleCat.{w} k} [Module.Flat k V]

/-- **`𝓗⁰` of relative cones along `{0} × Z K` with flat coefficients, through the orientation
line of `F`.** Let `L = k ⊗ o_F` and `b = dim F`. For a subset `N` of a space `M`, a cone degree
`p`, a monotone map `Z` from the compact sets of `W` to the closed sets of `M`, a flat `k`-module
`V` and a natural isomorphism `e : H ⊗ V ≅ Hom_k(L, H) ⊗ P` of functors of a `k`-module `H`, the
isomorphism of K-presheaves on `W` from `K ↦ H⁰` of the relative cone of `univ ×ˢ N ⊆ F × M`
along `{0} ×ˢ Z K` in degree `b + p` with coefficients `V` to `K ↦ (H⁰` of the relative cone of
`N ⊆ M` along `Z K` in degree `p` with coefficients `k) ⊗ P`: the inverse of the change of
coefficients `SymplecticGeometry.relativeConeHomologyZeroTensorIso`, then `e`, then the inverse
of the cross product `SymplecticGeometry.relativeConeOrientationLineCrossOf` tensored with `P`. -/
def relativeConeOrientationLineCrossTensorIso
    (e : tensorRight V ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight P)
    (hZ : ∀ K, IsClosed (Z K)) :
    relativeConeKPresheafOf V (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ≅
      (relativeConeKPresheafOf (ModuleCat.of k k) N Z p ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ⋙
        tensorRight P :=
  haveI := isIso_relativeConeOrientationLineCrossOf k F N Z p hZ
  (relativeConeHomologyZeroTensorIso (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
      (finrank ℝ F + p) V).symm ≪≫
    Functor.isoWhiskerLeft (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (relativeConeOrientationLineCrossOf k F N p Z)).symm
      (tensorRight P)

theorem relativeConeOrientationLineCrossTensorIso_def
    (e : tensorRight V ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight P)
    (hZ : ∀ K, IsClosed (Z K)) :
    relativeConeOrientationLineCrossTensorIso k F N p Z e hZ =
      haveI := isIso_relativeConeOrientationLineCrossOf k F N Z p hZ
      (relativeConeHomologyZeroTensorIso (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
          (finrank ℝ F + p) V).symm ≪≫
        Functor.isoWhiskerLeft (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
          (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p) ⋙
            HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) e ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (asIso (relativeConeOrientationLineCrossOf k F N p Z)).symm
          (tensorRight P) :=
  (rfl)

/-- **`relativeConeOrientationLineCrossTensorIso` followed by the cross product.** At a compact
set `K`, the isomorphism followed by the cross product with the orientation line of `F` on
relative cones, tensored with `P`, is the inverse of the change of coefficients
`H⁰(cone; k) ⊗ V ≅ H⁰(cone; V)` of the relative cone of `univ ×ˢ N ⊆ F × M` along
`{0} ×ˢ Z K`, followed by `e`. -/
theorem relativeConeOrientationLineCrossTensorIso_hom_app_comp
    (e : tensorRight V ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight P)
    (hZ : ∀ K, IsClosed (Z K)) (K : (Compacts W)ᵒᵖ) :
    (relativeConeOrientationLineCrossTensorIso k F N p Z e hZ).hom.app K ≫
        ((relativeConeOrientationLineCrossOf k F N p Z).app K ▷ P) =
      -- `(… :)` elaborates the change of coefficients before it meets the expected type; unifying
      -- its type with that of the left side first does not finish within the default limits.
      (relativeConeHomologyZeroTensorIso (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
          (finrank ℝ F + p) V :).inv.app K ≫ e.hom.app _ := by
  have := isIso_relativeConeOrientationLineCrossOf k F N Z p hZ
  rw [relativeConeOrientationLineCrossTensorIso_def]
  simp [← MonoidalCategory.comp_whiskerRight]

end SymplecticGeometry
