/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelBoundaryKSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ZeroSectionCross
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.LineTwist

/-!
# The cross product with the orientation line over a manifold with boundary, relative form

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
integral orientation line `o_F`, and `L = k ⊗ o_F`. Let `M` be a Hausdorff space charted on the
half-space `{x | 0 ≤ f x}` of a finite-dimensional real normed space `E` of dimension `n`, for a
nonzero functional `f`, and `z : M → F × M` the zero section.

The product `F × M` is charted on the half-space of `f ∘L snd` on `F × E`
(`ContinuousLinearMap.prodHalfSpaceChartedSpace`), so its local homology K-presheaf in
degree `b + n = dim (F × E)` is a K-sheaf by Tau Ceti's
`TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`:
this is `SymplecticGeometry.prodOrientationRelBoundaryKSheaf`, the analogue for a base with
boundary of `SymplecticGeometry.prodOrientationKSheaf`.

The cross product with the orientation line `SymplecticGeometry.orientationLineCrossKPresheafHom`
in degree `n` goes from the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of `M`
(`SymplecticGeometry.orientationRelBoundaryKSheaf`) to `K ↦ Hom_k(L, H_(b+n)(F × M, F × M ∖ z(K);
k))`, the pullback along `z` of that K-sheaf of `F × M` composed with `ihom L`. Over any Hausdorff
space this morphism is an isomorphism (`SymplecticGeometry.isIso_orientationLineCrossKPresheafHom`),
so it is an isomorphism of K-sheaves on `M`
(`SymplecticGeometry.orientationLineCrossRelBoundaryKSheafIso`), an instance of
`SymplecticGeometry.orientationLineCrossKSheafIsoOf`.

If `M` has dimension `0`, no nonzero `f` exists; then `M` has no boundary, and
`SymplecticGeometry.orientationLineCrossKSheafIso` applies.

## Main definitions

* `SymplecticGeometry.prodOrientationRelBoundaryKSheaf`: the local homology K-sheaf of `F × M`
  in degree `dim F + dim E`.
* `SymplecticGeometry.orientationLineCrossRelBoundaryKSheafIso`: the cross product with the
  orientation line of `F` as an isomorphism of K-sheaves on `M`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the relative cross
  product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix A.1 (K-sheaves) and
  Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Module
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti
open TopCat (zeroSectionProd injective_zeroSectionProd)

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M] (hf : f ≠ 0)

/-- The local homology K-sheaf `K ↦ H_(b+n)(F × M, F × M ∖ K; k)` of `F × M`, with `b = dim F` and
`n = dim E`, for a Hausdorff space `M` charted on the half-space `{x | 0 ≤ f x}`, `f ≠ 0`. It is a
K-sheaf because `F × M` is charted on the half-space of `f ∘L snd` on `F × E`
(`ContinuousLinearMap.prodHalfSpaceChartedSpace`), of dimension `b + n`
(`TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`). -/
@[expose] def prodOrientationRelBoundaryKSheaf :
    TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of (F × M)) :=
  ⟨localHomologyKPresheaf (ModuleCat.of k k) (F × M) (finrank ℝ F + finrank ℝ E),
    letI := ContinuousLinearMap.prodHalfSpaceChartedSpace F f M
    isKSheaf_localHomologyKPresheaf_halfSpace (ModuleCat.of k k)
      (ContinuousLinearMap.comp_snd_ne_zero F hf)
      (Module.finrank_prod (R := ℝ) (M := F) (M' := E))⟩

@[simp]
theorem prodOrientationRelBoundaryKSheaf_obj :
    (prodOrientationRelBoundaryKSheaf k F M hf).obj =
      localHomologyKPresheaf (ModuleCat.of k k) (F × M) (finrank ℝ F + finrank ℝ E) :=
  (rfl)

/-- `orientationLineCrossKPresheafHom` over a base with boundary, as an isomorphism of K-sheaves
on `M`: from the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of `M` (`orientationRelBoundaryKSheaf`) to the
pullback along the zero section of the local homology K-sheaf of `F × M`
(`prodOrientationRelBoundaryKSheaf`), composed with the internal hom out of `L = k ⊗ o_F`. It is
`orientationLineCrossKSheafIsoOf` for these two K-sheaves. -/
def orientationLineCrossRelBoundaryKSheafIso :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
    orientationRelBoundaryKSheaf k M hf ≅
      (TopCat.KSheaf.compose 𝕆ᵥ[k] F).obj
        ((TopCat.KSheaf.pullback (zeroSectionProd F M) (injective_zeroSectionProd F M)).obj
          (prodOrientationRelBoundaryKSheaf k F M hf)) :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  orientationLineCrossKSheafIsoOf k F M (finrank ℝ E) _ _
    (orientationRelBoundaryKSheaf_obj k M hf) (prodOrientationRelBoundaryKSheaf_obj k F M hf)

theorem orientationLineCrossRelBoundaryKSheafIso_hom_hom :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
    (orientationLineCrossRelBoundaryKSheafIso k F M hf).hom.hom =
      eqToHom (orientationRelBoundaryKSheaf_obj k M hf) ≫
        orientationLineCrossKPresheafHom k F M (finrank ℝ E) := by
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  rw [orientationLineCrossRelBoundaryKSheafIso, orientationLineCrossKSheafIsoOf_hom_hom]
  -- A term: the last `eqToHom` is between K-presheaves that agree only by unfolding the K-sheaf
  -- objects, so `rw [eqToHom_refl]` does not see that it is an identity.
  exact congrArg (_ ≫ ·) (Category.comp_id (orientationLineCrossKPresheafHom k F M (finrank ℝ E)))

end SymplecticGeometry
