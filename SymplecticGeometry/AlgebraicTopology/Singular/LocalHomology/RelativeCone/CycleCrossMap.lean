/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.CycleCross
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map

/-!
# Naturality of the cross product with a relative cycle on relative cones

Let `c` be a relative cycle of degree `b` of `(X, X ∖ T)` with coefficients `R₀`, and
`μ : R₀ ⊗ R ⟶ R` a map of coefficients. The cross product with `c` maps the relative cone
K-presheaf of `N ⊆ M` along `Z` to that of `univ ×ˢ N ⊆ X × M` along `K ↦ T × Z K`
(`SymplecticGeometry.relativeConeKPresheafOfCycleCross`). This file shows that it is natural in
both factors: for continuous maps `f : X → X'` with `f ⁻¹' T' ⊆ T` and `g : M → M'` that sends
`N` into `N'`, with `g ⁻¹' Z' K ⊆ Z K` for every `K`, the cross product with `c` followed by the
map of relative cones induced by `f × g` (`SymplecticGeometry.relativeConeKPresheafOfMap`) is the
map of relative cones induced by `g` followed by the cross product with the relative cycle `f_* c`
of `(X', X' ∖ T')`
(`SymplecticGeometry.relativeConeKPresheafOfCycleCross_comp_relativeConeKPresheafOfMap`).

Both sides are maps of mapping cones (`CategoryTheory.NatTrans.mappingConeFunctorMap`), and their
composites are maps of mapping cones of the composite squares
(`CategoryTheory.NatTrans.mappingConeFunctorMap_comp`), so the statement reduces to the
naturality of the cross product of relative chains on the terms of `M` and of `N`,
`SymplecticGeometry.localChainKPresheafMap_comp_localChainKPresheafCycleCross_prodMap`.

## Main results

* `SymplecticGeometry.relativeConeKPresheafOfCycleCross_comp_relativeConeKPresheafOfMap`: the
  cross product with a relative cycle on relative cones is natural in maps of both factors.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cone.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti TopologicalSpace Set

universe u

namespace SymplecticGeometry

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {X X' M M' : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace M]
  [TopologicalSpace M']
  {R₀ R : C} (μ : R₀ ⊗ R ⟶ R) {T : Set X} {b : ℕ} (c : 𝟙_ C ⟶ (localChainComplex R₀ T).X b)
  (hc : ∀ j, c ≫ (localChainComplex R₀ T).d b j = 0)
  (f : C(X, X')) {T' : Set X'} (hf : f ⁻¹' T' ⊆ T) (g : C(M, M')) {N : Set M} {N' : Set M'}
  (hN : MapsTo g N N') {W : TopCat.{u}} {Z : Compacts W →o Set M} {Z' : Compacts W →o Set M'}
  (hZ : ∀ K, g ⁻¹' Z' K ⊆ Z K) (p : ℤ)

include hN in
/-- If `g` sends `N` into `N'`, then `f × g` sends `univ ×ˢ N` into `univ ×ˢ N'`. -/
lemma mapsTo_prodMap_univ_prod : MapsTo (f.prodMap g) (univ ×ˢ N) (univ ×ˢ N') :=
  (mapsTo_univ f univ).prodMap hN

/-- The cross products with `c` and with `f_* c` on the terms of `N` and of `N'` commute with
the morphisms of K-presheaves of relative chains induced by the restrictions `N → N'` of `g` and
`univ ×ˢ N → univ ×ˢ N'` of `f × g`. -/
@[reassoc]
theorem relativeConeSupportOfCycleCross_comp_localChainKPresheafMap :
    relativeConeSupportOfCycleCross μ c hc N Z p ≫
        localChainKPresheafMap R ((f.prodMap g).restrictMapsTo (mapsTo_prodMap_univ_prod f g hN))
          (restrictMapsTo_preimage_relativeConeSupportOf_subset _ _
            (preimage_prodMap_prodSupportOf_subset hf hZ)) (b + p) =
      localChainKPresheafMap R (g.restrictMapsTo hN)
          (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p ≫
        relativeConeSupportOfCycleCross μ (c ≫ (localChainMap R₀ f hf).f b)
          (comp_localChainMap_f_comp_d c hc f hf) N' Z' p := by
  rw [relativeConeSupportOfCycleCross_def, relativeConeSupportOfCycleCross_def,
    localChainKPresheafMap_comp_localChainKPresheafCycleCross_prodMap_assoc μ c hc, Category.assoc,
    localChainKPresheafMap_comp, localChainKPresheafMap_comp]
  congr 2
  -- both sides are `(x, y) ↦ (f x, g y)` from `X × N` to `univ ×ˢ N'`
  ext x <;> simp

/-- **Naturality of the cross product with a relative cycle on relative cones**, in maps of both
factors: for continuous maps `f : X → X'` with `f ⁻¹' T' ⊆ T` and `g : M → M'` that sends `N`
into `N'`, with `g ⁻¹' Z' K ⊆ Z K` for every `K`, the cross product with `c` followed by the
morphism of relative cones of `univ ×ˢ N ⊆ X × M` and `univ ×ˢ N' ⊆ X' × M'` induced by `f × g`
is the morphism of relative cones of `N ⊆ M` and `N' ⊆ M'` induced by `g` followed by the cross
product with the relative cycle `f_* c` of `(X', X' ∖ T')`. -/
theorem relativeConeKPresheafOfCycleCross_comp_relativeConeKPresheafOfMap :
    relativeConeKPresheafOfCycleCross μ c hc N Z p ≫
        relativeConeKPresheafOfMap (f.prodMap g) (mapsTo_prodMap_univ_prod f g hN)
          (preimage_prodMap_prodSupportOf_subset hf hZ) (b + p) R =
      relativeConeKPresheafOfMap g hN hZ p R ≫
        relativeConeKPresheafOfCycleCross μ (c ≫ (localChainMap R₀ f hf).f b)
          (comp_localChainMap_f_comp_d c hc f hf) N' Z' p := by
  rw [relativeConeKPresheafOfCycleCross_def, relativeConeKPresheafOfCycleCross_def,
    relativeConeKPresheafOfMap_def, relativeConeKPresheafOfMap_def]
  refine (NatTrans.mappingConeFunctorMap_comp ..).symm.trans
    (Eq.trans ?_ (NatTrans.mappingConeFunctorMap_comp ..))
  congr 1
  · exact relativeConeSupportOfCycleCross_comp_localChainKPresheafMap μ c hc f hf g hN hZ p
  · exact (localChainKPresheafMap_comp_localChainKPresheafCycleCross_prodMap μ c hc f hf g hZ
      p).symm

end SymplecticGeometry

end
