/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic

/-!
# Composition of the transports of orientation sheaves of manifolds with boundary

For Tau Ceti's manifolds with boundary `TauCeti.IsManifoldBoundaryPair`, the inverse-image
transport `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` along a homeomorphism
`φ : Y' ≃ₜ Y` identifies `φ^*` of the orientation sheaf of `Y` with that of `Y'`. This file shows
that these transports compose: the transport along `g`, pulled back along `f`, followed by the
transport along `f`, is the transport along the composite, after the identification
`f^* g^* ≅ (f ≫ g)^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`.

## Main results

* `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom_trans`, in the namespace
  `TauCeti.IsManifoldBoundaryPair`:
  the composition rule above. It is the library's
  `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq_hom_trans` for the charts of the three
  manifolds with boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6
  (Definition A.6.2).
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {X' : Type w} [TopologicalSpace X'] {Y' B' : Set X'} [T2Space Y']
  {X'' : Type w} [TopologicalSpace X''] {Y'' B'' : Set X''} [T2Space Y'']

/-- **The transports of orientation sheaves between manifolds with boundary compose.** For
Hausdorff manifolds with boundary `(Y'', B'')`, `(Y', B')` and `(Y, B)` of dimensions
`n'' = n' = n`, and homeomorphisms `f : Y'' ≃ₜ Y'`, `g : Y' ≃ₜ Y` and `fg : Y'' ≃ₜ Y` with
`f ≫ g = fg` in `TopCat`, the inverse image along `f` of the transport
`orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` of `g`, followed by the
transport of `f`, is the identification `f^* g^* ≅ fg^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`
followed by the transport of `fg`. -/
theorem orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom_trans
    (h : IsManifoldBoundaryPair Y B n) {n' n'' : ℤ} (h' : IsManifoldBoundaryPair Y' B' n')
    (h'' : IsManifoldBoundaryPair Y'' B'' n'') (hn' : n' = n) (hn'' : n'' = n')
    (f : Y'' ≃ₜ Y') (g : Y' ≃ₜ Y) (fg : Y'' ≃ₜ Y)
    (w : (TopCat.isoOfHomeo (X := TopCat.of Y'') (Y := TopCat.of Y') f).hom ≫
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) g).hom =
      (TopCat.isoOfHomeo (X := TopCat.of Y'') (Y := TopCat.of Y) fg).hom) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of Y'') (Y := TopCat.of Y') f).hom).map
        (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn' g).hom ≫
      (h'.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h'' hn'' f).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) w).hom.app (h.orientationSheaf k) ≫
      (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h''
        (hn''.trans hn') fg).hom := by
  obtain rfl : f.trans g = fg := Homeomorph.ext fun y ↦ ConcreteCategory.congr_hom w y
  let := h.chartedSpace
  let := h'.chartedSpace
  let := h''.chartedSpace
  have key := orientationSheafPullbackIsoOfFinrankEq_hom_trans k
    (modelWithCornersHalfSpaceOrSelf.{w} n''.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n'.toNat)
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (by rw [hn'']) (by rw [hn']) f g
  simp only [orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc, eqToHom_map]
  rw [Functor.congr_hom (congrArg (TopCat.Sheaf.pullback (ModuleCat.{w} k))
    (TopCat.isoOfHomeo_hom (X := TopCat.of Y'') (Y := TopCat.of Y') f))]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% key]
  -- what is left is the identification `f^* g^* ≅ (f.trans g)^*` at the two readings of the
  -- orientation sheaf of `Y` and the two spellings of the pullbacks, which agree by `subst`
  have aux {A B C : TopCat.{w}} {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ C} {l₁ l₂ : A ⟶ C}
      {F₁ F₂ : TopCat.Sheaf (ModuleCat.{w} k) C} (w₁ : f₁ ≫ g₁ = l₁) (w₂ : f₂ ≫ g₂ = l₂)
      (p₁ : (TopCat.Sheaf.pullback _ f₁).obj ((TopCat.Sheaf.pullback _ g₁).obj F₁) =
        (TopCat.Sheaf.pullback _ f₂).obj ((TopCat.Sheaf.pullback _ g₂).obj F₂))
      (p₂ : (TopCat.Sheaf.pullback _ l₁).obj F₁ = (TopCat.Sheaf.pullback _ l₂).obj F₂)
      (hf : f₁ = f₂) (hg : g₁ = g₂) (hF : F₁ = F₂) :
      eqToHom p₁ ≫ (TopCat.Sheaf.pullbackCompIsoOfEq _ w₂).hom.app F₂ =
        (TopCat.Sheaf.pullbackCompIsoOfEq _ w₁).hom.app F₁ ≫ eqToHom p₂ := by
    subst hf hg hF w₁ w₂
    simp
  rw [reassoc_of% aux w _ _ _ (TopCat.isoOfHomeo_hom (X := TopCat.of Y'') (Y := TopCat.of Y') f)
    (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) g) (h.orientationSheaf_def k)]

end TauCeti.IsManifoldBoundaryPair

end
