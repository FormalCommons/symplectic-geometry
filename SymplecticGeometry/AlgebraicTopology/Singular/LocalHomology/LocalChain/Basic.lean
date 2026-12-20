/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pure.HomologyZero.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf

/-!
# The degree-`0` K-sheaf of local chains on a manifold

Let `M` be a Hausdorff space modelled on a finite-dimensional real normed space `E` with
`finrank ℝ E = n`, a topological `n`-manifold without boundary. Tau Ceti shows that the local
chains `K ↦ C_(n - •)(M, M ∖ K)` form a pure K-presheaf of cochain complexes on `M`
(`TauCeti.isPure_localChainKPresheaf_coe`), so that their cohomology in degree `0` is a K-sheaf.
This file identifies that K-sheaf with Tau Ceti's orientation K-sheaf `K ↦ Hₙ(M, M ∖ K)`
(`TauCeti.orientationKSheaf`), through Tau Ceti's `TauCeti.localChainKPresheafHomologyIso`.

This is the step, on `M` itself, of Pardon's comparison of the cohomology in degree `0` of local
chains with the orientation sheaf, in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in
arXiv:1309.2370v4)].

## Main definitions

* `SymplecticGeometry.localChainHomologyZeroKSheafIsoOrientationKSheaf S hn`: on `M`, the K-sheaf
  of the cohomology in degree `0` of the local chains is isomorphic to the orientation K-sheaf.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.5.3, and the proof of Lemma A.6.4
  (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace TauCeti Module

universe w

namespace SymplecticGeometry

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

/-- On a Hausdorff topological `n`-manifold without boundary `M`, the K-sheaf of the cohomology in
degree `0` of the pure local chains `K ↦ C_(n - •)(M, M ∖ K)` is isomorphic to the orientation
K-sheaf `K ↦ Hₙ(M, M ∖ K)` of `M`, through Tau Ceti's `TauCeti.localChainKPresheafHomologyIso`.
-/
def localChainHomologyZeroKSheafIsoOrientationKSheaf (hn : finrank ℝ E = n) :
    have := ChartedSpace.locallyCompactSpace E M
    (isPure_localChainKPresheaf_coe S hn).homologyZeroKSheaf ≅ orientationKSheaf S M E :=
  have := ChartedSpace.locallyCompactSpace E M
  ObjectProperty.isoMk _
    (eqToIso (isPure_localChainKPresheaf_coe S hn).homologyZeroKSheaf_obj ≪≫
      localChainKPresheafHomologyIso S M n n (by simp) ≪≫
      eqToIso (by rw [orientationKSheaf_obj, hn]))

lemma localChainHomologyZeroKSheafIsoOrientationKSheaf_def (hn : finrank ℝ E = n) :
    localChainHomologyZeroKSheafIsoOrientationKSheaf S hn =
      have := ChartedSpace.locallyCompactSpace E M
      ObjectProperty.isoMk _
        (eqToIso (isPure_localChainKPresheaf_coe S hn).homologyZeroKSheaf_obj ≪≫
          localChainKPresheafHomologyIso S M n n (by simp) ≪≫
          eqToIso (by rw [orientationKSheaf_obj, hn])) :=
  (rfl)

/-- The component at a compact `K ⊆ M` of `localChainHomologyZeroKSheafIsoOrientationKSheaf` is
that of Tau Ceti's `TauCeti.localChainKPresheafHomologyIso`, between the values at `K` of the two
K-sheaves. It is not `@[simp]`: its right side is not in `simp` normal form. -/
lemma localChainHomologyZeroKSheafIsoOrientationKSheaf_hom_hom_app (hn : finrank ℝ E = n)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    have := ChartedSpace.locallyCompactSpace E M
    (localChainHomologyZeroKSheafIsoOrientationKSheaf S hn).hom.hom.app K =
      eqToHom (Functor.congr_obj (isPure_localChainKPresheaf_coe S hn).homologyZeroKSheaf_obj K) ≫
        (localChainKPresheafHomologyIso S M n n (by simp)).hom.app K ≫
        eqToHom (Functor.congr_obj (by rw [orientationKSheaf_obj, hn] :
          localHomologyKPresheaf S M n = (orientationKSheaf S M E).obj) K) := by
  intro _
  simp only [localChainHomologyZeroKSheafIsoOrientationKSheaf_def, ObjectProperty.isoMk_hom,
    ObjectProperty.homMk_hom, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]

/-- The component at a compact `K ⊆ M` of the inverse of
`localChainHomologyZeroKSheafIsoOrientationKSheaf` is that of the inverse of Tau Ceti's
`TauCeti.localChainKPresheafHomologyIso`, between the values at `K` of the two K-sheaves. It is
not `@[simp]`: its right side is not in `simp` normal form. -/
lemma localChainHomologyZeroKSheafIsoOrientationKSheaf_inv_hom_app (hn : finrank ℝ E = n)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    have := ChartedSpace.locallyCompactSpace E M
    (localChainHomologyZeroKSheafIsoOrientationKSheaf S hn).inv.hom.app K =
      eqToHom (Functor.congr_obj (by rw [orientationKSheaf_obj, hn] :
          localHomologyKPresheaf S M n = (orientationKSheaf S M E).obj).symm K) ≫
        (localChainKPresheafHomologyIso S M n n (by simp)).inv.app K ≫
        eqToHom (Functor.congr_obj
          (isPure_localChainKPresheaf_coe S hn).homologyZeroKSheaf_obj.symm K) := by
  intro _
  simp only [localChainHomologyZeroKSheafIsoOrientationKSheaf_def, ObjectProperty.isoMk_inv,
    ObjectProperty.homMk_hom, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app,
    Category.assoc]


end SymplecticGeometry

end
