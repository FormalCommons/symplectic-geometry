/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback

/-!
# The cohomology sheaf of the relative cone on `OnePoint X`

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `X ⊆ M` closed, `N` a tame boundary
subset of `M` and `S` a module.
The relative cone K-presheaf `relativeConeKPresheaf S X N (n + 1)` on the one-point
compactification `OnePoint X` is pure
(`SymplecticGeometry.isPure_relativeConeKPresheaf`), so its cohomology in degree `0` is a K-sheaf
(Tau Ceti's `TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`), and hence a sheaf on `OnePoint X`
through `TopCat.sheafEquivKSheaf`. This file defines both as
`TopCat.KPresheaf.IsPure.homologyZeroKSheaf` and `TopCat.KPresheaf.IsPure.homologyZeroSheaf` of
that pure cone, as `SymplecticGeometry.relativeConeHomologyZeroKSheaf` and
`SymplecticGeometry.relativeConeHomologyZeroSheaf` on `M` are of the pure cone on `M`, and
compares their pullbacks to `X` with those of the latter two. Since `X` is closed in the locally
compact `M`, it is weakly locally compact (`IsClosed.weaklyLocallyCompactSpace`), so that
`OnePoint X` is Hausdorff; the declarations derive this from `hX` in their types where these
mention K-sheaves on `OnePoint X`, and take no instance argument for it.

At the point at infinity the support `K ∩ X` of `{∞}` is empty, so both complexes of relative
chains in the cone are those of a space modulo itself, and the stalk vanishes. Over `X`, the cone
on `OnePoint X` and the cone on `M` agree after pulling back along `X → OnePoint X` and `X → M`
(`SymplecticGeometry.relativeConeKPresheafPullbackIso`); both maps are injective, so the sheaf
pullbacks of the two sheaves are the sheaves of the pulled-back K-sheaves
(`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`), and the two sheaf pullbacks to `X` are
isomorphic.

These are the pieces of Pardon's comparison of the cohomology in degree `0` of the cone with an
extension by zero of the orientation sheaf, in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3
in arXiv:1309.2370v4)]: the stalk at infinity is that of an extension by zero along
`X → OnePoint X`, and over `X` the sheaf is the restriction of the sheaf on `M`.

## Main definitions

* `SymplecticGeometry.relativeConeOnePointHomologyZeroKSheaf S hX hN`: the K-sheaf on
  `OnePoint X` of the cohomology in degree `0` of `relativeConeKPresheaf S X N (n + 1)`.
* `SymplecticGeometry.relativeConeOnePointHomologyZeroSheaf S hX hN`: the sheaf on `OnePoint X`
  that corresponds to it.
* `SymplecticGeometry.relativeConeOnePointHomologyZeroSheafStalkIso S hX hN x`: its stalk at
  `x` is the cohomology in degree `0` of the relative cone on `{x}`.
* `SymplecticGeometry.relativeConeOnePointHomologyZeroKSheafPullbackIso S hX hN`: the pullbacks
  to `X` of the two K-sheaves, on `M` and on `OnePoint X`, are isomorphic.
* `SymplecticGeometry.relativeConeOnePointHomologyZeroSheafPullbackIso S hX hN`: the sheaf
  pullback of `relativeConeOnePointHomologyZeroSheaf S hX hN` along `X → OnePoint X` is
  isomorphic to the sheaf pullback of `relativeConeHomologyZeroSheaf S hN` along `X → M`.

## Main results

* `SymplecticGeometry.isZero_stalk_infty_relativeConeOnePointHomologyZeroSheaf`: the stalk of
  `relativeConeOnePointHomologyZeroSheaf S hX hN` at the point at infinity is zero.
* `SymplecticGeometry.pullback_obj_relativeConeHomologyZeroKSheaf_obj`: those two pullbacks have
  the same underlying K-presheaf.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {M : Type w} [TopologicalSpace M] {X N : Set M} {n : ℕ} [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

/-- The K-sheaf on the one-point compactification `OnePoint X` of a closed subset `X` of a
Hausdorff `(n + 1)`-manifold with boundary `M` of the cohomology in degree `0` of the relative
cone, for a tame boundary subset `N` and coefficients in a module `S`: on a compact
`K ⊆ OnePoint X`, the cohomology in degree `0` of the mapping cone of
`C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)`, with `K` standing for `K ∩ X`. It is a
K-sheaf because the cone is pure (`isPure_relativeConeKPresheaf`). -/
def relativeConeOnePointHomologyZeroKSheaf (hX : IsClosed X) (hN : IsTameBoundarySubset n N) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint X)) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isPure_relativeConeKPresheaf S hX hN).homologyZeroKSheaf

lemma relativeConeOnePointHomologyZeroKSheaf_def (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeOnePointHomologyZeroKSheaf S hX hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      (isPure_relativeConeKPresheaf S hX hN).homologyZeroKSheaf :=
  (rfl)

@[simp]
lemma relativeConeOnePointHomologyZeroKSheaf_obj (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    (relativeConeOnePointHomologyZeroKSheaf S hX hN).obj =
      relativeConeKPresheaf S X N (n + 1) ⋙
        homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0 :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isPure_relativeConeKPresheaf S hX hN).homologyZeroKSheaf_obj

/-- The sheaf on the one-point compactification `OnePoint X` of a closed subset `X` of a Hausdorff
`(n + 1)`-manifold with boundary that corresponds, under the equivalence of sheaves and K-sheaves,
to the K-sheaf `relativeConeOnePointHomologyZeroKSheaf S hX hN` of the cohomology in degree `0`
of the relative cone on `OnePoint X`. -/
def relativeConeOnePointHomologyZeroSheaf (hX : IsClosed X) (hN : IsTameBoundarySubset n N) :
    TopCat.Sheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint X)) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheaf

/-- `relativeConeOnePointHomologyZeroSheaf S hX hN` is the sheaf of the cohomology in degree `0`
of the pure K-presheaf of the relative cone on `OnePoint X`. -/
lemma relativeConeOnePointHomologyZeroSheaf_def (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeOnePointHomologyZeroSheaf S hX hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheaf :=
  (rfl)

/-- The presheaf underlying `relativeConeOnePointHomologyZeroSheaf S hX hN` is the presheaf of
the K-sheaf `relativeConeOnePointHomologyZeroKSheaf S hX hN`. -/
lemma relativeConeOnePointHomologyZeroSheaf_presheaf (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    (relativeConeOnePointHomologyZeroSheaf S hX hN).presheaf =
      (relativeConeOnePointHomologyZeroKSheaf S hX hN).obj.toPresheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheaf_presheaf

/-- The stalk at `x` of `relativeConeOnePointHomologyZeroSheaf S hX hN` is the cohomology in
degree `0` of the relative cone `relativeConeKPresheaf S X N (n + 1)` on `{x}`. -/
def relativeConeOnePointHomologyZeroSheafStalkIso (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (x : OnePoint X) :
    (relativeConeOnePointHomologyZeroSheaf S hX hN).presheaf.stalk x ≅
      ((relativeConeKPresheaf S X N (n + 1)).obj (op {x})).homology 0 :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheafStalkIso x

/-- `relativeConeOnePointHomologyZeroSheafStalkIso` sends the germ at `x` of a section over `U`
to its component on `{x}`, in the cohomology in degree `0` of the cone on `{x}`. -/
@[reassoc (attr := simp)]
lemma germ_relativeConeOnePointHomologyZeroSheafStalkIso_hom (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (x : OnePoint X) (U : Opens (OnePoint X)) (hx : x ∈ U) :
    (relativeConeOnePointHomologyZeroSheaf S hX hN).presheaf.germ U x hx ≫
        (relativeConeOnePointHomologyZeroSheafStalkIso S hX hN x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (op U))
          (relativeConeOnePointHomologyZeroSheaf_presheaf S hX hN)) ≫
        (relativeConeOnePointHomologyZeroKSheaf S hX hN).obj.kRestrict U {x}
          (singleton_subset_iff.2 hx) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x}))
          (relativeConeOnePointHomologyZeroKSheaf_obj S hX hN)) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isPure_relativeConeKPresheaf S hX hN).germ_homologyZeroSheafStalkIso_hom x U hx

/-- **The cohomology sheaf of the relative cone on `OnePoint X` vanishes at infinity.** The stalk
of `relativeConeOnePointHomologyZeroSheaf S hX hN` at the point at infinity is zero: the support
`K ∩ X` of `{∞}` is empty, so the cone on `{∞}` is that of the map between the relative chains
`C(N, N)` and `C(M, M)`, which vanish. -/
theorem isZero_stalk_infty_relativeConeOnePointHomologyZeroSheaf (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    IsZero ((relativeConeOnePointHomologyZeroSheaf S hX hN).presheaf.stalk OnePoint.infty) := by
  have h : IsZero ((relativeConeKPresheaf S X N (n + 1)).obj (op {OnePoint.infty})) := by
    rw [relativeConeKPresheaf_def]
    exact isZero_relativeConeKPresheafOf_obj_of_eq_empty S (n + 1)
      relativeConeSupport_singleton_infty
  exact ((homologyFunctor _ _ 0).map_isZero h).of_iso
    (relativeConeOnePointHomologyZeroSheafStalkIso S hX hN OnePoint.infty)

/-- The K-sheaves `relativeConeHomologyZeroKSheaf S hN` on `M`, pulled back along the inclusion
`X → M`, and `relativeConeOnePointHomologyZeroKSheaf S hX hN` on `OnePoint X`, pulled back along
`X → OnePoint X`, have the same underlying K-presheaf on `X`: on a compact `K ⊆ X`, both are the
cohomology in degree `0` of the mapping cone of
`C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)`,
with `K` seen in `M` (`pullback_obj_relativeConeKPresheafOf_coeOrderHom`). -/
theorem pullback_obj_relativeConeHomologyZeroKSheaf_obj (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    ((TopCat.KSheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))
        Subtype.val_injective).obj (relativeConeHomologyZeroKSheaf S hN)).obj =
      ((TopCat.KSheaf.pullback (OnePoint.coeHom X)
        OnePoint.coeHom_injective).obj (relativeConeOnePointHomologyZeroKSheaf S hX hN)).obj := by
  intro _ _
  rw [TopCat.KSheaf.pullback_obj_obj, relativeConeOnePointHomologyZeroKSheaf_obj]
  -- `TopCat.KSheaf.pullback` has the K-presheaf pullback as underlying K-presheaf by definition
  -- (`TopCat.KSheaf.pullback_obj_obj`, which `rw` does not see through the coercion of the
  -- inclusion `X → M`), and `TopCat.KPresheaf.pullback` is precomposition, so the pullback of
  -- `P ⋙ H` is the pullback of `P` followed by `H` by definition
  exact (congrArg (TopCat.KPresheaf.pullback _).obj
      (relativeConeHomologyZeroKSheaf_obj S hN)).trans
    (congrArg (· ⋙ homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0)
      (pullback_obj_relativeConeKPresheafOf_coeOrderHom S X N (n + 1)))

/-- The isomorphism of K-sheaves on `X ⊆ M` between the pullback of
`relativeConeHomologyZeroKSheaf S hN` along the inclusion `X → M` and the pullback of
`relativeConeOnePointHomologyZeroKSheaf S hX hN` along `X → OnePoint X`, given by the equality
of their K-presheaves `pullback_obj_relativeConeHomologyZeroKSheaf_obj`, so each of its
components is an `eqToHom` (`relativeConeOnePointHomologyZeroKSheafPullbackIso_hom_hom_app`,
`relativeConeOnePointHomologyZeroKSheafPullbackIso_inv_hom_app`). -/
def relativeConeOnePointHomologyZeroKSheafPullbackIso (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    (TopCat.KSheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))
        Subtype.val_injective).obj (relativeConeHomologyZeroKSheaf S hN) ≅
      (TopCat.KSheaf.pullback (OnePoint.coeHom X)
        OnePoint.coeHom_injective).obj (relativeConeOnePointHomologyZeroKSheaf S hX hN) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  ObjectProperty.isoMk _ (eqToIso (pullback_obj_relativeConeHomologyZeroKSheaf_obj S hX hN))

/-- The morphism of K-presheaves underlying `relativeConeOnePointHomologyZeroKSheafPullbackIso` is
the `eqToHom` of the equality `pullback_obj_relativeConeHomologyZeroKSheaf_obj`. -/
lemma relativeConeOnePointHomologyZeroKSheafPullbackIso_hom_hom (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    (relativeConeOnePointHomologyZeroKSheafPullbackIso S hX hN).hom.hom =
      eqToHom (pullback_obj_relativeConeHomologyZeroKSheaf_obj S hX hN) :=
  (rfl)

/-- The inverse of the morphism of K-presheaves underlying
`relativeConeOnePointHomologyZeroKSheafPullbackIso` is the `eqToHom` of the equality
`pullback_obj_relativeConeHomologyZeroKSheaf_obj`, read from right to left. -/
lemma relativeConeOnePointHomologyZeroKSheafPullbackIso_inv_hom (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    (relativeConeOnePointHomologyZeroKSheafPullbackIso S hX hN).inv.hom =
      eqToHom (pullback_obj_relativeConeHomologyZeroKSheaf_obj S hX hN).symm :=
  (rfl)

/-- The component at `K` of `relativeConeOnePointHomologyZeroKSheafPullbackIso` is the `eqToHom`
of the equality of the values at `K` of the two pulled-back K-presheaves. -/
@[simp]
lemma relativeConeOnePointHomologyZeroKSheafPullbackIso_hom_hom_app (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    (relativeConeOnePointHomologyZeroKSheafPullbackIso S hX hN).hom.hom.app K =
      eqToHom (Functor.congr_obj (pullback_obj_relativeConeHomologyZeroKSheaf_obj S hX hN) K) := by
  intro _ _
  rw [relativeConeOnePointHomologyZeroKSheafPullbackIso_hom_hom, eqToHom_app]

/-- The component at `K` of the inverse of `relativeConeOnePointHomologyZeroKSheafPullbackIso` is
the `eqToHom` of the equality of the values at `K` of the two pulled-back K-presheaves, read from
right to left. -/
@[simp]
lemma relativeConeOnePointHomologyZeroKSheafPullbackIso_inv_hom_app (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    (relativeConeOnePointHomologyZeroKSheafPullbackIso S hX hN).inv.hom.app K =
      eqToHom (Functor.congr_obj
        (pullback_obj_relativeConeHomologyZeroKSheaf_obj S hX hN).symm K) := by
  intro _ _
  rw [relativeConeOnePointHomologyZeroKSheafPullbackIso_inv_hom, eqToHom_app]

/-- **The cohomology sheaves of the relative cones on `M` and on `OnePoint X` agree on `X`.** For a
closed subset `X` of a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`
and coefficients in a module `S`, the sheaf pullback of
`relativeConeOnePointHomologyZeroSheaf S hX hN` along `X → OnePoint X` is isomorphic to the sheaf
pullback of `relativeConeHomologyZeroSheaf S hN` along the inclusion `X → M`. Both are the sheaf
of the pullback of the corresponding K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`),
and these pullbacks are isomorphic by `relativeConeOnePointHomologyZeroKSheafPullbackIso`. -/
def relativeConeOnePointHomologyZeroSheafPullbackIso (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} Λ) (OnePoint.coeHom X)).obj
        (relativeConeOnePointHomologyZeroSheaf S hX hN) ≅
      (TopCat.Sheaf.pullback (ModuleCat.{w} Λ) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        (relativeConeHomologyZeroSheaf S hN) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (TopCat.Sheaf.pullback _ _).mapIso
      (eqToIso ((relativeConeOnePointHomologyZeroSheaf_def S hX hN).trans <|
        (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheaf_def.trans <|
          congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
            (relativeConeOnePointHomologyZeroKSheaf_def S hX hN).symm)) ≪≫
    (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso OnePoint.coeHom_injective).app _ ≪≫
    (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
      (relativeConeOnePointHomologyZeroKSheafPullbackIso S hX hN).symm ≪≫
    ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso Subtype.val_injective).app _).symm ≪≫
    (TopCat.Sheaf.pullback _ _).mapIso (eqToIso (relativeConeHomologyZeroSheaf_def S hN).symm)

lemma relativeConeOnePointHomologyZeroSheafPullbackIso_def (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeOnePointHomologyZeroSheafPullbackIso S hX hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      (TopCat.Sheaf.pullback _ _).mapIso
          (eqToIso ((relativeConeOnePointHomologyZeroSheaf_def S hX hN).trans <|
            (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheaf_def.trans <|
              congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
                (relativeConeOnePointHomologyZeroKSheaf_def S hX hN).symm)) ≪≫
        (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso OnePoint.coeHom_injective).app _ ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
          (relativeConeOnePointHomologyZeroKSheafPullbackIso S hX hN).symm ≪≫
        ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso Subtype.val_injective).app _).symm ≪≫
        (TopCat.Sheaf.pullback _ _).mapIso
          (eqToIso (relativeConeHomologyZeroSheaf_def S hN).symm) :=
  (rfl)

end SymplecticGeometry

end
