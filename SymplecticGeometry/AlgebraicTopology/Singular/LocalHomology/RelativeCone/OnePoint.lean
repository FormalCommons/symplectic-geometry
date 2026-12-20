/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pure.HomologyZero.Pullback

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
chains in the cone are those of a space modulo itself, and the stalk vanishes
(`TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_isZero`). Over `X`, the cone on
`OnePoint X` and the cone on `M` agree after pulling back along `X → OnePoint X` and `X → M`
(`SymplecticGeometry.pullback_obj_relativeConeKPresheafOf_coeOrderHom`); both maps are
injective, so the two sheaf pullbacks to `X` are isomorphic
(`TopCat.KPresheaf.IsPure.homologyZeroSheafPullbackIso`).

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
* `SymplecticGeometry.relativeConeOnePointHomologyZeroSheafPullbackIso S hX hN`: the sheaf
  pullback of `relativeConeOnePointHomologyZeroSheaf S hX hN` along `X → OnePoint X` is
  isomorphic to the sheaf pullback of `relativeConeHomologyZeroSheaf S hN` along `X → M`.

## Main results

* `SymplecticGeometry.isZero_stalk_infty_relativeConeOnePointHomologyZeroSheaf`: the stalk of
  `relativeConeOnePointHomologyZeroSheaf S hX hN` at the point at infinity is zero.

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

/-- `relativeConeOnePointHomologyZeroSheaf S hX hN` is the sheaf
`TopCat.KPresheaf.IsPure.homologyZeroSheaf` of the pure relative cone on `OnePoint X`. -/
lemma relativeConeOnePointHomologyZeroSheaf_def (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeOnePointHomologyZeroSheaf S hX hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheaf :=
  (rfl)

/-- `relativeConeOnePointHomologyZeroSheaf S hX hN` is the sheaf that corresponds, under the
equivalence of sheaves and K-sheaves, to the K-sheaf
`relativeConeOnePointHomologyZeroKSheaf S hX hN`. -/
lemma relativeConeOnePointHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeOnePointHomologyZeroSheaf S hX hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint X))).inverse.obj
        (relativeConeOnePointHomologyZeroKSheaf S hX hN) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (relativeConeOnePointHomologyZeroSheaf_def S hX hN).trans
    (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheaf_def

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
    IsZero ((relativeConeOnePointHomologyZeroSheaf S hX hN).presheaf.stalk OnePoint.infty) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isPure_relativeConeKPresheaf S hX hN).isZero_stalk_homologyZeroSheaf_of_isZero (by
    rw [relativeConeKPresheaf_def]
    exact isZero_relativeConeKPresheafOf_obj_of_eq_empty S (n + 1)
      relativeConeSupport_singleton_infty)

/-- **The cohomology sheaves of the relative cones on `M` and on `OnePoint X` agree on `X`.** For a
closed subset `X` of a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`
and coefficients in a module `S`, the sheaf pullback of
`relativeConeOnePointHomologyZeroSheaf S hX hN` along `X → OnePoint X` is isomorphic to the sheaf
pullback of `relativeConeHomologyZeroSheaf S hN` along the inclusion `X → M`. It is
`TopCat.KPresheaf.IsPure.homologyZeroSheafPullbackIso` for the equality of the two pulled-back
cones `pullback_obj_relativeConeKPresheafOf_coeOrderHom`. -/
def relativeConeOnePointHomologyZeroSheafPullbackIso (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} Λ) (OnePoint.coeHom X)).obj
        (relativeConeOnePointHomologyZeroSheaf S hX hN) ≅
      (TopCat.Sheaf.pullback (ModuleCat.{w} Λ) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        (relativeConeHomologyZeroSheaf S hN) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (TopCat.Sheaf.pullback _ _).mapIso
      (eqToIso (relativeConeOnePointHomologyZeroSheaf_def S hX hN)) ≪≫
    (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheafPullbackIso
      (isPure_relativeConeKPresheafOf_coeOrderHom S hN) OnePoint.coeHom_injective
      Subtype.val_injective
      (pullback_obj_relativeConeKPresheafOf_coeOrderHom S X N (n + 1)).symm ≪≫
    (TopCat.Sheaf.pullback _ _).mapIso
      (eqToIso (relativeConeHomologyZeroSheaf_def S hN).symm)

lemma relativeConeOnePointHomologyZeroSheafPullbackIso_def (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) :
    relativeConeOnePointHomologyZeroSheafPullbackIso S hX hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      (TopCat.Sheaf.pullback _ _).mapIso
          (eqToIso (relativeConeOnePointHomologyZeroSheaf_def S hX hN)) ≪≫
        (isPure_relativeConeKPresheaf S hX hN).homologyZeroSheafPullbackIso
          (isPure_relativeConeKPresheafOf_coeOrderHom S hN) OnePoint.coeHom_injective
          Subtype.val_injective
          (pullback_obj_relativeConeKPresheafOf_coeOrderHom S X N (n + 1)).symm ≪≫
        (TopCat.Sheaf.pullback _ _).mapIso
          (eqToIso (relativeConeHomologyZeroSheaf_def S hN).symm) :=
  (rfl)

end SymplecticGeometry

end
