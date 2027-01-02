/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.Basic
public import SymplecticGeometry.Topology.Compactification.OnePoint.Compacts
public import SymplecticGeometry.Topology.Category.TopCat.RestrictMapsTo
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pure.HomologyZero.Pullback
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Duality

/-!
# Local chains along a closed subset, on `OnePoint X`

Let `M` be a Hausdorff space modelled on a finite-dimensional real normed space `E` with
`finrank ℝ E = n`, a topological `n`-manifold without boundary (dimension `0` included), and
`X ⊆ M` closed. On the one-point compactification `OnePoint X`, the local chains along `X`,
`K ↦ C_(n - •)(M, M ∖ (K ∩ X))` (Tau Ceti's `TauCeti.localChainKPresheaf` along
`TauCeti.onePointPreimage X`), form a K-presheaf of cochain complexes, which is pure by Tau Ceti's
`TauCeti.isPure_localChainKPresheaf_onePointPreimage`. This file uses that purity to make its
cohomology in degree `0` a K-sheaf and a sheaf on `OnePoint X`, and shows that the stalk of that
sheaf at the point at infinity vanishes and that its pullback to `X` is that of the sheaf of
Tau Ceti's orientation K-sheaf `TauCeti.orientationKSheaf` on `M`.

The file also turns purity into vanishing above the dimension. For any weakly locally compact
`X ⊆ M`, if the local chains along `X` on `OnePoint X` are pure, then `Hₘ(M, M ∖ X)`, which is
the cohomology of their global sections in degree `n - m`, vanishes for `m > n`, since a pure
K-presheaf is exact in negative degrees (`TopCat.KPresheaf.IsPure.exactAt_of_neg`). With the
purity above, this gives the vanishing for closed `X` in a manifold without boundary. In the same
way, since a pure K-presheaf of complexes of modules with acyclic stalks is acyclic, local homology
along a closed subset of a weakly locally compact Hausdorff space vanishes in every degree once it
vanishes at each of its points and local homology along compact sets is bounded above.

The vanishing at infinity is `TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_isZero`.
The comparison of the pulled-back K-sheaves is the generic
`TopCat.KPresheaf.IsPure.homologyZeroKSheafPullbackIso`, which identifies the pullback to `X`
with that of the degree-`0` K-sheaf of the pure local chains on `M` (Tau Ceti's
`TauCeti.isPure_localChainKPresheaf_coe`), followed by the identification of the latter with the
orientation K-sheaf
(`SymplecticGeometry.localChainHomologyZeroKSheafIsoOrientationKSheaf`, in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/LocalChain/Basic.lean`); the
comparison of the sheaf pullbacks comes from it through
`TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso`, as for the relative cone on a manifold with
boundary in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/RelativeCone/OnePoint.lean`.

These are the pieces, for a manifold without boundary, of Pardon's comparison of the cohomology
in degree `0` of local chains along a closed subset with an extension by zero of the orientation
sheaf, in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)].

## Main definitions

* `SymplecticGeometry.localChainKPresheafOnePointPreimageHomologyIso R p m hi`: for any `X ⊆ M`,
  the cohomology in degree `p - m` of the global sections of the local chains along `X` on
  `OnePoint X` is the local homology `Hₘ(M, M ∖ X)`.
* `SymplecticGeometry.localChainOnePointHomologyZeroKSheaf S hX hn`: the K-sheaf on `OnePoint X`
  of the cohomology in degree `0` of `localChainKPresheaf S (onePointPreimage X) n`.
* `SymplecticGeometry.localChainOnePointHomologyZeroSheaf S hX hn`: the sheaf that corresponds
  to it.
* `SymplecticGeometry.localChainOnePointHomologyZeroSheafStalkIso S hX hn x`: its stalk at `x`
  is the cohomology in degree `0` of the local chains on `{x}`.
* `SymplecticGeometry.localChainOnePointHomologyZeroKSheafPullbackIso S hX hn`: the pullback to
  `X` of `localChainOnePointHomologyZeroKSheaf S hX hn` is isomorphic to that of the orientation
  K-sheaf of `M`.
* `SymplecticGeometry.localChainOnePointHomologyZeroSheafPullbackIso S hX hn`: the sheaf pullback
  of `localChainOnePointHomologyZeroSheaf S hX hn` along `X → OnePoint X` is isomorphic to the
  sheaf pullback along `X → M` of the sheaf of the orientation K-sheaf of `M`.

## Main results

* `SymplecticGeometry.isZero_localHomology_of_isPure_localChainKPresheaf`: for a weakly locally
  compact `X ⊆ M`, if the local chains `K ↦ C_(n - •)(M, M ∖ (K ∩ X))` on `OnePoint X` are
  pure, then `Hₘ(M, M ∖ X)` vanishes for `m > n`.
* `SymplecticGeometry.isZero_localHomology_of_isClosed_of_lt`: for a closed `X ⊆ M`, the local
  homology `Hₘ(M, M ∖ X)` vanishes for `m > n`.
* `SymplecticGeometry.isZero_localHomology_of_isClosed_of_isZero_singleton`: for a closed subset
  `W` of a weakly locally compact Hausdorff space `M`, if `Hₖ(M, M ∖ {x})` vanishes for every
  `x ∈ W` and every `k`, and local homology along compact subsets of `M` vanishes above some
  degree, then `Hₖ(M, M ∖ W)` vanishes for every `k`.
* `SymplecticGeometry.isZero_stalk_infty_localChainOnePointHomologyZeroSheaf`: the stalk of
  `localChainOnePointHomologyZeroSheaf S hX hn` at the point at infinity is zero.
* `SymplecticGeometry.pullback_obj_localChainKPresheaf_onePointPreimage`: for any `X ⊆ M`, the
  local chains along `X` on `OnePoint X`, pulled back along `X → OnePoint X`, are the local chains
  on `M`, pulled back along `X → M`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.5.1 and Lemmas A.5.3, A.6.3 and A.6.4
  (Lemmas A.6.2 and A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti Module

universe w v u

namespace SymplecticGeometry

section Pullback

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] (X : Set M) (p : ℤ)

/-- The local chains `K ↦ C_(p - •)(M, M ∖ (K ∩ X))` on `OnePoint X`, pulled back along
`X → OnePoint X`, equal the local chains `K ↦ C_(p - •)(M, M ∖ K)` on `M`, pulled back along the
inclusion `X → M`, for any `X ⊆ M`: on a compact `K ⊆ X`, both are `C_(p - •)(M, M ∖ K)`, with `K`
seen in `M`. -/
theorem pullback_obj_localChainKPresheaf_onePointPreimage :
    (TopCat.KPresheaf.pullback (OnePoint.coeHom X)).obj
        (localChainKPresheaf (X := TopCat.of (OnePoint X)) R (onePointPreimage X) p) =
      (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        (localChainKPresheaf R (Compacts.coeOrderHom (TopCat.of M)) p) := by
  rw [pullback_obj_localChainKPresheaf, pullback_obj_localChainKPresheaf,
    coeOrderHom_comp_map_subtypeVal_eq_onePointPreimage_comp_map_coe]

end Pullback

section GlobalSections

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] {X : Set M} (p : ℤ)

/-- **The global sections of the local chains along `X` compute local homology.** For any
`X ⊆ M`, `p : ℤ` and `m : ℕ` with `p - m = i`, the cohomology in degree `i` of the global
sections of the local chains `K ↦ C_(p - •)(M, M ∖ (K ∩ X))` on `OnePoint X` is the local
homology `Hₘ(M, M ∖ X)`, since the support `K ∩ X` of the whole of `OnePoint X` is `X`
(`onePointPreimage_top`). -/
def localChainKPresheafOnePointPreimageHomologyIso (m : ℕ) {i : ℤ} (hi : p - m = i) :
    ((localChainKPresheaf (X := TopCat.of (OnePoint X)) R (onePointPreimage X) p).obj
        (op ⊤)).homology i ≅ localHomology R X m :=
  (localChainKPresheafHomologyIsoOf R (X := TopCat.of (OnePoint X)) (onePointPreimage X) p m
      hi).app (op ⊤) ≪≫
    eqToIso (congrArg (localHomology R · m) onePointPreimage_top)

lemma localChainKPresheafOnePointPreimageHomologyIso_def (m : ℕ) {i : ℤ} (hi : p - m = i) :
    localChainKPresheafOnePointPreimageHomologyIso R p m hi (X := X) =
      (localChainKPresheafHomologyIsoOf R (X := TopCat.of (OnePoint X)) (onePointPreimage X) p m
          hi).app (op ⊤) ≪≫
        eqToIso (congrArg (localHomology R · m) onePointPreimage_top) :=
  (rfl)

end GlobalSections

section Vanishing

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ) {M : Type w} [TopologicalSpace M]
  [T2Space M] {X : Set M} [WeaklyLocallyCompactSpace X] {n : ℕ}

/-- **Pure local chains along `X` give vanishing local homology above `n`.** For a weakly
locally compact subset `X` of a Hausdorff space `M` and coefficients in a module `S`, if the
local chains `K ↦ C_(n - •)(M, M ∖ (K ∩ X))` on `OnePoint X` are pure, then `Hₘ(M, M ∖ X; S)`
vanishes for `m > n`. It is the cohomology in the negative degree `n - m` of their global
sections (`localChainKPresheafOnePointPreimageHomologyIso`), and a pure K-presheaf of complexes
of modules is exact in negative degrees (`TopCat.KPresheaf.IsPure.exactAt_of_neg`, Pardon's
Lemma A.5.3). -/
theorem isZero_localHomology_of_isPure_localChainKPresheaf
    (h : (localChainKPresheaf (X := TopCat.of (OnePoint X)) S (onePointPreimage X) n).IsPure)
    {m : ℕ} (hm : n < m) : IsZero (localHomology S X m) :=
  (h.exactAt_of_neg ⊤ (i := n - m) (by omega)).isZero_homology.of_iso
    (localChainKPresheafOnePointPreimageHomologyIso S n m rfl).symm

end Vanishing

section PointwiseVanishing

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ) {M : Type w} [TopologicalSpace M]
  [T2Space M] [WeaklyLocallyCompactSpace M] {W : Set M}

/-- **Local homology along a closed set vanishes if it vanishes at each of its points.** Let `W`
be a closed subset, compact or not, of a weakly locally compact Hausdorff space `M`, and `S` a
module. Suppose that `Hₖ(M, M ∖ {x}; S)` vanishes in every degree `k` at every point `x ∈ W`, and
that `Hₖ(M, M ∖ K; S)` vanishes for every compact `K ⊆ M` and every `k > n`. Then
`Hₖ(M, M ∖ W; S)` vanishes in every degree `k`.

The local chains along `W` on `OnePoint W` are then a pure homotopy K-sheaf
(`TauCeti.isPure_localChainKPresheaf_onePointPreimage_of_isZero`) with acyclic stalks, hence
acyclic on all of `OnePoint W`
(`TopCat.KPresheaf.IsHomotopyKSheaf.acyclic_of_forall_acyclic_singleton`), and their global
sections compute `Hₖ(M, M ∖ W; S)` (`localChainKPresheafOnePointPreimageHomologyIso`). -/
theorem isZero_localHomology_of_isClosed_of_isZero_singleton (hW : IsClosed W) {n : ℕ}
    (hx : ∀ x ∈ W, ∀ k, IsZero (localHomology S {x} k))
    (hK : ∀ K : Set M, IsCompact K → ∀ k, n < k → IsZero (localHomology S K k)) (k : ℕ) :
    IsZero (localHomology S W k) := by
  have := hW.weaklyLocallyCompactSpace
  have hF := isPure_localChainKPresheaf_onePointPreimage_of_isZero S hW (n := 0)
    (fun x hxW k _ ↦ hx x hxW k) hK
  -- the stalk at a point of `OnePoint W` is the local chains at that point of `W`, or at `∅`
  have hac := hF.acyclic_of_forall_acyclic_singleton hF.locallyBoundedBelow ⊤ fun x _ i ↦
    (localChainComplex_extend_exactAt_iff S _ _ _).2 fun j _ ↦ by
      induction x using OnePoint.rec with
      | infty =>
        rw [onePointPreimage_singleton_infty]
        exact isZero_localHomology_empty S j
      | coe z =>
        rw [onePointPreimage_singleton_coe]
        exact hx z z.property j
  exact (hac (0 - k)).isZero_homology.of_iso
    (localChainKPresheafOnePointPreimageHomologyIso S 0 k rfl).symm

end PointwiseVanishing

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] {X : Set M}

/-- **Local homology along a closed subset of a manifold without boundary vanishes above the
dimension.** For a closed subset `X` of a Hausdorff space `M` charted on a real normed space `E`
of finite dimension `n`, coefficients in a module `S` and `m > n`, the local homology
`Hₘ(M, M ∖ X; S)` vanishes, since the local chains along `X` on `OnePoint X` are pure
(`TauCeti.isPure_localChainKPresheaf_onePointPreimage`,
`isZero_localHomology_of_isPure_localChainKPresheaf`). -/
theorem isZero_localHomology_of_isClosed_of_lt (hn : finrank ℝ E = n) (hX : IsClosed X) {m : ℕ}
    (hm : n < m) : IsZero (localHomology S X m) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  isZero_localHomology_of_isPure_localChainKPresheaf S
    (isPure_localChainKPresheaf_onePointPreimage S hX hn) hm

/-- The K-sheaf on the one-point compactification `OnePoint X` of a closed subset `X` of a
Hausdorff topological `n`-manifold without boundary `M` of the cohomology in degree `0` of the
local chains along `X`, with coefficients in a module `S`: on a compact `K ⊆ OnePoint X`, the
cohomology in degree `0` of `C_(n - •)(M, M ∖ (K ∩ X))`, that is `Hₙ(M, M ∖ (K ∩ X))`. It is a
K-sheaf because these local chains are pure
(`isPure_localChainKPresheaf_onePointPreimage`). -/
def localChainOnePointHomologyZeroKSheaf (hX : IsClosed X) (hn : finrank ℝ E = n) :
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint X)) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroKSheaf

lemma localChainOnePointHomologyZeroKSheaf_def (hX : IsClosed X) (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroKSheaf S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroKSheaf :=
  (rfl)

@[simp]
lemma localChainOnePointHomologyZeroKSheaf_obj (hX : IsClosed X) (hn : finrank ℝ E = n) :
    (localChainOnePointHomologyZeroKSheaf S hX hn).obj =
      localChainKPresheaf (X := TopCat.of (OnePoint X)) S (onePointPreimage X) n ⋙
        homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0 :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroKSheaf_obj

/-- The sheaf on the one-point compactification `OnePoint X` of a closed subset `X` of a Hausdorff
topological `n`-manifold without boundary that corresponds, under the equivalence of sheaves and
K-sheaves, to the K-sheaf `localChainOnePointHomologyZeroKSheaf S hX hn` of the cohomology in
degree `0` of the local chains along `X`. -/
def localChainOnePointHomologyZeroSheaf (hX : IsClosed X) (hn : finrank ℝ E = n) :
    TopCat.Sheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint X)) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroSheaf

/-- `localChainOnePointHomologyZeroSheaf S hX hn` is the sheaf of the cohomology in degree `0` of
the pure K-presheaf of local chains along `X`. -/
lemma localChainOnePointHomologyZeroSheaf_def (hX : IsClosed X) (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroSheaf S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroSheaf :=
  (rfl)

/-- The sheaf `localChainOnePointHomologyZeroSheaf S hX hn` is the sheaf, under the equivalence of
sheaves and K-sheaves, of the K-sheaf `localChainOnePointHomologyZeroKSheaf S hX hn`. -/
lemma localChainOnePointHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj (hX : IsClosed X)
    (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroSheaf S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint X))).inverse.obj
        (localChainOnePointHomologyZeroKSheaf S hX hn) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (localChainOnePointHomologyZeroSheaf_def S hX hn).trans <|
    (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroSheaf_def.trans <|
      congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
        (localChainOnePointHomologyZeroKSheaf_def S hX hn).symm

/-- The presheaf underlying `localChainOnePointHomologyZeroSheaf S hX hn` is the presheaf of the
K-sheaf `localChainOnePointHomologyZeroKSheaf S hX hn`. -/
lemma localChainOnePointHomologyZeroSheaf_presheaf (hX : IsClosed X) (hn : finrank ℝ E = n) :
    (localChainOnePointHomologyZeroSheaf S hX hn).presheaf =
      (localChainOnePointHomologyZeroKSheaf S hX hn).obj.toPresheaf :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroSheaf_presheaf

/-- The stalk at `x` of `localChainOnePointHomologyZeroSheaf S hX hn` is the cohomology in degree
`0` of the local chains `C_(n - •)(M, M ∖ ({x} ∩ X))`. -/
def localChainOnePointHomologyZeroSheafStalkIso (hX : IsClosed X) (hn : finrank ℝ E = n)
    (x : OnePoint X) :
    (localChainOnePointHomologyZeroSheaf S hX hn).presheaf.stalk x ≅
      ((localChainKPresheaf (X := TopCat.of (OnePoint X)) S (onePointPreimage X) n).obj
        (op {x})).homology 0 :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroSheafStalkIso x

/-- `localChainOnePointHomologyZeroSheafStalkIso` sends the germ at `x` of a section over `U` to
its component on `{x}`, in the cohomology in degree `0` of the local chains on `{x}`. -/
@[reassoc (attr := simp)]
lemma germ_localChainOnePointHomologyZeroSheafStalkIso_hom (hX : IsClosed X)
    (hn : finrank ℝ E = n) (x : OnePoint X) (U : Opens (OnePoint X)) (hx : x ∈ U) :
    (localChainOnePointHomologyZeroSheaf S hX hn).presheaf.germ U x hx ≫
        (localChainOnePointHomologyZeroSheafStalkIso S hX hn x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (op U))
          (localChainOnePointHomologyZeroSheaf_presheaf S hX hn)) ≫
        (localChainOnePointHomologyZeroKSheaf S hX hn).obj.kRestrict U {x}
          (singleton_subset_iff.2 hx) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x}))
          (localChainOnePointHomologyZeroKSheaf_obj S hX hn)) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_onePointPreimage S hX hn).germ_homologyZeroSheafStalkIso_hom x U hx

/-- **The degree-`0` sheaf of local chains on `OnePoint X` vanishes at infinity.** The stalk of
`localChainOnePointHomologyZeroSheaf S hX hn` at the point at infinity is zero: the support
`K ∩ X` of `{∞}` is empty, so the local chains on `{∞}` are those of `M` modulo itself. -/
theorem isZero_stalk_infty_localChainOnePointHomologyZeroSheaf (hX : IsClosed X)
    (hn : finrank ℝ E = n) :
    IsZero ((localChainOnePointHomologyZeroSheaf S hX hn).presheaf.stalk OnePoint.infty) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_isZero
    (isPure_localChainKPresheaf_onePointPreimage S hX hn)
    (isZero_localChainKPresheaf_obj_of_eq_empty S n onePointPreimage_singleton_infty)

/-- The isomorphism of K-sheaves on a closed subset `X` of a Hausdorff topological `n`-manifold
without boundary `M` between the pullback along `X → OnePoint X` of
`localChainOnePointHomologyZeroKSheaf S hX hn` and the pullback along the inclusion `X → M` of
the orientation K-sheaf `K ↦ Hₙ(M, M ∖ K)` of `M`. It is the comparison
`TopCat.KPresheaf.IsPure.homologyZeroKSheafPullbackIso` of the pulled-back degree-`0` K-sheaves
of local chains (`pullback_obj_localChainKPresheaf_onePointPreimage`), followed by the pullback
of `localChainHomologyZeroKSheafIsoOrientationKSheaf`. -/
def localChainOnePointHomologyZeroKSheafPullbackIso (hX : IsClosed X) (hn : finrank ℝ E = n) :
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    (TopCat.KSheaf.pullback (OnePoint.coeHom X)
        OnePoint.coeHom_injective).obj (localChainOnePointHomologyZeroKSheaf S hX hn) ≅
      (TopCat.KSheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))
        (TopCat.injective_ofHom_subtypeVal X)).obj (orientationKSheaf S M E) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (TopCat.KSheaf.pullback _ OnePoint.coeHom_injective).mapIso
      (eqToIso (localChainOnePointHomologyZeroKSheaf_def S hX hn)) ≪≫
    (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroKSheafPullbackIso
      (isPure_localChainKPresheaf_coe S hn) OnePoint.coeHom_injective
      (TopCat.injective_ofHom_subtypeVal X)
      (pullback_obj_localChainKPresheaf_onePointPreimage S X n) ≪≫
    (TopCat.KSheaf.pullback _
        (TopCat.injective_ofHom_subtypeVal X)).mapIso
      (localChainHomologyZeroKSheafIsoOrientationKSheaf S hn)

lemma localChainOnePointHomologyZeroKSheafPullbackIso_def (hX : IsClosed X)
    (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroKSheafPullbackIso S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (TopCat.KSheaf.pullback _ OnePoint.coeHom_injective).mapIso
          (eqToIso (localChainOnePointHomologyZeroKSheaf_def S hX hn)) ≪≫
        (isPure_localChainKPresheaf_onePointPreimage S hX hn).homologyZeroKSheafPullbackIso
          (isPure_localChainKPresheaf_coe S hn) OnePoint.coeHom_injective
          (TopCat.injective_ofHom_subtypeVal X)
          (pullback_obj_localChainKPresheaf_onePointPreimage S X n) ≪≫
        (TopCat.KSheaf.pullback _
            (TopCat.injective_ofHom_subtypeVal X)).mapIso
          (localChainHomologyZeroKSheafIsoOrientationKSheaf S hn) :=
  (rfl)

/-- The component at a compact `K ⊆ X` of `localChainOnePointHomologyZeroKSheafPullbackIso` is an
`eqToHom`, which identifies the value at `K` of `localChainOnePointHomologyZeroKSheaf S hX hn`
with that at `K`, seen in `M`, of the degree-`0` K-sheaf of local chains on `M`, followed by the
component there of `localChainHomologyZeroKSheafIsoOrientationKSheaf`. -/
lemma localChainOnePointHomologyZeroKSheafPullbackIso_hom_hom_app (hX : IsClosed X)
    (hn : finrank ℝ E = n) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    (localChainOnePointHomologyZeroKSheafPullbackIso S hX hn).hom.hom.app K =
      eqToHom (Functor.congr_obj ((congrArg
          (fun G ↦ ((TopCat.KSheaf.pullback _ OnePoint.coeHom_injective).obj G).obj)
          (localChainOnePointHomologyZeroKSheaf_def S hX hn)).trans
          (TopCat.KPresheaf.IsPure.pullback_obj_homologyZeroKSheaf_obj
            (isPure_localChainKPresheaf_onePointPreimage S hX hn)
            (isPure_localChainKPresheaf_coe S hn) OnePoint.coeHom_injective
            (TopCat.injective_ofHom_subtypeVal X)
            (pullback_obj_localChainKPresheaf_onePointPreimage S X n))) K) ≫
        (localChainHomologyZeroKSheafIsoOrientationKSheaf S hn).hom.hom.app
          (op (Compacts.map (TopCat.ofHom (ContinuousMap.subtypeVal X))
            (TopCat.ofHom (ContinuousMap.subtypeVal X)).hom.continuous K.unop)) := by
  intro _ _
  rw [localChainOnePointHomologyZeroKSheafPullbackIso_def, Iso.trans_hom, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app,
    TopCat.KPresheaf.IsPure.homologyZeroKSheafPullbackIso_hom_hom_app, Functor.mapIso_hom,
    Functor.mapIso_hom, TopCat.KSheaf.pullback_map_hom, TopCat.KSheaf.pullback_map_hom,
    TopCat.KPresheaf.pullback_map_app, TopCat.KPresheaf.pullback_map_app, eqToIso.hom,
    ObjectProperty.eqToHom_hom, eqToHom_app]
  -- `exact`, not `rw`: after `pullback_map_app`, the morphisms in the goal are typed by the
  -- values of the pulled-back K-sheaves at `K`, and their components by values at the image of
  -- `K`, which agree only by unfolding `TopCat.KPresheaf.pullback`; `rw` cannot match there
  exact eqToHom_trans_assoc _ _ _

/-- The component at a compact `K ⊆ X` of the inverse of
`localChainOnePointHomologyZeroKSheafPullbackIso` is the component at `K`, seen in `M`, of the
inverse of `localChainHomologyZeroKSheafIsoOrientationKSheaf`, followed by an `eqToHom`, which
identifies the value there of the degree-`0` K-sheaf of local chains on `M` with that at `K` of
`localChainOnePointHomologyZeroKSheaf S hX hn`. -/
lemma localChainOnePointHomologyZeroKSheafPullbackIso_inv_hom_app (hX : IsClosed X)
    (hn : finrank ℝ E = n) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    (localChainOnePointHomologyZeroKSheafPullbackIso S hX hn).inv.hom.app K =
      (localChainHomologyZeroKSheafIsoOrientationKSheaf S hn).inv.hom.app
          (op (Compacts.map (TopCat.ofHom (ContinuousMap.subtypeVal X))
            (TopCat.ofHom (ContinuousMap.subtypeVal X)).hom.continuous K.unop)) ≫
        eqToHom (Functor.congr_obj ((congrArg
          (fun G ↦ ((TopCat.KSheaf.pullback _ OnePoint.coeHom_injective).obj G).obj)
          (localChainOnePointHomologyZeroKSheaf_def S hX hn)).trans
          (TopCat.KPresheaf.IsPure.pullback_obj_homologyZeroKSheaf_obj
            (isPure_localChainKPresheaf_onePointPreimage S hX hn)
            (isPure_localChainKPresheaf_coe S hn) OnePoint.coeHom_injective
            (TopCat.injective_ofHom_subtypeVal X)
            (pullback_obj_localChainKPresheaf_onePointPreimage S X n))).symm K) := by
  intro _ _
  rw [localChainOnePointHomologyZeroKSheafPullbackIso_def, Iso.trans_inv, Iso.trans_inv,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app,
    TopCat.KPresheaf.IsPure.homologyZeroKSheafPullbackIso_inv_hom_app, Functor.mapIso_inv,
    Functor.mapIso_inv, TopCat.KSheaf.pullback_map_hom, TopCat.KSheaf.pullback_map_hom,
    TopCat.KPresheaf.pullback_map_app, TopCat.KPresheaf.pullback_map_app, eqToIso.inv,
    ObjectProperty.eqToHom_hom, eqToHom_app]
  -- `exact`, not `rw`: as in `localChainOnePointHomologyZeroKSheafPullbackIso_hom_hom_app`
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

/-- **The degree-`0` sheaf of local chains on `OnePoint X` restricts to the orientation sheaf on
`X`.** For a closed subset `X` of a Hausdorff topological `n`-manifold without boundary `M` and
coefficients in a module `S`, the sheaf pullback of `localChainOnePointHomologyZeroSheaf S hX hn`
along `X → OnePoint X` is isomorphic to the sheaf pullback along the inclusion `X → M` of the
sheaf of the orientation K-sheaf `TauCeti.orientationKSheaf S M E`. It is
`TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso` for the isomorphism of pulled-back K-sheaves
`localChainOnePointHomologyZeroKSheafPullbackIso`. -/
def localChainOnePointHomologyZeroSheafPullbackIso (hX : IsClosed X) (hn : finrank ℝ E = n) :
    have := ChartedSpace.locallyCompactSpace E M
    (TopCat.Sheaf.pullback (ModuleCat.{w} Λ) (OnePoint.coeHom X)).obj
        (localChainOnePointHomologyZeroSheaf S hX hn) ≅
      (TopCat.Sheaf.pullback (ModuleCat.{w} Λ) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M)).inverse.obj
          (orientationKSheaf S M E)) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (TopCat.Sheaf.pullback _ _).mapIso
      (eqToIso (localChainOnePointHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hX hn)) ≪≫
    TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso OnePoint.coeHom_injective
      (TopCat.injective_ofHom_subtypeVal X)
      (localChainOnePointHomologyZeroKSheafPullbackIso S hX hn)

lemma localChainOnePointHomologyZeroSheafPullbackIso_def (hX : IsClosed X)
    (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroSheafPullbackIso S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (TopCat.Sheaf.pullback _ _).mapIso
          (eqToIso
            (localChainOnePointHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hX hn)) ≪≫
        TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso OnePoint.coeHom_injective
          (TopCat.injective_ofHom_subtypeVal X)
          (localChainOnePointHomologyZeroKSheafPullbackIso S hX hn) :=
  (rfl)

end SymplecticGeometry

end
