/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pure.HomologyZero.Pullback
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed

/-!
# Local chains along a closed subset, on `OnePoint X`

Let `M` be a Hausdorff space modelled on a finite-dimensional real normed space `E` with
`finrank ℝ E = n`, a topological `n`-manifold without boundary (dimension `0` included), and
`X ⊆ M` closed. On the one-point compactification `OnePoint X`, the local chains along `X`,
`K ↦ C_(n - •)(M, M ∖ (K ∩ X))` (Tau Ceti's `TauCeti.localChainKPresheaf` along
`SymplecticGeometry.relativeConeSupport X`), form a K-presheaf of cochain complexes. This file
shows that it is pure (`SymplecticGeometry.isPure_localChainKPresheaf_relativeConeSupport`), so
that its cohomology in degree `0` is a K-sheaf and a sheaf on `OnePoint X`, whose stalk at the
point at infinity vanishes, and whose pullback to `X` is that of the sheaf of Tau Ceti's
orientation K-sheaf `TauCeti.orientationKSheaf` on `M`.

The purity proof follows Tau Ceti's `TauCeti.isPure_localChainKPresheaf_coe`, with the support map
`K ↦ K ∩ X` on `OnePoint X` in place of `K ↦ K` on `M`: the homotopy K-sheaf axioms come from
`TauCeti.isHomotopyKSheaf_localChainKPresheaf` and the support facts of
`SymplecticGeometry.relativeConeSupport`, as in
`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`; the stalks from the local homology of
a manifold at a point (`TauCeti.isZero_singularHomology_complSingleton_of_ne`), the support of the
point at infinity being empty; and the lower bound from the vanishing of `Hₖ(M, M ∖ Z)` for
`k > n + 1` and `Z` closed (`TauCeti.isZero_localHomology_of_isClosed`). The vanishing at
infinity is `TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_isZero`. The comparison of
the pulled-back K-sheaves is the generic `TopCat.KPresheaf.IsPure.homologyZeroKSheafPullbackIso`,
which identifies the pullback to `X` with that of the degree-`0` K-sheaf of the pure local chains
on `M` (Tau Ceti's `TauCeti.isPure_localChainKPresheaf_coe`), followed by the identification of
the latter with the orientation K-sheaf; the comparison of the sheaf pullbacks comes from it
through `TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso`, as for the relative cone on a manifold
with boundary in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/RelativeCone/OnePoint.lean`.

These are the pieces, for a manifold without boundary, of Pardon's comparison of the cohomology
in degree `0` of local chains along a closed subset with an extension by zero of the orientation
sheaf, in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)].

## Main definitions

* `SymplecticGeometry.localChainOnePointHomologyZeroKSheaf S hX hn`: the K-sheaf on `OnePoint X`
  of the cohomology in degree `0` of `localChainKPresheaf S (relativeConeSupport X) n`.
* `SymplecticGeometry.localChainOnePointHomologyZeroSheaf S hX hn`: the sheaf that corresponds
  to it.
* `SymplecticGeometry.localChainOnePointHomologyZeroSheafStalkIso S hX hn x`: its stalk at `x`
  is the cohomology in degree `0` of the local chains on `{x}`.
* `SymplecticGeometry.localChainHomologyZeroKSheafIsoOrientationKSheaf S hn`: on `M`, the K-sheaf
  of the cohomology in degree `0` of the local chains is isomorphic to the orientation K-sheaf.
* `SymplecticGeometry.localChainOnePointHomologyZeroKSheafPullbackIso S hX hn`: the pullback to
  `X` of `localChainOnePointHomologyZeroKSheaf S hX hn` is isomorphic to that of the orientation
  K-sheaf of `M`.
* `SymplecticGeometry.localChainOnePointHomologyZeroSheafPullbackIso S hX hn`: the sheaf pullback
  of `localChainOnePointHomologyZeroSheaf S hX hn` along `X → OnePoint X` is isomorphic to the
  sheaf pullback along `X → M` of the sheaf of the orientation K-sheaf of `M`.

## Main results

* `SymplecticGeometry.isPure_localChainKPresheaf_relativeConeSupport`: the local chains along `X`
  on `OnePoint X` are pure.
* `SymplecticGeometry.isZero_stalk_infty_localChainOnePointHomologyZeroSheaf`: the stalk of
  `localChainOnePointHomologyZeroSheaf S hX hn` at the point at infinity is zero.
* `SymplecticGeometry.pullback_obj_localChainKPresheaf_relativeConeSupport`: for any `X ⊆ M`, the
  local chains along `X` on `OnePoint X`, pulled back along `X → OnePoint X`, are the local chains
  on `M`, pulled back along `X → M`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.5.1 and Lemmas A.6.3 and A.6.4 (Lemmas
  A.6.2 and A.6.3 in arXiv:1309.2370v4).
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
theorem pullback_obj_localChainKPresheaf_relativeConeSupport :
    (TopCat.KPresheaf.pullback (OnePoint.coeHom X)).obj
        (localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p) =
      (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        (localChainKPresheaf R (Compacts.coeOrderHom (TopCat.of M)) p) := by
  rw [pullback_obj_localChainKPresheaf, pullback_obj_localChainKPresheaf,
    coeOrderHom_comp_map_subtypeVal_eq_relativeConeSupport_comp_map_coe]

end Pullback

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] {X : Set M}

/-- **Local chains along a closed subset are pure on `OnePoint X`.** Let `M` be a Hausdorff space
modelled on a real normed space `E` of finite dimension `n`, a topological `n`-manifold without
boundary, and `X ⊆ M` closed. With coefficients in a module `S`, the K-presheaf
`K ↦ C_(n - •)(M, M ∖ (K ∩ X))` on the one-point compactification `OnePoint X` is pure
(`TopCat.KPresheaf.IsPure`, Definition A.5.1 of [Pardon2016]): it is a homotopy K-sheaf, its
stalks are exact outside degree `0`, since `Hₖ(M, M ∖ {x})` vanishes for `k ≠ n` and the support
of the point at infinity is empty, and its cohomology vanishes in degrees `≤ -2`, since
`Hₖ(M, M ∖ Z)` vanishes for `k > n + 1` and `Z` closed. -/
theorem isPure_localChainKPresheaf_relativeConeSupport (hX : IsClosed X)
    (hn : finrank ℝ E = n) :
    -- `X` is weakly locally compact, being closed in the locally compact `M`; this gives the
    -- Hausdorff instance on `OnePoint X` that `IsPure` needs
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    (localChainKPresheaf (X := TopCat.of (OnePoint X)) S (relativeConeSupport X) n).IsPure := by
  intro _ _
  refine
    { toIsHomotopyKSheaf := isHomotopyKSheaf_localChainKPresheaf (X := TopCat.of (OnePoint X)) S
        (relativeConeSupport X) n
        relativeConeSupport_bot (fun K L ↦ (relativeConeSupport_sup K L).subset)
        (fun K L ↦ (relativeConeSupport_inf K L).symm.subset) (isClosed_relativeConeSupport hX)
        fun K _ hT hTK ↦ exists_mem_compactNhds_disjoint_relativeConeSupport hX K hT hTK
      exactAt_singleton := fun x i hi ↦ (localChainComplex_extend_exactAt_iff S _ _ _).2
        fun k hk ↦ ?_
      locallyBoundedBelow := TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦
        ⟨univ, Filter.univ_mem, -2, fun K _ i hi ↦
          (localChainComplex_extend_exactAt_iff S _ _ _).2 fun k hk ↦
            isZero_localHomology_of_isClosed S (n := n)
              (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact S hn hK hk)
              (isClosed_relativeConeSupport hX K) (by omega)⟩ }
  rw [unop_op]
  induction x using OnePoint.rec with
  | infty =>
    rw [relativeConeSupport_singleton_infty]
    exact isZero_localHomology_empty S k
  | coe x =>
    rw [relativeConeSupport_singleton_coe]
    exact isZero_singularHomology_complSingleton_of_ne S (chartAt E (x : M))
      (mem_chart_source E _) hn fun h ↦ hi (by omega)

/-- The K-sheaf on the one-point compactification `OnePoint X` of a closed subset `X` of a
Hausdorff topological `n`-manifold without boundary `M` of the cohomology in degree `0` of the
local chains along `X`, with coefficients in a module `S`: on a compact `K ⊆ OnePoint X`, the
cohomology in degree `0` of `C_(n - •)(M, M ∖ (K ∩ X))`, that is `Hₙ(M, M ∖ (K ∩ X))`. It is a
K-sheaf because these local chains are pure
(`isPure_localChainKPresheaf_relativeConeSupport`). -/
def localChainOnePointHomologyZeroKSheaf (hX : IsClosed X) (hn : finrank ℝ E = n) :
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint X)) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroKSheaf

lemma localChainOnePointHomologyZeroKSheaf_def (hX : IsClosed X) (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroKSheaf S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroKSheaf :=
  (rfl)

@[simp]
lemma localChainOnePointHomologyZeroKSheaf_obj (hX : IsClosed X) (hn : finrank ℝ E = n) :
    (localChainOnePointHomologyZeroKSheaf S hX hn).obj =
      localChainKPresheaf (X := TopCat.of (OnePoint X)) S (relativeConeSupport X) n ⋙
        homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0 :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroKSheaf_obj

/-- The sheaf on the one-point compactification `OnePoint X` of a closed subset `X` of a Hausdorff
topological `n`-manifold without boundary that corresponds, under the equivalence of sheaves and
K-sheaves, to the K-sheaf `localChainOnePointHomologyZeroKSheaf S hX hn` of the cohomology in
degree `0` of the local chains along `X`. -/
def localChainOnePointHomologyZeroSheaf (hX : IsClosed X) (hn : finrank ℝ E = n) :
    TopCat.Sheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint X)) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroSheaf

/-- `localChainOnePointHomologyZeroSheaf S hX hn` is the sheaf of the cohomology in degree `0` of
the pure K-presheaf of local chains along `X`. -/
lemma localChainOnePointHomologyZeroSheaf_def (hX : IsClosed X) (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroSheaf S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroSheaf :=
  (rfl)

/-- The presheaf underlying `localChainOnePointHomologyZeroSheaf S hX hn` is the presheaf of the
K-sheaf `localChainOnePointHomologyZeroKSheaf S hX hn`. -/
lemma localChainOnePointHomologyZeroSheaf_presheaf (hX : IsClosed X) (hn : finrank ℝ E = n) :
    (localChainOnePointHomologyZeroSheaf S hX hn).presheaf =
      (localChainOnePointHomologyZeroKSheaf S hX hn).obj.toPresheaf :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroSheaf_presheaf

/-- The stalk at `x` of `localChainOnePointHomologyZeroSheaf S hX hn` is the cohomology in degree
`0` of the local chains `C_(n - •)(M, M ∖ ({x} ∩ X))`. -/
def localChainOnePointHomologyZeroSheafStalkIso (hX : IsClosed X) (hn : finrank ℝ E = n)
    (x : OnePoint X) :
    (localChainOnePointHomologyZeroSheaf S hX hn).presheaf.stalk x ≅
      ((localChainKPresheaf (X := TopCat.of (OnePoint X)) S (relativeConeSupport X) n).obj
        (op {x})).homology 0 :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroSheafStalkIso x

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
  (isPure_localChainKPresheaf_relativeConeSupport S hX hn).germ_homologyZeroSheafStalkIso_hom x U hx

/-- **The degree-`0` sheaf of local chains on `OnePoint X` vanishes at infinity.** The stalk of
`localChainOnePointHomologyZeroSheaf S hX hn` at the point at infinity is zero: the support
`K ∩ X` of `{∞}` is empty, so the local chains on `{∞}` are those of `M` modulo itself. -/
theorem isZero_stalk_infty_localChainOnePointHomologyZeroSheaf (hX : IsClosed X)
    (hn : finrank ℝ E = n) :
    IsZero ((localChainOnePointHomologyZeroSheaf S hX hn).presheaf.stalk OnePoint.infty) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_isZero
    (isPure_localChainKPresheaf_relativeConeSupport S hX hn)
    (isZero_localChainKPresheaf_obj_of_eq_empty S n relativeConeSupport_singleton_infty)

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

/-- The isomorphism of K-sheaves on a closed subset `X` of a Hausdorff topological `n`-manifold
without boundary `M` between the pullback along `X → OnePoint X` of
`localChainOnePointHomologyZeroKSheaf S hX hn` and the pullback along the inclusion `X → M` of
the orientation K-sheaf `K ↦ Hₙ(M, M ∖ K)` of `M`. It is the comparison
`TopCat.KPresheaf.IsPure.homologyZeroKSheafPullbackIso` of the pulled-back degree-`0` K-sheaves
of local chains (`pullback_obj_localChainKPresheaf_relativeConeSupport`), followed by the pullback
of `localChainHomologyZeroKSheafIsoOrientationKSheaf`. -/
def localChainOnePointHomologyZeroKSheafPullbackIso (hX : IsClosed X) (hn : finrank ℝ E = n) :
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    (TopCat.KSheaf.pullback (OnePoint.coeHom X)
        OnePoint.coeHom_injective).obj (localChainOnePointHomologyZeroKSheaf S hX hn) ≅
      (TopCat.KSheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))
        Subtype.val_injective).obj (orientationKSheaf S M E) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  -- the `show`s give `Subtype.val_injective` the type `Function.Injective ⇑g` that the generic
  -- lemmas expect; with its own type, `rw` cannot match them in the component lemmas below
  (TopCat.KSheaf.pullback _ OnePoint.coeHom_injective).mapIso
      (eqToIso (localChainOnePointHomologyZeroKSheaf_def S hX hn)) ≪≫
    (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroKSheafPullbackIso
      (isPure_localChainKPresheaf_coe S hn) OnePoint.coeHom_injective
      (show Function.Injective (TopCat.ofHom (ContinuousMap.subtypeVal X)) from
        Subtype.val_injective)
      (pullback_obj_localChainKPresheaf_relativeConeSupport S X n) ≪≫
    (TopCat.KSheaf.pullback _
        (show Function.Injective (TopCat.ofHom (ContinuousMap.subtypeVal X)) from
          Subtype.val_injective)).mapIso
      (localChainHomologyZeroKSheafIsoOrientationKSheaf S hn)

lemma localChainOnePointHomologyZeroKSheafPullbackIso_def (hX : IsClosed X)
    (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroKSheafPullbackIso S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (TopCat.KSheaf.pullback _ OnePoint.coeHom_injective).mapIso
          (eqToIso (localChainOnePointHomologyZeroKSheaf_def S hX hn)) ≪≫
        (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroKSheafPullbackIso
          (isPure_localChainKPresheaf_coe S hn) OnePoint.coeHom_injective
          (show Function.Injective (TopCat.ofHom (ContinuousMap.subtypeVal X)) from
            Subtype.val_injective)
          (pullback_obj_localChainKPresheaf_relativeConeSupport S X n) ≪≫
        (TopCat.KSheaf.pullback _
            (show Function.Injective (TopCat.ofHom (ContinuousMap.subtypeVal X)) from
              Subtype.val_injective)).mapIso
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
            (isPure_localChainKPresheaf_relativeConeSupport S hX hn)
            (isPure_localChainKPresheaf_coe S hn) OnePoint.coeHom_injective
            (show Function.Injective (TopCat.ofHom (ContinuousMap.subtypeVal X)) from
              Subtype.val_injective)
            (pullback_obj_localChainKPresheaf_relativeConeSupport S X n))) K) ≫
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
  -- `exact`, not `rw`: the target of the statement carries `Subtype.val_injective` with its own
  -- type, which `rw` cannot match against `Function.Injective ⇑g`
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
            (isPure_localChainKPresheaf_relativeConeSupport S hX hn)
            (isPure_localChainKPresheaf_coe S hn) OnePoint.coeHom_injective
            (show Function.Injective (TopCat.ofHom (ContinuousMap.subtypeVal X)) from
              Subtype.val_injective)
            (pullback_obj_localChainKPresheaf_relativeConeSupport S X n))).symm K) := by
  intro _ _
  rw [localChainOnePointHomologyZeroKSheafPullbackIso_def, Iso.trans_inv, Iso.trans_inv,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app,
    TopCat.KPresheaf.IsPure.homologyZeroKSheafPullbackIso_inv_hom_app, Functor.mapIso_inv,
    Functor.mapIso_inv, TopCat.KSheaf.pullback_map_hom, TopCat.KSheaf.pullback_map_hom,
    TopCat.KPresheaf.pullback_map_app, TopCat.KPresheaf.pullback_map_app, eqToIso.inv,
    ObjectProperty.eqToHom_hom, eqToHom_app]
  -- `exact`, not `rw`: the source of the statement carries `Subtype.val_injective` with its own
  -- type, which `rw` cannot match against `Function.Injective ⇑g`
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
      (eqToIso ((localChainOnePointHomologyZeroSheaf_def S hX hn).trans <|
        (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroSheaf_def.trans <|
          congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
            (localChainOnePointHomologyZeroKSheaf_def S hX hn).symm)) ≪≫
    TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso OnePoint.coeHom_injective Subtype.val_injective
      (localChainOnePointHomologyZeroKSheafPullbackIso S hX hn)

lemma localChainOnePointHomologyZeroSheafPullbackIso_def (hX : IsClosed X)
    (hn : finrank ℝ E = n) :
    localChainOnePointHomologyZeroSheafPullbackIso S hX hn =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      (TopCat.Sheaf.pullback _ _).mapIso
          (eqToIso ((localChainOnePointHomologyZeroSheaf_def S hX hn).trans <|
            (isPure_localChainKPresheaf_relativeConeSupport S hX hn).homologyZeroSheaf_def.trans <|
              congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
                (localChainOnePointHomologyZeroKSheaf_def S hX hn).symm)) ≪≫
        TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso OnePoint.coeHom_injective
          Subtype.val_injective (localChainOnePointHomologyZeroKSheafPullbackIso S hX hn) :=
  (rfl)

end SymplecticGeometry

end
