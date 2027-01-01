/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap
public import SymplecticGeometry.Topology.Compactification.OnePoint.Compacts
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.TameBoundarySubset
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.Topology.Category.TopCat.OnePoint
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pure.HomologyZero.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
public import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldWithBoundary
import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.Topology.Sets.Compacts
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The relative cone K-presheaf

Let `N` be any subset of a space `M`, and `Z` a monotone map from the compact subsets of a
space `Y` to the subsets of `M`. For an integer `p`, the relative singular chains
`C_(p - •)(N, N ∖ Z K)` and `C_(p - •)(M, M ∖ Z K)` are K-presheaves on `Y` (Tau Ceti's
`TauCeti.localChainKPresheaf`, along `Z` and along its preimage
`SymplecticGeometry.relativeConeSupportOf N Z` in `N`), and the inclusion of `N` in `M` induces
a morphism between them (`SymplecticGeometry.relativeConeInclusion`, an instance of
`TauCeti.localChainKPresheafMap`). Its objectwise mapping cone
(`SymplecticGeometry.relativeConeKPresheafOf`) has term `C_(p - 1 - k)(N, N ∖ Z K) ⊕
C_(p - k)(M, M ∖ Z K)` in degree `k` on `K`.

Two support maps matter here. For a closed subset `X` of `M`, a compact set `K` of the one-point
compactification `OnePoint X` meets `M` in the subset `K ∩ X`, the image in `M` of its trace on
`X` (`TauCeti.onePointPreimage`, in
`TauCeti/Topology/Compactification/OnePoint/Compacts.lean`), which takes
closed values; the cone along it is the *relative cone K-presheaf*
(`SymplecticGeometry.relativeConeKPresheaf`) on `OnePoint X`. The
same cone on `M` itself, indexed by the compact subsets of `M`, is the cone along Tau Ceti's
`TopologicalSpace.Compacts.coeOrderHom`.

For an `(n + 1)`-dimensional manifold `M` with boundary, `N` a subset of its boundary and
`p = n + 1`, this is the complex of Pardon's relative Poincaré–Lefschetz duality
[Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)]. Its homotopy K-sheaf axioms need
nothing of the manifold, so this file states them for any space `M` and any support map that
satisfies the hypotheses of Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, when
filtered colimits of coefficients exist and are exact
(`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheafOf`), and checks those hypotheses for
any closed `X ⊆ M` that is Hausdorff and weakly locally compact
(`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`) and for `M` Hausdorff and weakly
locally compact (`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom`, as in
Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf_coe`): both
K-presheaves of relative chains are homotopy K-sheaves by Pardon's Lemma A.6.3 (Lemma A.6.2 in
arXiv:1309.2370v4), Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, and mapping cones
of homotopy K-sheaves are homotopy K-sheaves
(`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`, Pardon's Lemma A.2.11). The construction
and this argument follow Tau Ceti's absolute partial virtual complexes, the mapping cone of the
chains on the boundary of a deformation space
(`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex` and
`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_absolutePartialVirtualComplex`), with a closed
subset of a space in place of an implicit atlas. The chains of
`N` along its support map `SymplecticGeometry.relativeConeSupportOf N Z`, the preimage of `Z`
under the inclusion of `N`, form a homotopy K-sheaf by
`TauCeti.isHomotopyKSheaf_localChainKPresheaf_of_preimage`.

The subsets `N` for which the cone is pure are the *tame boundary subsets*
(`SymplecticGeometry.IsTameBoundarySubset`), the condition on `N` in [Pardon2016, Lemma A.6.4].
They and the bounds on their local homology that purity needs are in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/TameBoundarySubset.lean`.

The stalk and bound arguments for purity depend only on the support map, so they are stated once
for the cone along any support map and used for both cones.

## Main definitions

* `SymplecticGeometry.relativeConeSupportOf N Z`: the monotone map `K ↦ N ∩ Z K` to the subsets
  of `N`, for a monotone map `Z` from the compact subsets of a space `Y` to the subsets of `M`.
* `SymplecticGeometry.relativeConeInclusion R N Z p`: the morphism
  `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` of K-presheaves on `Y` induced by the
  inclusion of `N`.
* `SymplecticGeometry.relativeConeKPresheafOf R N Z p`: its mapping cone.
* `SymplecticGeometry.relativeConeKPresheaf R X N p`: the cone along `onePointPreimage X`.
* `SymplecticGeometry.relativeConeKPresheafOfHomologyIsoOfDisjoint`: at a compact set `L` with
  `Z L` disjoint from `N`, the cohomology in degree `p - m` of the cone is the local homology
  `Hₘ(M, M ∖ Z L)`, since the first term of the cone vanishes; in degrees above `p` the cone is
  exact (`SymplecticGeometry.exactAt_relativeConeKPresheafOf_obj_of_disjoint`).
* `SymplecticGeometry.relativeConeKPresheafEmptyHomologyIso`: for `N = ∅`, the cohomology in
  degree `p - m` of the global sections of `relativeConeKPresheaf R X ∅ p` is the local homology
  `Hₘ(M, M ∖ X)`; in degrees above `p` they are exact
  (`SymplecticGeometry.exactAt_relativeConeKPresheaf_empty_obj_top`).
* `SymplecticGeometry.relativeConeHomologyZeroKSheaf S hN` and
  `SymplecticGeometry.relativeConeHomologyZeroSheaf S hN`: for a tame boundary subset `N` of a
  Hausdorff `(n + 1)`-manifold with boundary `M` and coefficients in a module, the K-sheaf on `M`
  of the cohomology in degree `0` of the cone on `M`, and the sheaf that corresponds to it.
  `SymplecticGeometry.relativeConeHomologyZeroSheafStalkIso` identifies the stalk of the sheaf at
  `x` with the cohomology in degree `0` of the cone on `{x}` (`TopCat.KSheaf.sheafStalkIso`), and
  `SymplecticGeometry.germ_relativeConeHomologyZeroSheafStalkIso_hom` says that it sends a germ to
  the restriction of its section to `{x}`. These are the constructions of
  `SymplecticGeometry/Topology/Sheaves/KSheaf/Pure/HomologyZero/Basic.lean` for any pure K-presheaf
  (`TopCat.KPresheaf.IsPure.homologyZeroKSheaf`), applied to the cone on `M`.

## Main results

* `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheafOf`: with filtered colimits of
  coefficients that exist and are exact, the cone along a support map that satisfies the
  hypotheses of Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf` is a homotopy K-sheaf.
  `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf` and
  `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom` apply it on
  `OnePoint X`, for `X` closed in `M`, Hausdorff and weakly locally compact, and on `M`, for `M`
  Hausdorff and weakly locally compact.
* `SymplecticGeometry.exactAt_relativeConeKPresheafOf_obj_singleton`: for a Hausdorff
  `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, and a support map `Z` from the
  compact sets of any space `Y` to the subsets of `M`, the stalk at `y` of
  `relativeConeKPresheafOf R N Z (n + 1)` is exact outside degree `0` when `Z {y}` has at most one
  point. Tau Ceti's
  `CochainComplex.exactAt_mappingCone` reduces this to the vanishing of `Hₖ(M, M ∖ {x})` for
  `k ≠ n + 1`, Tau Ceti's `TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace` in the
  charts `chartedSpaceHalfSpace`, and of `Hₖ(N, N ∖ {x})` for `k ≠ n`
  (`SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_singleton`), through Tau Ceti's
  `TauCeti.localChainComplex_extend_exactAt_iff`.
* `SymplecticGeometry.isPure_relativeConeKPresheafOf`: the cone along a support map with closed
  values that have at most one point over each point is pure (Tau
  Ceti's `TopCat.KPresheaf.IsPure`) once it is a homotopy K-sheaf. The bound below is uniform,
  from the bounds for `N`
  (`SymplecticGeometry.IsTameBoundarySubset.exactAt_localChainKPresheaf_obj_of_isClosed`) and
  for `M` (`SymplecticGeometry.exactAt_localChainKPresheaf_obj_of_isClosed`, in
  `SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/ManifoldWithBoundary.lean`) and
  `TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor`, as in Tau Ceti's
  `TauCeti.ImplicitAtlas.locallyBoundedBelow_partialVirtualComplex`.
* `SymplecticGeometry.exactAt_relativeConeKPresheaf_obj_singleton` and
  `SymplecticGeometry.isPure_relativeConeKPresheaf`: for `X` closed and `N` a tame boundary
  subset, the stalks of `relativeConeKPresheaf R X N (n + 1)` are exact outside degree `0`, and
  with coefficients in a module it is pure; at the point at infinity both supports are empty.
* `SymplecticGeometry.isPure_relativeConeKPresheafOf_coeOrderHom`: the cone on `M`, along
  `TopologicalSpace.Compacts.coeOrderHom`, is pure for a Hausdorff
  `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, `p = n + 1` and coefficients
  in a module. Its cohomology in degree `0` is then a K-sheaf, by Tau Ceti's
  `TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`.
* `SymplecticGeometry.exactAt_relativeConeKPresheafOf_obj_singleton_of_notMem` and
  `SymplecticGeometry.isZero_stalk_relativeConeHomologyZeroSheaf`: at a point `x` of `M` outside
  `W = int M ∪ int N`, `int N` the interior of `N` in `∂M`, the stalk complex of the cone along a
  support map that sends the point to `{x}` or to nothing is exact in every degree, so the sheaf of
  the cohomology in degree `0` of the cone on `M` has zero stalk at `x`. At such a point `x` is a
  boundary point of `M`, where `Hₖ(M, M ∖ {x})` vanishes by Tau Ceti's
  `TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero` in the charts
  `chartedSpaceHalfSpace`, and `Hₖ(N, N ∖ {x})` vanishes by
  `SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_singleton_of_notMem_interior`.
* `SymplecticGeometry.isZero_relativeConeKPresheafOf_obj_of_eq_empty`: the cone vanishes on every
  compact set `L` with `Z L = ∅`, since both of its terms then vanish
  (`TauCeti.isZero_localChainKPresheaf_obj_of_eq_empty`).
* `SymplecticGeometry.pullback_obj_relativeConeKPresheafOf`: the pullback of the cone along a
  support map `Z` by a continuous map `f` (Tau Ceti's `TopCat.KPresheaf.pullback`) is the cone
  along `K ↦ Z (f K)`.
* `SymplecticGeometry.pullback_obj_relativeConeKPresheafOf_coeOrderHom` and
  `SymplecticGeometry.relativeConeKPresheafPullbackIso`: for any `X ⊆ M`, the cone on `M` pulled
  back along the inclusion `X → M` and the cone on `OnePoint X` pulled back along
  `X → OnePoint X` are equal, hence isomorphic as K-presheaves on `X`: both are the cone along
  `K ↦ K` seen in `M`
  (`TauCeti.coeOrderHom_comp_map_subtypeVal_eq_onePointPreimage_comp_map_coe`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemmas A.2.11, A.6.3 and A.6.4 (Lemmas A.2.11, A.6.2
  and A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] (X : Set M) (N : Set M)

/-! ### Cones of relative chains along a support map

For a monotone map `Z` from the compact subsets of a space `Y` to the subsets of `M`, the
inclusion of `N` in `M` induces a morphism from the relative chains of `N` along the preimage of
`Z` to those of `M` along `Z`. Both relative cones, on `OnePoint X` and on `M`, are its mapping
cone, for two choices of `Z`. -/

section Cone

variable {Y : TopCat.{w}} (Z : Compacts Y →o Set M) (p : ℤ)

/-- The subset `N ∩ Z K` of `N`, for a monotone map `Z` from the compact subsets of a space `Y` to
the subsets of `M`: the preimage of `Z K` under the inclusion of `N` in `M`. -/
def relativeConeSupportOf : Compacts Y →o Set N :=
  (OrderHom.ofClass (CompleteLatticeHom.setPreimage ((↑) : N → M))).comp Z

omit [TopologicalSpace M] in
variable {N Z} in
@[simp]
lemma relativeConeSupportOf_apply (K : Compacts Y) :
    relativeConeSupportOf N Z K = (↑) ⁻¹' Z K :=
  (rfl)

variable {N Z} in
/-- The subset `N ∩ Z K` of `N` is closed in `N` when `Z K` is closed in `M`. -/
lemma isClosed_relativeConeSupportOf {K : Compacts Y} (hK : IsClosed (Z K)) :
    IsClosed (relativeConeSupportOf N Z K) := by
  rw [relativeConeSupportOf_apply]
  exact hK.preimage continuous_subtypeVal

omit [TopologicalSpace M] in
variable {N Z} in
/-- The subset `N ∩ Z K` of `N` is empty if and only if `N` does not meet `Z K`. -/
lemma relativeConeSupportOf_eq_empty_iff {K : Compacts Y} :
    relativeConeSupportOf N Z K = ∅ ↔ Disjoint N (Z K) := by
  rw [relativeConeSupportOf_apply, preimage_eq_empty_iff, Subtype.range_coe, disjoint_comm]

/-- The preimage of `Z K` under the inclusion of `N` in `M` lies in
`relativeConeSupportOf N Z K`. -/
lemma subtypeVal_preimage_subset_relativeConeSupportOf (K : Compacts Y) :
    ContinuousMap.subtypeVal N ⁻¹' Z K ⊆ relativeConeSupportOf N Z K := fun x hx ↦ by
  rwa [relativeConeSupportOf_apply, mem_preimage, ← ContinuousMap.subtypeVal_apply]

omit [TopologicalSpace M] in
variable {N Z} in
/-- The inclusion of `N` in `M` maps the complement of `relativeConeSupportOf N Z K` into the
complement of `Z K`. -/
lemma mapsTo_subtypeVal_compl_relativeConeSupportOf (K : Compacts Y) :
    MapsTo Subtype.val (relativeConeSupportOf N Z K)ᶜ (Z K)ᶜ :=
  fun _ hq ↦ by rwa [mem_compl_iff, relativeConeSupportOf_apply, mem_preimage] at hq

omit [TopologicalSpace M] in
variable {N Z} in
/-- If `G` acts on `M` and on `N` compatibly with the inclusion of `N` in `M`, and `g : G` maps
the complement of `Z K` into itself, then `g` maps the complement of
`relativeConeSupportOf N Z K` into itself. -/
lemma mapsTo_smul_compl_relativeConeSupportOf {G : Type*} [SMul G M] [SMul G N]
    (hsmul : ∀ (g : G) (q : N), ((g • q : N) : M) = g • (q : M)) {g : G} {K : Compacts Y}
    (hg : MapsTo (g • · : M → M) (Z K)ᶜ (Z K)ᶜ) :
    MapsTo (g • · : N → N) (relativeConeSupportOf N Z K)ᶜ (relativeConeSupportOf N Z K)ᶜ :=
  fun q hq ↦ by
    rw [mem_compl_iff, relativeConeSupportOf_apply, mem_preimage] at hq ⊢
    rw [hsmul]
    exact hg hq

/-- The morphism `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` of K-presheaves on `Y` induced
by the inclusion of `N` in `M`. -/
def relativeConeInclusion :
    localChainKPresheaf R (relativeConeSupportOf N Z) p ⟶ localChainKPresheaf R Z p :=
  localChainKPresheafMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_subset_relativeConeSupportOf N Z) p

lemma relativeConeInclusion_def :
    relativeConeInclusion R N Z p =
      localChainKPresheafMap R (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_subset_relativeConeSupportOf N Z) p :=
  (rfl)

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `𝟙 _ ≫ x = x`, for the left side `x`, which it proves
-- while this lemma is untagged.
-- Stated in the type of the right side, as `localChainKPresheafMap_app`.
lemma relativeConeInclusion_app (K : (Compacts Y)ᵒᵖ) :
    Eq (α := (localChainComplex R (relativeConeSupportOf N Z K.unop)).extend
        (ComplexShape.embeddingUpIntLE p) ⟶
        (localChainComplex R (Z K.unop)).extend (ComplexShape.embeddingUpIntLE p))
      ((relativeConeInclusion R N Z p).app K)
      (extendMap (localChainMap R (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_subset_relativeConeSupportOf N Z K.unop)) _) := by
  rw [relativeConeInclusion_def, localChainKPresheafMap_app]

/-- The relative cone K-presheaf along a monotone map `Z` from the compact subsets of a space `Y`
to the subsets of `M`, for `N ⊆ M`: on a compact set `K`, the mapping cone of the map
`C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` induced by the inclusion of `N`. Its term in
degree `k` is `C_(p - 1 - k)(N, N ∖ Z K) ⊕ C_(p - k)(M, M ∖ Z K)`. -/
-- The body is exposed so that the values are definitionally mapping cones: the statement of
-- `relativeConeKPresheafOf_map`, a map between values, typechecks only then.
@[expose]
def relativeConeKPresheafOf : TopCat.KPresheaf (CochainComplex A ℤ) Y :=
  NatTrans.mappingConeFunctor (relativeConeInclusion R N Z p)

lemma relativeConeKPresheafOf_def :
    relativeConeKPresheafOf R N Z p =
      NatTrans.mappingConeFunctor (relativeConeInclusion R N Z p) :=
  (rfl)

@[simp]
lemma relativeConeKPresheafOf_obj (K : (Compacts Y)ᵒᵖ) :
    (relativeConeKPresheafOf R N Z p).obj K =
      CochainComplex.mappingCone ((relativeConeInclusion R N Z p).app K) :=
  (rfl)

lemma relativeConeKPresheafOf_map {K L : (Compacts Y)ᵒᵖ} (h : K ⟶ L) :
    (relativeConeKPresheafOf R N Z p).map h =
      CochainComplex.mappingCone.map _ _
        ((localChainKPresheaf R (relativeConeSupportOf N Z) p).map h)
        ((localChainKPresheaf R Z p).map h)
        ((relativeConeInclusion R N Z p).naturality h).symm :=
  (rfl)

variable {N Z} in
/-- The value of a relative cone at a compact set depends only on the subset `Z K` of `M`: for
support maps `Z` on `Y` and `Z'` on `Y'` and compact sets with `Z K = Z' K'`, the cones of `Z` at
`K` and of `Z'` at `K'` are equal. -/
lemma relativeConeKPresheafOf_obj_eq_of_eq {Y' : TopCat.{w}} {Z' : Compacts Y' →o Set M}
    {K : (Compacts Y)ᵒᵖ} {K' : (Compacts Y')ᵒᵖ} (h : Z K.unop = Z' K'.unop) :
    (relativeConeKPresheafOf R N Z' p).obj K' = (relativeConeKPresheafOf R N Z p).obj K := by
  rw [relativeConeKPresheafOf_obj, relativeConeKPresheafOf_obj, relativeConeInclusion_app,
    relativeConeInclusion_app]
  have key : ∀ (S S' : Set N) (U U' : Set M) (_ : S = S') (_ : U = U')
      (i : ContinuousMap.subtypeVal N ⁻¹' U ⊆ S) (i' : ContinuousMap.subtypeVal N ⁻¹' U' ⊆ S'),
      CochainComplex.mappingCone (extendMap (localChainMap R (ContinuousMap.subtypeVal N) i')
          (ComplexShape.embeddingUpIntLE p)) =
        CochainComplex.mappingCone (extendMap (localChainMap R (ContinuousMap.subtypeVal N) i)
          (ComplexShape.embeddingUpIntLE p)) := by
    intro S S' U U' hS hU i i'
    subst hS hU
    rfl
  exact key _ _ _ _ (by rw [relativeConeSupportOf_apply, relativeConeSupportOf_apply, h]) h _ _

variable {N Z} in
/-- At a compact set `L` with `Z L` disjoint from `N`, the chains `C_(p - •)(N, N ∖ Z L)` of the
first term of the relative cone vanish. -/
lemma isZero_localChainKPresheaf_relativeConeSupportOf_obj {L : Compacts Y}
    (hL : Disjoint N (Z L)) :
    IsZero ((localChainKPresheaf R (relativeConeSupportOf N Z) p).obj (op L)) :=
  isZero_localChainKPresheaf_obj_of_eq_empty R p (relativeConeSupportOf_eq_empty_iff.2 hL)

variable {N Z} in
/-- At a compact set `L` with `Z L` disjoint from `N`, the first term of the relative cone
vanishes, so the inclusion of the second term into the cone is an isomorphism. -/
lemma isIso_inr_relativeConeInclusion_app_of_disjoint {L : Compacts Y} (hL : Disjoint N (Z L)) :
    IsIso (CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z p).app (op L))) :=
  CochainComplex.mappingCone.isIso_inr_of_isZero _
    (isZero_localChainKPresheaf_relativeConeSupportOf_obj R p hL)

variable {N Z} in
/-- At a compact set `L` with `Z L = ∅`, the relative cone vanishes: both of its terms are chains
of a space modulo itself. -/
lemma isZero_relativeConeKPresheafOf_obj_of_eq_empty {L : Compacts Y} (hL : Z L = ∅) :
    IsZero ((relativeConeKPresheafOf R N Z p).obj (op L)) := by
  have := isIso_inr_relativeConeInclusion_app_of_disjoint R p (N := N) (hL ▸ disjoint_empty N)
  rw [relativeConeKPresheafOf_obj]
  exact (isZero_localChainKPresheaf_obj_of_eq_empty R p hL).of_iso
    (asIso (CochainComplex.mappingCone.inr _)).symm

variable {N Z} in
/-- **Away from `N`, the relative cone computes local homology.** At a compact set `L` with
`Z L` disjoint from `N`, and for `m : ℕ` with `p - m = i`, the cohomology in degree `i` of the
relative cone `(relativeConeKPresheafOf R N Z p).obj L` is the local homology
`Hₘ(M, M ∖ Z L)`: the first term of the cone vanishes, and the second is
`C_(p - •)(M, M ∖ Z L)`, whose cohomology `TauCeti.localChainKPresheafHomologyIsoOf` gives. -/
def relativeConeKPresheafOfHomologyIsoOfDisjoint {L : Compacts Y} (hL : Disjoint N (Z L))
    (m : ℕ) {i : ℤ} (hi : p - m = i) :
    ((relativeConeKPresheafOf R N Z p).obj (op L)).homology i ≅ localHomology R (Z L) m :=
  have := isIso_inr_relativeConeInclusion_app_of_disjoint R p hL
  (homologyFunctor A _ i).mapIso
      (asIso (CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z p).app (op L)))).symm ≪≫
    (localChainKPresheafHomologyIsoOf R Z p m hi).app (op L)

lemma relativeConeKPresheafOfHomologyIsoOfDisjoint_def {L : Compacts Y} (hL : Disjoint N (Z L))
    (m : ℕ) {i : ℤ} (hi : p - m = i) :
    relativeConeKPresheafOfHomologyIsoOfDisjoint R p hL m hi =
      have := isIso_inr_relativeConeInclusion_app_of_disjoint R p hL
      (homologyFunctor A _ i).mapIso
          (asIso (CochainComplex.mappingCone.inr
            ((relativeConeInclusion R N Z p).app (op L)))).symm ≪≫
        (localChainKPresheafHomologyIsoOf R Z p m hi).app (op L) :=
  (rfl)

variable {N Z} in
/-- The forward map of `relativeConeKPresheafOfHomologyIsoOfDisjoint`: the map in cohomology of
the inverse of `inr`, followed by the identification of the cohomology in degree `i = p - m` of
`C_(p - •)(M, M ∖ Z L)` with `Hₘ(M, M ∖ Z L)`. -/
lemma relativeConeKPresheafOfHomologyIsoOfDisjoint_hom {L : Compacts Y} (hL : Disjoint N (Z L))
    (m : ℕ) {i : ℤ} (hi : p - m = i) :
    have := isIso_inr_relativeConeInclusion_app_of_disjoint R p hL
    (relativeConeKPresheafOfHomologyIsoOfDisjoint R p hL m hi).hom =
      homologyMap (inv (CochainComplex.mappingCone.inr
          ((relativeConeInclusion R N Z p).app (op L)))) i ≫
        ((localChainComplex R (Z L)).extendHomologyIso (ComplexShape.embeddingUpIntLE p)
          hi).hom := by
  intro
  rw [relativeConeKPresheafOfHomologyIsoOfDisjoint_def, Iso.trans_hom, Iso.app_hom,
    localChainKPresheafHomologyIsoOf_hom_app, Functor.mapIso_hom, Iso.symm_hom, asIso_inv,
    homologyFunctor_map]
  -- the two sides differ only by `unop (op L)` in place of `L`
  rfl

variable {N Z} in
/-- After the inclusion `inr` of the second term into the cone, the isomorphism
`relativeConeKPresheafOfHomologyIsoOfDisjoint` is the identification of the cohomology in degree
`i = p - m` of `C_(p - •)(M, M ∖ Z L)` with `Hₘ(M, M ∖ Z L)`. -/
lemma homologyMap_inr_comp_relativeConeKPresheafOfHomologyIsoOfDisjoint_hom {L : Compacts Y}
    (hL : Disjoint N (Z L)) (m : ℕ) {i : ℤ} (hi : p - m = i) :
    homologyMap (CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z p).app (op L))) i ≫
        (relativeConeKPresheafOfHomologyIsoOfDisjoint R p hL m hi).hom =
      ((localChainComplex R (Z L)).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hi).hom := by
  have := isIso_inr_relativeConeInclusion_app_of_disjoint R p hL
  rw [relativeConeKPresheafOfHomologyIsoOfDisjoint_hom]
  exact (homologyMap_comp_assoc _ _ _ _).symm.trans (by
    rw [IsIso.hom_inv_id, homologyMap_id]; exact Category.id_comp _)

variable {N Z} in
/-- At a compact set `L` with `Z L` disjoint from `N`, the relative cone
`(relativeConeKPresheafOf R N Z p).obj L` is exact in every degree `i > p`, where the chains
`C_(p - •)(M, M ∖ Z L)` vanish. -/
theorem exactAt_relativeConeKPresheafOf_obj_of_disjoint {L : Compacts Y} (hL : Disjoint N (Z L))
    {i : ℤ} (hi : p < i) :
    ((relativeConeKPresheafOf R N Z p).obj (op L)).ExactAt i := by
  have := isIso_inr_relativeConeInclusion_app_of_disjoint R p hL
  rw [exactAt_iff_isZero_homology]
  exact (extend_exactAt _ _ i ((ComplexShape.notMem_range_embeddingUpIntLE_iff p i).2
    hi)).isZero_homology.of_iso
      ((homologyFunctor A _ i).mapIso (asIso (CochainComplex.mappingCone.inr
        ((relativeConeInclusion R N Z p).app (op L))))).symm

variable {Z} [T2Space Y]

/-- **Relative cone K-presheaves are homotopy K-sheaves.** For `N ⊆ M` and a monotone map `Z`
from the compact subsets of a space `Y` to the subsets of `M` that satisfies the hypotheses of Tau
Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, the K-presheaf on `Y` that sends `K` to the
mapping cone of `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` satisfies Pardon's homotopy
K-sheaf axioms (Definition A.2.5 of [Pardon2016]), when filtered colimits exist and are exact in
the category of coefficients. -/
theorem isHomotopyKSheaf_relativeConeKPresheafOf [HasFilteredColimitsOfSize.{w, w} A]
    [AB5OfSize.{w, w} A] [WeaklyLocallyCompactSpace Y] (hbot : Z ⊥ = ∅)
    (hsup : ∀ K L, Z (K ⊔ L) ⊆ Z K ∪ Z L) (hinf : ∀ K L, Z K ∩ Z L ⊆ Z (K ⊓ L))
    (hclosed : ∀ K, IsClosed (Z K))
    (hnhds : ∀ (K : Compacts Y) (T : Set M), IsCompact T → Disjoint T (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint T (Z L)) :
    (relativeConeKPresheafOf R N Z p).IsHomotopyKSheaf :=
  TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor _
    (isHomotopyKSheaf_localChainKPresheaf_of_preimage R p continuous_subtypeVal
      relativeConeSupportOf_apply hbot hsup hinf hclosed hnhds)
    (isHomotopyKSheaf_localChainKPresheaf R Z p hbot hsup hinf hclosed hnhds)

/-- **The relative cone K-presheaf on `M` is a homotopy K-sheaf.** For a Hausdorff, weakly
locally compact space `M` and any `N ⊆ M`, the K-presheaf on `M` that sends a compact `K ⊆ M` to
the mapping cone of `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` satisfies Pardon's homotopy
K-sheaf axioms (Definition A.2.5 of [Pardon2016]), when filtered colimits exist and are exact in
the category of coefficients. -/
theorem isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom [HasFilteredColimitsOfSize.{w, w} A]
    [AB5OfSize.{w, w} A] [T2Space M] [WeaklyLocallyCompactSpace M] :
    (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p).IsHomotopyKSheaf :=
  isHomotopyKSheaf_relativeConeKPresheafOf R N p (by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun K ↦ K.isCompact.isClosed) fun K _ hT hTK ↦
      let ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT.isClosed hTK.symm
      ⟨L, hL, hLT.symm⟩

end Cone

variable (p : ℤ)

/-- The relative cone K-presheaf on the one-point compactification of `X ⊆ M`, for `N ⊆ M`: on a
compact set `K`, the mapping cone of the map `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` induced
by the inclusion of `N`, where `K` stands for the subset `K ∩ X` of `M`. Its term in degree `k`
is `C_(p - 1 - k)(N, N ∖ K) ⊕ C_(p - k)(M, M ∖ K)`. -/
def relativeConeKPresheaf : TopCat.KPresheaf (CochainComplex A ℤ) (TopCat.of (OnePoint X)) :=
  relativeConeKPresheafOf R N (Y := TopCat.of (OnePoint X)) (onePointPreimage X) p

lemma relativeConeKPresheaf_def :
    relativeConeKPresheaf R X N p =
      relativeConeKPresheafOf R N (Y := TopCat.of (OnePoint X)) (onePointPreimage X) p :=
  (rfl)

/-! ### The homotopy K-sheaf axioms -/

section Homotopy

variable {X} [WeaklyLocallyCompactSpace X] [T2Space X]

/-- **The relative cone K-presheaf is a homotopy K-sheaf.** For a closed subset `X` of a space
`M`, with `X` Hausdorff and weakly locally compact, and any `N ⊆ M`, the K-presheaf on
`OnePoint X` that sends `K` to the mapping cone of `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)`,
with `K` standing for `K ∩ X`, satisfies Pardon's homotopy K-sheaf axioms (Definition A.2.5 of
[Pardon2016]), when filtered colimits exist and are exact in the category of coefficients. -/
theorem isHomotopyKSheaf_relativeConeKPresheaf [HasFilteredColimitsOfSize.{w, w} A]
    [AB5OfSize.{w, w} A] (hX : IsClosed X) :
    (relativeConeKPresheaf R X N p).IsHomotopyKSheaf := by
  rw [relativeConeKPresheaf_def]
  exact isHomotopyKSheaf_relativeConeKPresheafOf R N p onePointPreimage_bot
    (fun K L ↦ (onePointPreimage_sup K L).subset)
    (fun K L ↦ (onePointPreimage_inf K L).symm.subset) (isClosed_onePointPreimage hX)
    fun K _ hT hTK ↦ exists_mem_compactNhds_disjoint_onePointPreimage hX K hT hTK

end Homotopy


/-! ### Stalks and purity of cones of relative chains along a support map -/

section SupportMap

open scoped Manifold

variable {N} {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {Y : TopCat.{w}}

attribute [local instance] chartedSpaceHalfSpace in
/-- **The stalks of a relative cone K-presheaf are concentrated in degree `0`.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and `Z` a monotone
map from the compact subsets of a space `Y` to the subsets of `M`. At any point `y` of `Y` at
which `Z {y}` has at most one point, the stalk of `relativeConeKPresheafOf R N Z (n + 1)`, the
mapping cone of `C_(n + 1 - •)(N, N ∖ Z {y}) ⟶ C_(n + 1 - •)(M, M ∖ Z {y})`, is exact in every
degree `i ≠ 0`. -/
theorem exactAt_relativeConeKPresheafOf_obj_singleton (hN : IsTameBoundarySubset n N)
    (Z : Compacts Y →o Set M) (y : Y) (hZ : (Z {y}).Subsingleton) {i : ℤ} (hi : i ≠ 0) :
    ((relativeConeKPresheafOf R N Z (n + 1)).obj (op {y})).ExactAt i := by
  rw [relativeConeKPresheafOf_obj]
  refine CochainComplex.exactAt_mappingCone _ rfl ?_ ?_
  · refine (localChainComplex_extend_exactAt_iff R _ _ _).2 fun k hk ↦ ?_
    rw [unop_op]
    obtain h | ⟨x, h⟩ := hZ.eq_empty_or_singleton
    · exact h ▸ isZero_localHomology_empty R k
    · rw [h]
      exact isZero_localHomology_singleton_of_mem_source_halfSpace (n := n + 1) R
        (chartAt _ x) (euclideanHalfSpaceFunctional_ne_zero (n + 1)) (by simp)
        (mem_chart_source _ _) (by omega)
  · refine (localChainComplex_extend_exactAt_iff R _ _ _).2 fun k hk ↦ ?_
    rw [unop_op, relativeConeSupportOf_apply]
    obtain h | ⟨x, h⟩ := (hZ.preimage Subtype.val_injective).eq_empty_or_singleton
    · exact h ▸ isZero_localHomology_empty R k
    · exact h ▸ hN.isZero_localHomology_singleton R x (by omega)

attribute [local instance] chartedSpaceHalfSpace in
/-- **The stalks of a relative cone K-presheaf are acyclic away from `int M ∪ int N`.** Let `M`
be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and `Z` a
monotone map from the compact subsets of a space `Y` to the subsets of `M`. Let `x` be a point of
`M` that lies neither in the interior of `M` nor in the image of the interior of `N` in `∂M`, and
`y` a point of `Y` with `Z {y} ⊆ {x}`. Then the stalk of `relativeConeKPresheafOf R N Z (n + 1)`
at `y`, the mapping cone of `C_(n + 1 - •)(N, N ∖ Z {y}) ⟶ C_(n + 1 - •)(M, M ∖ Z {y})`, is exact
in every degree: both complexes are acyclic, since `x` is a boundary point of `M` and is not
interior to `N` in `∂M`. -/
theorem exactAt_relativeConeKPresheafOf_obj_singleton_of_notMem (hN : IsTameBoundarySubset n N)
    (Z : Compacts Y →o Set M) (y : Y) {x : M} (hZ : Z {y} ⊆ {x})
    (hx : x ∉ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) (i : ℤ) :
    ((relativeConeKPresheafOf R N Z (n + 1)).obj (op {y})).ExactAt i := by
  have hxb : x ∈ (𝓡∂ (n + 1)).boundary M := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h ↦ hx (ModelWithCorners.mem_interiorUnionInteriorOpens_iff.2 (Or.inl h))
  have hxN : (⟨x, hxb⟩ : (𝓡∂ (n + 1)).boundary M) ∉ interior ((↑) ⁻¹' N) :=
    fun h ↦ hx (ModelWithCorners.mem_interiorUnionInteriorOpens_iff.2 (Or.inr ⟨_, h, rfl⟩))
  rw [relativeConeKPresheafOf_obj]
  refine CochainComplex.exactAt_mappingCone _ rfl ?_ ?_
  · refine (localChainComplex_extend_exactAt_iff R _ _ _).2 fun k _ ↦ ?_
    rw [unop_op]
    obtain h | h := subset_singleton_iff_eq.1 hZ
    · exact h ▸ isZero_localHomology_empty R k
    · exact h ▸ isZero_localHomology_singleton_of_mem_boundary R hxb k
  · refine (localChainComplex_extend_exactAt_iff R _ _ _).2 fun k _ ↦ ?_
    rw [unop_op, relativeConeSupportOf_apply]
    obtain h | ⟨x', h⟩ := ((subsingleton_singleton.anti hZ).preimage
      Subtype.val_injective).eq_empty_or_singleton
    · exact h ▸ isZero_localHomology_empty R k
    · have hx' : (x' : M) = x := hZ (show x' ∈ ((↑) : N → M) ⁻¹' Z {y} from h ▸ rfl)
      subst hx'
      exact h ▸ hN.isZero_localHomology_singleton_of_notMem_interior R x' hxN k

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

/-- **Purity of relative cone K-presheaves.** Let `M` be a Hausdorff `(n + 1)`-manifold with
boundary, `N` a tame boundary subset of `M`, and `Z` a monotone map from the compact subsets of a
Hausdorff space `Y` to the closed subsets of `M` that sends every point of `Y` to a set with at
most one point. With coefficients in a module, `relativeConeKPresheafOf S N Z (n + 1)` is pure
(`TopCat.KPresheaf.IsPure`) as soon as it is a homotopy K-sheaf. The cohomology is bounded below
uniformly, as in Tau Ceti's `TauCeti.ImplicitAtlas.locallyBoundedBelow_partialVirtualComplex`. -/
theorem isPure_relativeConeKPresheafOf [T2Space Y] (hN : IsTameBoundarySubset n N)
    {Z : Compacts Y →o Set M} (hφ : (relativeConeKPresheafOf S N Z (n + 1)).IsHomotopyKSheaf)
    (hZ : ∀ y : Y, (Z {y}).Subsingleton) (hZc : ∀ K, IsClosed (Z K)) :
    (relativeConeKPresheafOf S N Z (n + 1)).IsPure where
  toIsHomotopyKSheaf := hφ
  exactAt_singleton y _ hi := exactAt_relativeConeKPresheafOf_obj_singleton S hN Z y (hZ y) hi
  locallyBoundedBelow := TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor _
    (TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -1,
      fun K _ _ hi ↦ hN.exactAt_localChainKPresheaf_obj_of_isClosed S _ (op K)
        ((hZc K).preimage continuous_subtypeVal) (by omega)⟩)
    (TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -1,
      fun K _ _ hi ↦ exactAt_localChainKPresheaf_obj_of_isClosed S Z (op K) (hZc K) hi⟩)

/-- **The relative cone K-presheaf on `M` is pure.** Let `M` be a Hausdorff `(n + 1)`-manifold
with boundary and `N` a tame boundary subset of `M`. With coefficients in a module `S`, the
K-presheaf `relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)` on `M`, whose
value on a compact `K ⊆ M` is the mapping cone of `C_(n + 1 - •)(N, N ∖ K) ⟶
C_(n + 1 - •)(M, M ∖ K)`, is pure in the sense of Definition A.5.1 of [Pardon2016]
(`TopCat.KPresheaf.IsPure`). So its cohomology in degree `0` is a K-sheaf
(`TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`). -/
theorem isPure_relativeConeKPresheafOf_coeOrderHom (hN : IsTameBoundarySubset n N) :
    (relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).IsPure :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  isPure_relativeConeKPresheafOf S hN (isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom S N _)
    (fun _ ↦ by simp) fun K ↦ K.isCompact.isClosed

end SupportMap

/-! ### The sheaf of the cohomology in degree `0` of the relative cone on `M` -/

section Sheaf

open scoped Manifold

variable {N} {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {Λ : Type w}
  [Ring Λ] (S : ModuleCat.{w} Λ)

/-- The K-sheaf on a Hausdorff `(n + 1)`-manifold with boundary `M` of the cohomology in degree `0`
of the relative cone on `M`, for a tame boundary subset `N` and coefficients in a module `S`: on a
compact `K ⊆ M`, the cohomology in degree `0` of the mapping cone of
`C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)`. It is a K-sheaf because the cone is pure
(`TopCat.KPresheaf.IsPure.homologyZeroKSheaf`). -/
def relativeConeHomologyZeroKSheaf (hN : IsTameBoundarySubset n N) :
    TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of M) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroKSheaf

/-- `relativeConeHomologyZeroKSheaf S hN` is the K-sheaf
`TopCat.KPresheaf.IsPure.homologyZeroKSheaf` of the pure relative cone on `M`. -/
lemma relativeConeHomologyZeroKSheaf_def (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroKSheaf S hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroKSheaf :=
  (rfl)

@[simp]
lemma relativeConeHomologyZeroKSheaf_obj (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroKSheaf S hN).obj =
      relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
        homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0 :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroKSheaf_obj

/-- A restriction map of `relativeConeHomologyZeroKSheaf S hN` is an isomorphism exactly when the
map in cohomology in degree `0` of the corresponding restriction map of the relative cone is. -/
lemma isIso_relativeConeHomologyZeroKSheaf_obj_map_iff (hN : IsTameBoundarySubset n N)
    {K L : (Compacts M)ᵒᵖ} (f : K ⟶ L) :
    IsIso ((relativeConeHomologyZeroKSheaf S hN).obj.map f) ↔
      IsIso (homologyMap ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M))
        (n + 1)).map f) 0) := by
  rw [Functor.congr_hom (relativeConeHomologyZeroKSheaf_obj S hN) f, Functor.comp_map,
    HomologicalComplex.homologyFunctor_map, isIso_comp_left_iff, isIso_comp_right_iff]

/-- The sheaf on a Hausdorff `(n + 1)`-manifold with boundary `M` that corresponds, under the
equivalence of sheaves and K-sheaves, to the K-sheaf `relativeConeHomologyZeroKSheaf S hN` of the
cohomology in degree `0` of the relative cone on `M`. -/
def relativeConeHomologyZeroSheaf (hN : IsTameBoundarySubset n N) :
    TopCat.Sheaf (ModuleCat.{w} Λ) (TopCat.of M) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroSheaf

/-- `relativeConeHomologyZeroSheaf S hN` is the sheaf `TopCat.KPresheaf.IsPure.homologyZeroSheaf`
of the pure relative cone on `M`. -/
lemma relativeConeHomologyZeroSheaf_def (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheaf S hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroSheaf :=
  (rfl)

/-- The stalk at `x` of `relativeConeHomologyZeroSheaf S hN` is the cohomology in degree `0` of
the mapping cone of `C_(n + 1 - •)(N, N ∖ {x}) ⟶ C_(n + 1 - •)(M, M ∖ {x})`. -/
def relativeConeHomologyZeroSheafStalkIso (hN : IsTameBoundarySubset n N) (x : M) :
    (relativeConeHomologyZeroSheaf S hN).presheaf.stalk x ≅
      ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).obj
        (op {x})).homology 0 :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroSheafStalkIso x

/-- The presheaf underlying `relativeConeHomologyZeroSheaf S hN` is the presheaf of the K-sheaf
`relativeConeHomologyZeroKSheaf S hN`. -/
lemma relativeConeHomologyZeroSheaf_presheaf (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroSheaf S hN).presheaf =
      (relativeConeHomologyZeroKSheaf S hN).obj.toPresheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroSheaf_presheaf

/-- The sheaf `relativeConeHomologyZeroSheaf S hN` is the sheaf, under the equivalence of sheaves
and K-sheaves, of the K-sheaf `relativeConeHomologyZeroKSheaf S hN`. -/
lemma relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj
    (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheaf S hN =
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M)).inverse.obj
        (relativeConeHomologyZeroKSheaf S hN) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  exact (relativeConeHomologyZeroSheaf_def _ hN).trans <|
    (isPure_relativeConeKPresheafOf_coeOrderHom _ hN).homologyZeroSheaf_def.trans <|
      congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
        (relativeConeHomologyZeroKSheaf_def _ hN).symm

/-- `relativeConeHomologyZeroSheafStalkIso` sends the germ at `x` of a section over `U` to its
component on `{x}`, in the cohomology in degree `0` of the cone on `{x}`. -/
@[reassoc (attr := simp)]
lemma germ_relativeConeHomologyZeroSheafStalkIso_hom (hN : IsTameBoundarySubset n N) (x : M)
    (U : Opens M) (hx : x ∈ U) :
    (relativeConeHomologyZeroSheaf S hN).presheaf.germ U x hx ≫
        (relativeConeHomologyZeroSheafStalkIso S hN x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (op U)) (relativeConeHomologyZeroSheaf_presheaf S hN)) ≫
        (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict U {x} (singleton_subset_iff.2 hx) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x})) (relativeConeHomologyZeroKSheaf_obj S hN)) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (isPure_relativeConeKPresheafOf_coeOrderHom S hN).germ_homologyZeroSheafStalkIso_hom x U hx

/-- **The stalks of the cohomology sheaf of the relative cone vanish away from `int M ∪ int N`.**
For a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N` and coefficients
in a module, the stalk of `relativeConeHomologyZeroSheaf S hN` is zero at every point that lies
neither in the interior of `M` nor in the image of the interior of `N` in `∂M`. -/
theorem isZero_stalk_relativeConeHomologyZeroSheaf (hN : IsTameBoundarySubset n N) {x : M}
    (hx : x ∉ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) :
    IsZero ((relativeConeHomologyZeroSheaf S hN).presheaf.stalk x) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  rw [relativeConeHomologyZeroSheaf_def]
  exact (isPure_relativeConeKPresheafOf_coeOrderHom S hN).isZero_stalk_homologyZeroSheaf_of_exactAt
    (exactAt_relativeConeKPresheafOf_obj_singleton_of_notMem S hN
      (Compacts.coeOrderHom (TopCat.of M)) x (Compacts.coeOrderHom_singleton x).subset hx 0)

end Sheaf

/-! ### Stalks and purity of the relative cone K-presheaf on `OnePoint X` -/

section Pure

open scoped Manifold

variable {X N}

/-- At a point `x` of `X` that lies in `N`, the subset `N ∩ K ∩ X` of `N` for the singleton
`{x}` of `OnePoint X` is the point `x` of `N`. -/
lemma relativeConeSupportOf_singleton_coe_of_mem {x : X} (hx : (x : M) ∈ N) :
    relativeConeSupportOf N (Y := TopCat.of (OnePoint X)) (onePointPreimage X)
      {(x : OnePoint X)} = {⟨x, hx⟩} := by
  ext
  rw [relativeConeSupportOf_apply]
  simp [Subtype.ext_iff]

/-- At a point `x` of `X` outside `N`, the subset `N ∩ K ∩ X` of `N` for the singleton `{x}`
of `OnePoint X` is empty. -/
lemma relativeConeSupportOf_singleton_coe_of_notMem {x : X} (hx : (x : M) ∉ N) :
    relativeConeSupportOf N (Y := TopCat.of (OnePoint X)) (onePointPreimage X)
      {(x : OnePoint X)} = ∅ :=
  relativeConeSupportOf_eq_empty_iff.2 <| by
    rw [onePointPreimage_singleton_coe]
    exact disjoint_singleton_right.2 hx

variable {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- **The stalks of the relative cone K-presheaf are concentrated in degree `0`.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `X ⊆ M` and `N` a tame boundary subset of `M`. At
every point `x` of `OnePoint X`, the stalk `(relativeConeKPresheaf R X N (n + 1)).obj {x}`, the
mapping cone of `C_(n + 1 - •)(N, N ∖ {x}) ⟶ C_(n + 1 - •)(M, M ∖ {x})`, is exact in every
degree `i ≠ 0`. -/
theorem exactAt_relativeConeKPresheaf_obj_singleton (hN : IsTameBoundarySubset n N)
    (x : OnePoint X) {i : ℤ} (hi : i ≠ 0) :
    ((relativeConeKPresheaf R X N (n + 1)).obj (op {x})).ExactAt i := by
  rw [relativeConeKPresheaf_def]
  exact exactAt_relativeConeKPresheafOf_obj_singleton (Y := TopCat.of (OnePoint X)) R hN
    (onePointPreimage X) x (subsingleton_onePointPreimage_singleton x) hi

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

/-- **The relative cone K-presheaf is pure.** Let `M` be a Hausdorff `(n + 1)`-manifold with
boundary, `X ⊆ M` closed and `N` a tame boundary subset of `M`. With coefficients in a
module `S`, the relative cone K-presheaf `relativeConeKPresheaf S X N (n + 1)` on `OnePoint X`
is pure in the sense of Definition A.5.1 of [Pardon2016] (`TopCat.KPresheaf.IsPure`): it is a
homotopy K-sheaf, its stalks are exact outside degree `0`, and its cohomology is locally bounded
below.

So the cohomology of a stalk is concentrated in degree `0`. At a point `x` of `X` the stalk is the
mapping cone of `C_(n + 1 - •)(N, N ∖ {x}) ⟶ C_(n + 1 - •)(M, M ∖ {x})`, whose cohomology in
degree `0` is `S` when `x` lies in the interior of `M` or in the interior of `N` in `∂M`, and zero
otherwise; this statement does not say what it is. -/
theorem isPure_relativeConeKPresheaf (hX : IsClosed X) (hN : IsTameBoundarySubset n N) :
    -- `X` is weakly locally compact, being closed in the locally compact `M`; this gives the
    -- Hausdorff instance on `OnePoint X` that `IsPure` needs
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    (relativeConeKPresheaf S X N (n + 1)).IsPure := by
  intro _ _
  have hφ := isHomotopyKSheaf_relativeConeKPresheaf S N (n + 1) hX
  rw [relativeConeKPresheaf_def] at hφ ⊢
  exact isPure_relativeConeKPresheafOf S hN hφ subsingleton_onePointPreimage_singleton
    (isClosed_onePointPreimage hX)

end Pure

/-! ### The cones on `M` and on `OnePoint X`, pulled back to `X` -/

section Pullback

variable {X N} {Y Y' : TopCat.{w}}

/-- Restricted along `K ↦ f K`, the inclusion morphism along `Z` is the one along `K ↦ Z (f K)`.
Its two sides have the same type because the restricted K-presheaves of relative chains are those
along the composite support maps, which `TauCeti.pullback_obj_localChainKPresheaf` states. It is
private because that holds only where the body of `relativeConeSupportOf` is visible. -/
private lemma whiskerLeft_relativeConeInclusion (Z : Compacts Y →o Set M) (f : Y' ⟶ Y) :
    Functor.whiskerLeft (Compacts.map_mono f f.hom.continuous).functor.op
      (relativeConeInclusion R N Z p) =
        relativeConeInclusion R N
          (Z.comp ⟨Compacts.map f f.hom.continuous, Compacts.map_mono _ _⟩) p := by
  ext K : 2
  simp only [Functor.whiskerLeft_app, relativeConeInclusion_app]
  -- The two sides differ only in the proofs of the inclusions of supports.
  rfl

/-- The pullback of the relative cone K-presheaf along a support map `Z` on `Y` by a continuous
map `f : Y' ⟶ Y` (Tau Ceti's `TopCat.KPresheaf.pullback`) is the relative cone K-presheaf along
the support map `K ↦ Z (f K)` on `Y'`. -/
lemma pullback_obj_relativeConeKPresheafOf (Z : Compacts Y →o Set M) (f : Y' ⟶ Y) :
    (TopCat.KPresheaf.pullback f).obj (relativeConeKPresheafOf R N Z p) =
      relativeConeKPresheafOf R N
        (Z.comp ⟨Compacts.map f f.hom.continuous, Compacts.map_mono _ _⟩) p := by
  rw [relativeConeKPresheafOf_def, relativeConeKPresheafOf_def, TopCat.KPresheaf.pullback,
    Functor.whiskeringLeft_obj_obj, NatTrans.comp_mappingConeFunctor]
  exact congrArg NatTrans.mappingConeFunctor (whiskerLeft_relativeConeInclusion R p Z f)

/-- The inclusion of the term of `M` in the relative cone along `K ↦ Z (f K)`, read in the
pullback by `f` of the relative cone along `Z` (`pullback_obj_relativeConeKPresheafOf`), is the
pullback by `f` of the inclusion of the term of `M` in the relative cone along `Z`. -/
lemma mappingConeInr_comp_eqToHom_pullback_obj_relativeConeKPresheafOf
    (Z : Compacts Y →o Set M) (f : Y' ⟶ Y) :
    NatTrans.mappingConeInr (relativeConeInclusion R N
        (Z.comp ⟨Compacts.map f f.hom.continuous, Compacts.map_mono _ _⟩) p) ≫
      eqToHom (pullback_obj_relativeConeKPresheafOf (R := R) (N := N) (p := p) Z f).symm =
    (TopCat.KPresheaf.pullback f).map
      (NatTrans.mappingConeInr (relativeConeInclusion R N Z p)) := by
  -- The pullback of a morphism is its whiskering by `K ↦ f K`
  -- (`TopCat.KPresheaf.pullback_map_app`).
  rw [show (TopCat.KPresheaf.pullback f).map
      (NatTrans.mappingConeInr (relativeConeInclusion R N Z p)) =
      Functor.whiskerLeft (Compacts.map_mono f f.hom.continuous).functor.op
        (NatTrans.mappingConeInr (relativeConeInclusion R N Z p)) from rfl,
    NatTrans.whiskerLeft_mappingConeInr]
  exact NatTrans.mappingConeInr_comp_eqToHom (whiskerLeft_relativeConeInclusion R p Z f) _

variable (X N)

/-- The relative cone K-presheaf on `M` (along `Compacts.coeOrderHom`), pulled back along the
inclusion `X → M`, equals the relative cone K-presheaf `relativeConeKPresheaf R X N p` on
`OnePoint X`, pulled back along `X → OnePoint X`, for any `X ⊆ M`: on a compact `K ⊆ X`, both are
the mapping cone of `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)`, with `K` seen in `M`. -/
theorem pullback_obj_relativeConeKPresheafOf_coeOrderHom :
    (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p) =
      (TopCat.KPresheaf.pullback (OnePoint.coeHom X)).obj
        (relativeConeKPresheaf R X N p) := by
  rw [relativeConeKPresheaf_def, pullback_obj_relativeConeKPresheafOf,
    pullback_obj_relativeConeKPresheafOf,
    coeOrderHom_comp_map_subtypeVal_eq_onePointPreimage_comp_map_coe]

/-- The isomorphism of K-presheaves on `X ⊆ M` between the pullback of the relative cone
K-presheaf on `M` along the inclusion `X → M` and the pullback of
`relativeConeKPresheaf R X N p` along `X → OnePoint X`, natural in the compact subsets of `X`.
It is `eqToIso` of their equality `pullback_obj_relativeConeKPresheafOf_coeOrderHom`, so each of
its components is an `eqToHom` (`relativeConeKPresheafPullbackIso_hom_app`,
`relativeConeKPresheafPullbackIso_inv_app`). -/
def relativeConeKPresheafPullbackIso :
    (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p) ≅
      (TopCat.KPresheaf.pullback (OnePoint.coeHom X)).obj
        (relativeConeKPresheaf R X N p) :=
  eqToIso (pullback_obj_relativeConeKPresheafOf_coeOrderHom R X N p)

lemma relativeConeKPresheafPullbackIso_def :
    relativeConeKPresheafPullbackIso R X N p =
      eqToIso (pullback_obj_relativeConeKPresheafOf_coeOrderHom R X N p) :=
  (rfl)

/-- The component at `K` of `relativeConeKPresheafPullbackIso` is the `eqToHom` of the equality
of the values at `K` of the two pullbacks. -/
@[simp]
lemma relativeConeKPresheafPullbackIso_hom_app (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (relativeConeKPresheafPullbackIso R X N p).hom.app K =
      eqToHom (Functor.congr_obj (pullback_obj_relativeConeKPresheafOf_coeOrderHom R X N p) K) := by
  rw [relativeConeKPresheafPullbackIso_def, eqToIso.hom, eqToHom_app]

/-- The component at `K` of the inverse of `relativeConeKPresheafPullbackIso` is the `eqToHom`
of the equality of the values at `K` of the two pullbacks, read from right to left. -/
@[simp]
lemma relativeConeKPresheafPullbackIso_inv_app (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (relativeConeKPresheafPullbackIso R X N p).inv.app K =
      eqToHom (Functor.congr_obj
        (pullback_obj_relativeConeKPresheafOf_coeOrderHom R X N p).symm K) := by
  rw [relativeConeKPresheafPullbackIso_def, eqToIso.inv, eqToHom_app]

end Pullback

/-! ### The cone with `N = ∅`

With `N = ∅`, the support `K ∩ X` of the whole of `OnePoint X` is disjoint from `N`, so the
global sections of the relative cone compute the local homology of `M` along `X`
(`relativeConeKPresheafOfHomologyIsoOfDisjoint`). -/

section Empty

variable {X}

/-- **The global sections of the relative cone with `N = ∅` compute local homology.** For
`X ⊆ M`, `p : ℤ` and `m : ℕ` with `p - m = i`, the cohomology in degree `i` of the global
sections of `relativeConeKPresheaf R X ∅ p` on `OnePoint X` is the local homology
`Hₘ(M, M ∖ X)`. -/
def relativeConeKPresheafEmptyHomologyIso (m : ℕ) {i : ℤ} (hi : p - m = i) :
    ((relativeConeKPresheaf R X ∅ p).obj (op ⊤)).homology i ≅ localHomology R X m :=
  eqToIso (by rw [relativeConeKPresheaf_def]) ≪≫
    relativeConeKPresheafOfHomologyIsoOfDisjoint R p (Y := TopCat.of (OnePoint X))
        (Z := onePointPreimage X) (L := ⊤) (empty_disjoint _) m hi ≪≫
    eqToIso (by rw [onePointPreimage_top])

lemma relativeConeKPresheafEmptyHomologyIso_def (m : ℕ) {i : ℤ} (hi : p - m = i) :
    relativeConeKPresheafEmptyHomologyIso R p m hi (X := X) =
      eqToIso (by rw [relativeConeKPresheaf_def]) ≪≫
        relativeConeKPresheafOfHomologyIsoOfDisjoint R p (Y := TopCat.of (OnePoint X))
          (Z := onePointPreimage X) (L := ⊤) (empty_disjoint _) m hi ≪≫
        eqToIso (by rw [onePointPreimage_top]) :=
  (rfl)

/-- With `N = ∅`, the global sections of the relative cone K-presheaf
`relativeConeKPresheaf R X ∅ p` on `OnePoint X` are exact in every degree `i > p`, where the
chains `C_(p - •)(M, M ∖ X)` vanish. -/
theorem exactAt_relativeConeKPresheaf_empty_obj_top {i : ℤ} (hi : p < i) :
    ((relativeConeKPresheaf R X ∅ p).obj (op ⊤)).ExactAt i := by
  rw [relativeConeKPresheaf_def]
  exact exactAt_relativeConeKPresheafOf_obj_of_disjoint R p (empty_disjoint _) hi

end Empty

end SymplecticGeometry

end
