/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Interior.Union
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.TameBoundarySubset
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary.Map
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import SymplecticGeometry.LinearAlgebra.Dual.Finrank
public import SymplecticGeometry.Topology.Sheaves.Stalks.Basic
public import SymplecticGeometry.Topology.Sheaves.Abelian
public import SymplecticGeometry.Topology.Category.TopTriple
import Mathlib.Topology.Sheaves.Stalks
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Chart

/-!
# The orientation sheaf as the cohomology sheaf of the relative cone at `N = ∂M`

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, charted on `EuclideanHalfSpace (n + 1)`,
`k` a ring, and `I : ModelWithCorners ℝ E H` a model with `[ChartedSpace H M]`,
`finrank ℝ E = n + 1` and `I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M`. Such a model is
`𝓡∂ (n + 1)` itself, or the half-space model `f.halfSpaceModelWithCorners hf` of a space charted
on `{x | 0 ≤ f x}`, read in `EuclideanHalfSpace (n + 1)` through
`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`
(`ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace`).

Take for `N` the whole boundary `(𝓡∂ (n + 1)).boundary M`, a tame boundary subset
(`SymplecticGeometry.isTameBoundarySubset_boundary`), and write `𝒢` for the sheaf
`relativeConeHomologyZeroSheaf (ModuleCat.of k k)` of the cohomology in degree `0` of the cone of
`C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)`. The comparison map
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf : 𝒢 ⟶ orientationSheaf k M I`
is an isomorphism on the stalks at the points of the interior `M°` and of the interior of `N` in
`∂M` (`SymplecticGeometry.isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf`).
For `N = ∂M` these points are all of `M`
(`ModelWithCorners.interiorUnionInteriorOpens_boundary`), so the comparison map is an isomorphism
of sheaves (Mathlib's `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`), and its inverse is
`SymplecticGeometry.orientationSheafRelativeConeIso : orientationSheaf k M I ≅ 𝒢`.

Its inverse restricts on `M°` to `SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso`
(`SymplecticGeometry.sheafRestrict_map_orientationSheafRelativeConeIso_inv`), and its stalk maps
are the inverses of those of the comparison map
(`SymplecticGeometry.stalkFunctor_map_orientationSheafRelativeConeIso_hom`).

For `M` charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on `E`, with the
half-space model `I = f.halfSpaceModelWithCorners hf` and the boundary `∂M = I.boundary M`
charted on `ker f` (`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`), this isomorphism,
followed by the boundary map `SymplecticGeometry.relativeConeHomologyZeroSheafBoundaryMap` of the
relative cone, gives the boundary map of orientation sheaves
`SymplecticGeometry.orientationSheafBoundaryMap : orientationSheaf k M I ⟶ i_* 𝔬_∂M`, `i` the
inclusion of `∂M`. The two readings of the boundary, for `𝓡∂ (n + 1)` and for `I`, are the same
set (`ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace`). At a boundary point it is
an isomorphism on stalks
(`SymplecticGeometry.isIso_stalkFunctor_map_orientationSheafBoundaryMap`).

It is the last map of the short exact sequence of orientation sheaves
`0 ⟶ 𝔬_rel ⟶ 𝔬_M ⟶ i_* 𝔬_∂M ⟶ 0`, `SymplecticGeometry.orientationSheaf_shortExact`, whose first
map is `SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf`, the identification of
the relative orientation sheaf with `j_! j^* 𝔬_M` followed by the counit of extension by zero
along the inclusion `j` of the interior. The composite of the two maps is zero
(`orientationRelBoundarySheafToOrientationSheaf_comp_orientationSheafBoundaryMap`)
and the sequence is checked to be short exact on stalks
(`TopCat.Sheaf.shortExact_iff_stalkFunctor_map_shortExact`): at an interior point the first map
is an isomorphism and the stalk of `i_* 𝔬_∂M` vanishes, the boundary being closed; at a boundary
point the stalk of `𝔬_rel` vanishes (`SymplecticGeometry.isZero_stalk_orientationRelBoundarySheaf`)
and the second map is an isomorphism.

Transposed by the adjunction between the inverse image `i^*` (Mathlib's `TopCat.Sheaf.pullback`)
and the pushforward `i_*`, the boundary map becomes a morphism `i^* 𝔬_M ⟶ 𝔬_∂M` of sheaves on
`∂M`. On the stalk at `z ∈ ∂M` it is the stalk map of `orientationSheafBoundaryMap` at `z`
(`TopCat.Sheaf.stalkFunctor_map_homEquiv_symm`), so it is an isomorphism of sheaves,
`SymplecticGeometry.orientationSheafBoundaryIso`, built by
`TopCat.Sheaf.pullbackIsoOfIsIsoStalkFunctorMap`. With the stalks of an inverse image
(`TopCat.Sheaf.stalkPullbackIso`) it gives the isomorphism of the stalk of `𝔬_M` at a boundary
point `z` with the stalk of `𝔬_∂M` at `z`, `SymplecticGeometry.orientationSheafStalkIso`,
whose forward map is the stalk map of `orientationSheafBoundaryMap`
(`SymplecticGeometry.orientationSheafStalkIso_hom`).
How the boundary map and `orientationSheafStalkIso` behave under open embeddings and
homeomorphisms is the subject of `Boundary/LocalHomeomorph.lean`.

Over a nontrivial ring `k`, the stalks of the orientation sheaf are nontrivial at every point of a
space charted on `HalfSpaceOrSelf N`, `N = 0` included
(`SymplecticGeometry.nontrivial_stalk_orientationSheaf_halfSpaceOrSelf`): at an interior point
through `orientationSheafInteriorStalkIso`, at a boundary point through `orientationSheafStalkIso`
and `orientationSheafStalkLocalHomologyIso` on `∂M`, after which a chart identifies the local
homology with `k` (`TauCeti.nontrivial_localHomology_singleton`).

At a point `x` of the interior, read in `H_(n+1)(M, M ∖ x)` through
`SymplecticGeometry.relativeConeHomologyZeroIsoOfNotMem`, the germ of the image of a section
under `SymplecticGeometry.orientationSheafRelativeConeIso` is the germ of the section in
`H_(n+1)(M°, M° ∖ x)` followed by the map that the inclusion `M° → M` induces
(`SymplecticGeometry.orientationSheafRelativeConeIso_hom_app_comp_germ`). This is the same
statement for the comparison map, its inverse, which holds for any tame `N`
(`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ`).

At a boundary point `z`, the germ of the image of a section under `orientationSheafBoundaryMap`
is computed from a collar `c` of a neighbourhood `D` of `z` in `∂M`
(`SymplecticGeometry.orientationSheafBoundaryMap_germ`): it is the germ of the section at the
interior point `p = c (z, 1 / 2)`, in `H_(n+1)(M, M ∖ p)`, sent to `H_n(∂M, ∂M ∖ z)` by the
inverse of the collar suspension `TauCeti.IsCollar.localHomologyCollarSuspensionIso` of
`Boundary/Triple.lean`. The proof combines the germ lemma of the relative cone along the collar
(`relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton_collarSegment`)
with `SymplecticGeometry.orientationSheafRelativeConeIso_hom_app_comp_germ` at `p`. It is not
stated through Tau Ceti's collar suspension `TauCeti.IsCollar.localHomologySuccIso`, whose
construction Tau Ceti does not expose.

Pardon [Pardon2016, Definition A.6.2] defines the boundary map through the connecting map of the
pair `(M, ∂M)`, on a compact `K` the connecting map of the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)`.
The two agree on germs
(`SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`): for a
triple `(M, P, Q)` that meets a neighbourhood of `z ∈ ∂M` only in `∂M`, and `Q` there only in
`∂M ∖ {z}`, a section whose germs at the interior points outside `P` come from a class
`α ∈ H_(n+1)(M, P)` is sent to a section whose germ at `z` is the image of any class of
`H_n(∂M, B')` that the inclusion sends to the connecting image of `α` in `H_n(P, Q)`. The proof
takes a local collar of `∂M` at `z` inside that neighbourhood
(`SymplecticGeometry.exists_isCollar_boundary_of_mem_nhds`, from Tau Ceti's
`OpenPartialHomeomorph.exists_isCollar_of_mem_nhds`), and compares the connecting map of
`(M, P, Q)` with that of the segment triple of the collar
(`TauCeti.TopTriple.singularHomologyδOfSubset_naturality`),
through which `orientationSheafBoundaryMap_germ` computes the germ.

## Main results

* `SymplecticGeometry.isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary`: at
  `N = ∂M`, the comparison map is an isomorphism.
* `SymplecticGeometry.orientationSheafRelativeConeIso`: the orientation sheaf of `M` is the
  cohomology sheaf of the relative cone at `N = ∂M`.
* `SymplecticGeometry.orientationSheafRelativeConeIso_hom_app_comp_germ`: its germs at points of
  the interior, read in `H_(n+1)(M, M ∖ x)`.
* `SymplecticGeometry.orientationSheafBoundaryMap`: the boundary map from the orientation sheaf
  of `M` to the pushforward of that of `∂M`.
* `SymplecticGeometry.orientationSheafBoundaryMap_germ`: its germs at boundary points, through
  a collar.
* `orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom`: the
  same germs, read in the local homology of `∂M`.
* `SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`: its germs
  at boundary points through the connecting map of a triple, as Pardon defines the map.
* `SymplecticGeometry.orientationSheafBoundaryIso`: the inverse image of the orientation sheaf
  of `M` on `∂M` is the orientation sheaf of `∂M`.
* `SymplecticGeometry.orientationSheafStalkIso`: the stalk of the orientation sheaf of `M` at a
  boundary point is that of the orientation sheaf of `∂M`, and
  `SymplecticGeometry.germ_orientationSheafStalkIso_hom`: it sends germs as
  `orientationSheafBoundaryMap` does.
* `germ_orientationSheafStalkIso_hom_comp_orientationSheafStalkLocalHomologyIso_hom`:
  `orientationSheafStalkIso` read in the local homology of `∂M`, through a collar.
* `SymplecticGeometry.orientationSheaf_shortExact`: the short exact sequence
  `0 ⟶ 𝔬_rel ⟶ 𝔬_M ⟶ i_* 𝔬_∂M ⟶ 0` of orientation sheaves.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local homology of
  a manifold with coefficients in a ring, for the nontriviality of the stalks).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.6: Definition A.6.2 and Lemma A.6.4
  (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set TauCeti
open scoped Manifold Topology

universe w

namespace SymplecticGeometry

section EuclideanHalfSpace

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (k : Type w) [Ring k]

/-- **At `N = ∂M`, the comparison map is an isomorphism.** For a Hausdorff `(n + 1)`-manifold with
boundary `M`, a ring `k` and a model `I` on a space of dimension `n + 1` that gives `M` the
interior of `𝓡∂ (n + 1)`, the comparison map `relativeConeHomologyZeroSheafToOrientationSheaf`
from the cohomology sheaf of the relative cone at `N = ∂M` to `orientationSheaf k M I` is an
isomorphism of sheaves. -/
theorem isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    IsIso (relativeConeHomologyZeroSheafToOrientationSheaf k hE
      ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
      (isTameBoundarySubset_boundary (n := n) M)) := by
  have (x : M) := isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE hI
    (isTameBoundarySubset_boundary (n := n) M)
    (x := x) (by rw [ModelWithCorners.interiorUnionInteriorOpens_boundary]; trivial)
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

/-- **The orientation sheaf is the cohomology sheaf of the relative cone at `N = ∂M`.** For a
Hausdorff `(n + 1)`-manifold with boundary `M`, a ring `k` and a model `I` on a space of
dimension `n + 1` that gives `M` the interior of `𝓡∂ (n + 1)`, the orientation sheaf
`orientationSheaf k M I` is isomorphic to `relativeConeHomologyZeroSheaf (ModuleCat.of k k)` for
the tame boundary subset `N = ∂M`. The isomorphism is the inverse of the comparison map
`relativeConeHomologyZeroSheafToOrientationSheaf`
(`isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary`). -/
def orientationSheafRelativeConeIso (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    orientationSheaf k M I ≅
      relativeConeHomologyZeroSheaf (ModuleCat.of k k) (isTameBoundarySubset_boundary (n := n) M) :=
  haveI := isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary k hE hI
  (asIso (relativeConeHomologyZeroSheafToOrientationSheaf k hE
    ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
    (isTameBoundarySubset_boundary (n := n) M))).symm

/-- The inverse of `orientationSheafRelativeConeIso` is the comparison map
`relativeConeHomologyZeroSheafToOrientationSheaf` at `N = ∂M`. -/
@[simp]
lemma orientationSheafRelativeConeIso_inv (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    (orientationSheafRelativeConeIso k hE hI).inv =
      relativeConeHomologyZeroSheafToOrientationSheaf k hE
        ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
        (isTameBoundarySubset_boundary (n := n) M) :=
  (rfl)

/-- **On the interior, `orientationSheafRelativeConeIso` is the isomorphism on `M°`.** The
restriction to the interior `I.interior M` of the inverse of
`orientationSheafRelativeConeIso` is `relativeConeHomologyZeroSheafRestrictIso`. -/
theorem sheafRestrict_map_orientationSheafRelativeConeIso_inv (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
        (orientationSheafRelativeConeIso k hE hI).inv =
      (relativeConeHomologyZeroSheafRestrictIso k hE
        ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
        (isTameBoundarySubset_boundary (n := n) M)).hom := by
  rw [orientationSheafRelativeConeIso_inv]
  exact sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE _ _

/-- **The stalk maps of `orientationSheafRelativeConeIso`.** At every point `x` of `M`, the map on
stalks of `orientationSheafRelativeConeIso` is the inverse of that of the comparison map
`relativeConeHomologyZeroSheafToOrientationSheaf`, which is an isomorphism at `x`
(`isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf`). -/
theorem stalkFunctor_map_orientationSheafRelativeConeIso_hom (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (x : M) :
    haveI := isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE hI
      (isTameBoundarySubset_boundary (n := n) M)
      (x := x) (by rw [ModelWithCorners.interiorUnionInteriorOpens_boundary]; trivial)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
        (orientationSheafRelativeConeIso k hE hI).hom.hom =
      inv ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
        (relativeConeHomologyZeroSheafToOrientationSheaf k hE
          ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
          (isTameBoundarySubset_boundary (n := n) M)).hom) := by
  have := isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE hI
    (isTameBoundarySubset_boundary (n := n) M)
    (x := x) (by rw [ModelWithCorners.interiorUnionInteriorOpens_boundary]; trivial)
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [← orientationSheafRelativeConeIso_inv k hE hI, ← Functor.map_comp,
    ObjectProperty.isoInv_hom_id_hom, CategoryTheory.Functor.map_id]

/-- **`orientationSheafRelativeConeIso` at a point of the interior.** Let `x` be a point of the
interior `M°` and `s` a section of `orientationSheaf k M I` over an open `U ∋ x`. Send `s` by
`orientationSheafRelativeConeIso` to a section of the cohomology sheaf of the relative cone at
`N = ∂M`, and read its germ at `x` in `H_(n+1)(M, M ∖ x)`: the stalk is the cohomology in degree
`0` of the cone at `{x}` (`relativeConeHomologyZeroSheafStalkIso`), which is
`H_(n+1)(M, M ∖ x)`, for the set `{x}`, since `x ∉ ∂M`
(`relativeConeHomologyZeroIsoOfNotMem`). The result is the germ of `s` at `x`, read in
`H_(n+1)(M, M ∖ x)` through `orientationSheafStalkIsoOfMemInterior`: in `H_(n+1)(M°, M° ∖ x)`
through `orientationSheafInteriorStalkIso`, then sent to `H_(n+1)(M, M ∖ x)` by the map that the
inclusion `M° → M` induces (`orientationSheafStalkIsoOfMemInterior_hom`). -/
theorem orientationSheafRelativeConeIso_hom_app_comp_germ (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (U : Opens M) (x : I.interior M)
    (hx : x.val ∈ U) :
    (orientationSheafRelativeConeIso k hE hI).hom.hom.app (op U) ≫
        (relativeConeHomologyZeroSheaf (ModuleCat.of k k)
          (isTameBoundarySubset_boundary (n := n) M)).presheaf.germ U x.val hx ≫
        (relativeConeHomologyZeroSheafStalkIso (ModuleCat.of k k)
          (isTameBoundarySubset_boundary (n := n) M) x.val).hom ≫
        (relativeConeHomologyZeroIsoOfNotMem (ModuleCat.of k k) n
          (I.notMem_of_mem_interior_of_subset_boundary x.property
            ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq
              hI))).hom =
      (orientationSheaf k M I).presheaf.germ U x.val hx ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hE) := by
  rw [← relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ k hE
      ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI) _ U x hx,
    ← orientationSheafRelativeConeIso_inv k hE hI, ← NatTrans.comp_app_assoc,
    ObjectProperty.isoHom_inv_id_hom, NatTrans.id_app, Category.id_comp]

/-- Along an equality of tame boundary subsets `N₁ = N₂`, the identification of the cohomology
sheaves of the relative cone commutes with their germs at a point `p ∉ N₁`, read in
`H_(n+1)(M, M ∖ p)`. -/
private lemma eqToHom_app_germ_relativeConeHomologyZeroIsoOfNotMem {N₁ N₂ : Set M}
    (h : N₁ = N₂) (hN₁ : IsTameBoundarySubset n N₁) (hN₂ : IsTameBoundarySubset n N₂)
    (e : relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN₁ =
      relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN₂)
    (U : Opens M) {p : M} (hpU : p ∈ U) (hp₁ : p ∉ N₁) (hp₂ : p ∉ N₂) :
    (eqToHom e).hom.app (op U) ≫
        (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN₂).presheaf.germ U p hpU ≫
        (relativeConeHomologyZeroSheafStalkIso (ModuleCat.of k k) hN₂ p).hom ≫
        (relativeConeHomologyZeroIsoOfNotMem (ModuleCat.of k k) n hp₂).hom =
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN₁).presheaf.germ U p hpU ≫
        (relativeConeHomologyZeroSheafStalkIso (ModuleCat.of k k) hN₁ p).hom ≫
        (relativeConeHomologyZeroIsoOfNotMem (ModuleCat.of k k) n hp₁).hom := by
  subst h
  obtain rfl : hN₁ = hN₂ := rfl
  rw [eqToHom_refl, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  exact Category.id_comp _

end EuclideanHalfSpace

section HalfSpace

variable {n : ℕ} (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M]

omit [FiniteDimensional ℝ E] in
/-- For `M` charted on the half-space of a nonzero functional `f` on a space of dimension `n + 1`,
and read in `EuclideanHalfSpace (n + 1)`, the cohomology sheaf of the relative cone at the boundary
of `M` for `𝓡∂ (n + 1)` is the one at its boundary for the half-space model
`f.halfSpaceModelWithCorners hf`, since the two boundaries are the same set
(`ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace`). -/
theorem relativeConeHomologyZeroSheaf_boundary_euclideanHalfSpaceChartedSpace
    (hn : Module.finrank ℝ E = n + 1) :
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
    relativeConeHomologyZeroSheaf (ModuleCat.of k k) (isTameBoundarySubset_boundary (n := n) M) =
      relativeConeHomologyZeroSheaf (ModuleCat.of k k)
        (isTameBoundarySubset_boundary_halfSpaceModelWithCorners M hf hn) := by
  congr 1
  exact ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hn M

/-- **The boundary map of the orientation sheaf.** For a Hausdorff space `M` charted on the
half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a space `E` of dimension `n + 1`, with
the half-space model `I = f.halfSpaceModelWithCorners hf` and its boundary `∂M` charted on
`ker f`, the morphism of sheaves on `M` from the orientation sheaf `orientationSheaf k M I` to
the pushforward along the inclusion `∂M → M` of the orientation sheaf of `∂M`. It is the
isomorphism `orientationSheafRelativeConeIso` with the cohomology sheaf of the relative cone at
`N = ∂M`, with `M` read in `EuclideanHalfSpace (n + 1)`
(`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`), followed by the boundary map
`relativeConeHomologyZeroSheafBoundaryMap` of the relative cone, the two readings of the boundary
being the same set (`ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace`).

Pardon [Pardon2016, Definition A.6.2] defines this map by the connecting map of the pair
`(M, ∂M)` in homology; here it is defined through the mapping cone of the chains of `∂M` into
those of `M`, the chain-level form of that pair, whose K-presheaf needs no collar. The two agree
on germs (`orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`). -/
def orientationSheafBoundaryMap (hn : Module.finrank ℝ E = n + 1) :
    orientationSheaf k M (f.halfSpaceModelWithCorners hf) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).obj
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) :=
  letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
  (orientationSheafRelativeConeIso k hn
      (ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf hn M).symm).hom ≫
    eqToHom (relativeConeHomologyZeroSheaf_boundary_euclideanHalfSpaceChartedSpace k M hf hn) ≫
    relativeConeHomologyZeroSheafBoundaryMap k
      (isTameBoundarySubset_boundary_halfSpaceModelWithCorners M hf hn)
      (Module.Dual.finrank_ker_eq_of_ne_zero
        (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn)

/-- `orientationSheafBoundaryMap` is `orientationSheafRelativeConeIso` followed by the boundary
map `relativeConeHomologyZeroSheafBoundaryMap` of the relative cone at `N = ∂M`. -/
theorem orientationSheafBoundaryMap_def (hn : Module.finrank ℝ E = n + 1) :
    orientationSheafBoundaryMap k M hf hn =
      letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
      (orientationSheafRelativeConeIso k hn
          (ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf hn M).symm).hom ≫
        eqToHom
          (relativeConeHomologyZeroSheaf_boundary_euclideanHalfSpaceChartedSpace k M hf hn) ≫
        relativeConeHomologyZeroSheafBoundaryMap k
          (isTameBoundarySubset_boundary_halfSpaceModelWithCorners M hf hn)
          (Module.Dual.finrank_ker_eq_of_ne_zero
            (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn) :=
  (rfl)

/-- **The boundary map of the orientation sheaf is an isomorphism on stalks at boundary
points.** At `p ∈ ∂M`, the map on stalks of `orientationSheafBoundaryMap` is that of the
isomorphism `orientationSheafRelativeConeIso`, followed by that of the boundary map of the
relative cone, which is an isomorphism at the points of `N = ∂M`
(`isIso_stalkFunctor_map_relativeConeHomologyZeroSheafBoundaryMap`). -/
theorem isIso_stalkFunctor_map_orientationSheafBoundaryMap (hn : Module.finrank ℝ E = n + 1)
    {p : M} (hp : p ∈ (f.halfSpaceModelWithCorners hf).boundary M) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) p).map
      (orientationSheafBoundaryMap k M hf hn).hom) := by
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
  rw [orientationSheafBoundaryMap_def, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)
  · rw [stalkFunctor_map_orientationSheafRelativeConeIso_hom]
    infer_instance
  · infer_instance
  · exact isIso_stalkFunctor_map_relativeConeHomologyZeroSheafBoundaryMap
      (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) k _ _ hp

/-- **The boundary map of the orientation sheaf on germs at a boundary point.** Let `D ⊆ ∂M` be
a neighbourhood in `∂M` of a point `z`, `c` a collar of `D` in `M` whose points `c (x, t)` with
`t > 0` lie in the interior of `M`, `p = c (z, 1 / 2)` and `σ = c ({z} × [0, 1 / 2])`
(`TauCeti.IsCollar.collarSegment`), and let `s` be a section of `orientationSheaf k M I` over an
open `U ⊇ σ`. Send `s` by `orientationSheafBoundaryMap` to a section of the orientation sheaf of
`∂M` over `U ∩ ∂M`, and take its germ at `z` in `H_n(∂M, ∂M ∖ z; k)`: its component on `{z}`,
read through `orientationSheafIsoOfBoundarylessManifold` (the germ, by
`TopCat.KSheaf.germ_stalkIso_hom`). This germ is the image of the germ of `s` at the interior point
`p`, read in `H_(n+1)(M, M ∖ p; k)` through `orientationSheafStalkIsoOfMemInterior`, under the
inverse of the collar suspension `TauCeti.IsCollar.localHomologyCollarSuspensionIso`
`H_n(∂M, ∂M ∖ z; k) ≅ H_(n+1)(M, M ∖ p; k)`. -/
theorem orientationSheafBoundaryMap_germ (hn : Module.finrank ℝ E = n + 1) {D : Set M}
    {c : D × Ico (0 : ℝ) 1 → M} (hc : IsCollar (Subtype.val : D → M) c)
    (hDB : D ⊆ (f.halfSpaceModelWithCorners hf).boundary M)
    (hcI : ∀ x, 0 < (x.2 : ℝ) → c x ∈ (f.halfSpaceModelWithCorners hf).interior M) (z : D)
    (hD : D ∈ 𝓝[(f.halfSpaceModelWithCorners hf).boundary M] (z : M)) (U : Opens M)
    (hσU : IsCollar.collarSegment c z ⊆ U) :
    (orientationSheafBoundaryMap k M hf hn).hom.app (op U) ≫
        (orientationSheafIsoOfBoundarylessManifold k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).hom.hom.app
          (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U)) ≫
        orientationKSheafKRestrictSingleton k ((f.halfSpaceModelWithCorners hf).boundary M)
          (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          ⟨z, hDB z.property⟩ _ (Opens.mem_map.2 (hσU (hc.coe_mem_collarSegment z))) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) _)
          (Module.Dual.finrank_ker_eq_of_ne_zero
            (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn)) =
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U
          (c (z, CollarModel.half)) (hσU (IsCollar.apply_half_mem_collarSegment c z)) ≫
        (orientationSheafStalkIsoOfMemInterior k M _
          ⟨c (z, CollarModel.half), hcI _ CollarModel.coe_half_pos⟩).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({c (z, CollarModel.half)} : Set M))
          hn) ≫
        (IsCollar.localHomologyCollarSuspensionIso hc z hDB
          (hc.inter_collarSegment_subset_of_disjoint z
            (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary hcI)
          (ModuleCat.of k k) hD n).inv := by
  set I := f.halfSpaceModelWithCorners hf
  set B := I.boundary M
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
  have hBσ : B ∩ IsCollar.collarSegment c z ⊆ {(z : M)} :=
    hc.inter_collarSegment_subset_of_disjoint z I.disjoint_interior_boundary hcI
  have := IsCollar.isIso_singularHomologyMap_boundaryCollarSegmentMap hc z hDB hBσ
    (ModuleCat.of k k) hD n
  rw [← cancel_mono (TopPair.singularHomologyMap (IsCollar.boundaryCollarSegmentMap hc z hDB hBσ)
    (ModuleCat.of k k) n)]
  simp only [Category.assoc]
  conv_rhs => rw [← IsCollar.localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset hc
    z hDB hBσ (ModuleCat.of k k) hD n, Iso.inv_hom_id_assoc]
  rw [orientationSheafBoundaryMap_def, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app]
  simp only [Category.assoc]
  have hA := relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton_collarSegment k
    (isTameBoundarySubset_boundary_halfSpaceModelWithCorners M hf hn)
    (Module.Dual.finrank_ker_eq_of_ne_zero (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn)
    hc z hDB hBσ U hσU
  refine (whisker_eq _ (whisker_eq _ (((Category.assoc _ _ _).trans
    (whisker_eq _ (Category.assoc _ _ _))).trans hA))).trans ?_
  have hpB := hc.apply_half_notMem_of_inter_collarSegment_subset z hBσ
  have hb := ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hn M
  have hH := eqToHom_app_germ_relativeConeHomologyZeroIsoOfNotMem k hb
    (isTameBoundarySubset_boundary (n := n) M)
    (isTameBoundarySubset_boundary_halfSpaceModelWithCorners M hf hn)
    (relativeConeHomologyZeroSheaf_boundary_euclideanHalfSpaceChartedSpace k M hf hn) U
    (hσU (IsCollar.apply_half_mem_collarSegment c z))
    (by rwa [hb]) hpB
  refine (whisker_eq _ ((reassoc_of% hH) _)).trans ?_
  have hG := orientationSheafRelativeConeIso_hom_app_comp_germ k hn
    (ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf hn M).symm U
    ⟨c (z, CollarModel.half), hcI _ CollarModel.coe_half_pos⟩
    (hσU (IsCollar.apply_half_mem_collarSegment c z))
  rw [reassoc_of% hG]

/-- **The boundary map of the orientation sheaf on germs at a boundary point, in local
homology.** With `D`, `c`, `z`, `p` and `U ⊇ σ` as in `orientationSheafBoundaryMap_germ`, send a
section of `orientationSheaf k M I` over `U` by `orientationSheafBoundaryMap`, take the germ at `z`
of the resulting section of the orientation sheaf of `∂M`, and read it in `H_n(∂M, ∂M ∖ z; k)`
through `orientationSheafStalkLocalHomologyIso`. The result is the image of the germ of the
section at the interior point `p`, read in `H_(n+1)(M, M ∖ p; k)` through
`orientationSheafStalkIsoOfMemInterior`, under the inverse of the collar suspension
`TauCeti.IsCollar.localHomologyCollarSuspensionIso`. This is `orientationSheafBoundaryMap_germ`
with the germ of `∂M` in place of its component on `{z}`. -/
theorem orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom
    (hn : Module.finrank ℝ E = n + 1) {D : Set M}
    {c : D × Ico (0 : ℝ) 1 → M} (hc : IsCollar (Subtype.val : D → M) c)
    (hDB : D ⊆ (f.halfSpaceModelWithCorners hf).boundary M)
    (hcI : ∀ x, 0 < (x.2 : ℝ) → c x ∈ (f.halfSpaceModelWithCorners hf).interior M) (z : D)
    (hD : D ∈ 𝓝[(f.halfSpaceModelWithCorners hf).boundary M] (z : M)) (U : Opens M)
    (hσU : IsCollar.collarSegment c z ⊆ U) :
    (orientationSheafBoundaryMap k M hf hn).hom.app (op U) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
          ((Opens.map (TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).obj U)
          ⟨z, hDB z.property⟩ (hσU (hc.coe_mem_collarSegment z)) ≫
      (orientationSheafStalkLocalHomologyIso k ((f.halfSpaceModelWithCorners hf).boundary M)
        (I := 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) ⟨z, hDB z.property⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) _)
        (Module.Dual.finrank_ker_eq_of_ne_zero
          (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn)) =
    (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U
        (c (z, CollarModel.half)) (hσU (IsCollar.apply_half_mem_collarSegment c z)) ≫
      (orientationSheafStalkIsoOfMemInterior k M _
        ⟨c (z, CollarModel.half), hcI _ CollarModel.coe_half_pos⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({c (z, CollarModel.half)} : Set M))
        hn) ≫
      (IsCollar.localHomologyCollarSuspensionIso hc z hDB
        (hc.inter_collarSegment_subset_of_disjoint z
          (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary hcI)
        (ModuleCat.of k k) hD n).inv := by
  -- `germ_orientationSheafStalkLocalHomologyIso_hom` is applied by `eq_whisker` rather than in
  -- its `_assoc` form, with which the kernel does not check the proof within the default limits
  have e := germ_orientationSheafStalkLocalHomologyIso_hom k
    (I := 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) ((f.halfSpaceModelWithCorners hf).boundary M)
    ⟨z, hDB z.property⟩ ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U)
    (hσU (hc.coe_mem_collarSegment z))
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker e _).trans
    (Category.assoc _ _ _)))).trans ?_
  exact orientationSheafBoundaryMap_germ k M hf hn hc hDB hcI z hD U hσU

/-- `orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the left side.
theorem
    orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom_assoc
    (hn : Module.finrank ℝ E = n + 1) {D : Set M}
    {c : D × Ico (0 : ℝ) 1 → M} (hc : IsCollar (Subtype.val : D → M) c)
    (hDB : D ⊆ (f.halfSpaceModelWithCorners hf).boundary M)
    (hcI : ∀ x, 0 < (x.2 : ℝ) → c x ∈ (f.halfSpaceModelWithCorners hf).interior M) (z : D)
    (hD : D ∈ 𝓝[(f.halfSpaceModelWithCorners hf).boundary M] (z : M)) (U : Opens M)
    (hσU : IsCollar.collarSegment c z ⊆ U) {Z : ModuleCat.{w} k} (h : _ ⟶ Z) :
    (orientationSheafBoundaryMap k M hf hn).hom.app (op U) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
          ((Opens.map (TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).obj U)
          ⟨z, hDB z.property⟩ (hσU (hc.coe_mem_collarSegment z)) ≫
      (orientationSheafStalkLocalHomologyIso k ((f.halfSpaceModelWithCorners hf).boundary M)
        (I := 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) ⟨z, hDB z.property⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) _)
        (Module.Dual.finrank_ker_eq_of_ne_zero
          (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn)) ≫ h =
    (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U
        (c (z, CollarModel.half)) (hσU (IsCollar.apply_half_mem_collarSegment c z)) ≫
      (orientationSheafStalkIsoOfMemInterior k M _
        ⟨c (z, CollarModel.half), hcI _ CollarModel.coe_half_pos⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({c (z, CollarModel.half)} : Set M))
        hn) ≫
      (IsCollar.localHomologyCollarSuspensionIso hc z hDB
        (hc.inter_collarSegment_subset_of_disjoint z
          (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary hcI)
        (ModuleCat.of k k) hD n).inv ≫ h :=
  (whisker_eq _ ((whisker_eq _ (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)).trans <| (Category.assoc _ _ _).symm.trans <|
    (eq_whisker
      (orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom
        k M hf hn hc hDB hcI z hD U hσU) h).trans <| (Category.assoc _ _ _).trans <|
      whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- **A local collar of the boundary inside a neighbourhood.** For a boundary point `z` of `M`
and a neighbourhood `W` of `z` in `M`, there are a set `D ⊆ ∂M` containing `z`, a neighbourhood
of `z` in `∂M`, and a collar `c` of `D` in `M` whose points `c (x, t)` with `t > 0` lie in the
interior of `M`, whose collar segment at `z` lies in `W` and meets `∂M` only in `z`. Moreover `D`
is open in `∂M`, the range of `c` lies in `W`, and the points of `c` on `∂M` have depth `0`. -/
theorem exists_isCollar_boundary_of_mem_nhds (hn : Module.finrank ℝ E = n + 1)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) {W : Set M} (hW : W ∈ 𝓝 z.val) :
    ∃ (D : Set M) (c : D × Ico (0 : ℝ) 1 → M) (hzD : z.val ∈ D),
      IsCollar (Subtype.val : D → M) c ∧ D ⊆ (f.halfSpaceModelWithCorners hf).boundary M ∧
      D ∈ 𝓝[(f.halfSpaceModelWithCorners hf).boundary M] z.val ∧
      (∀ x, 0 < (x.2 : ℝ) → c x ∈ (f.halfSpaceModelWithCorners hf).interior M) ∧
      IsCollar.collarSegment c ⟨z.val, hzD⟩ ⊆ W ∧
      (f.halfSpaceModelWithCorners hf).boundary M ∩ IsCollar.collarSegment c ⟨z.val, hzD⟩ ⊆
        {z.val} ∧
      IsOpen (Subtype.val ⁻¹' D : Set ((f.halfSpaceModelWithCorners hf).boundary M)) ∧
      range c ⊆ W ∧ ∀ q, c q ∈ (f.halfSpaceModelWithCorners hf).boundary M → (q.2 : ℝ) = 0 := by
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
  have hb := ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hn M
  obtain ⟨D, c, hDB, hzD, hDo, hc, hcW, hcB⟩ :=
    (chartAt (EuclideanHalfSpace (n + 1)) z.val).exists_isCollar_of_mem_nhds
      (B := (f.halfSpaceModelWithCorners hf).boundary M)
      (fun w hw ↦ (Set.ext_iff.1 hb w).symm.trans
        (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hw))
      (mem_chart_source _ _) z.property hW
  have hcI : ∀ x, 0 < (x.2 : ℝ) → c x ∈ (f.halfSpaceModelWithCorners hf).interior M :=
    fun x hx ↦ by
      by_contra h
      rw [← mem_compl_iff, ModelWithCorners.compl_interior] at h
      exact hx.ne' (hcB x h)
  refine ⟨D, c, hzD, hc, hDB,
    preimage_coe_mem_nhds_subtype.1 (hDo.mem_nhds (show z ∈ Subtype.val ⁻¹' D from hzD)), hcI,
    (IsCollar.collarSegment_subset_range c _).trans hcW,
    hc.inter_collarSegment_subset_of_disjoint _
      (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary hcI, hDo, hcW, hcB⟩

/-- **The boundary map of the orientation sheaf is induced by the connecting map of a triple.**
Let `Q ⊆ P` be subsets of `M`, `α ∈ H_(n+1)(M, P; k)`, and `β ∈ H_n(∂M, B'; k)` for a subset
`B'` of `∂M` with `∂M ⊆ P` and `B' ⊆ Q`, whose image in `H_n(P, Q; k)` is the image of `α` under
the connecting morphism of the triple `(M, P, Q)`. Let `s` be a section of `orientationSheaf k M I`
over an open `U` whose germ at every interior point `x ∈ U ∖ P`, read in `H_(n+1)(M, M ∖ x; k)`
through `orientationSheafStalkIsoOfMemInterior`, is the image of `α`. Let
`z ∈ U ∩ ∂M`, `z ∉ B'`, be a point near which every point of `P` lies on `∂M` and every point of
`Q` lies on `∂M ∖ {z}`. Then the germ at `z` of the image of `s` under
`orientationSheafBoundaryMap`, read in `H_n(∂M, ∂M ∖ z; k)` as in
`orientationSheafBoundaryMap_germ`, is the image of `β`. No sign enters, for these readings of
the germs.

For a compact `K ⊆ M` and `z` in the interior of `K`, take `P = (M ∖ K) ∪ ∂M`, `Q = M ∖ K` and
`B'` the points of `∂M` outside `K`: this reads the boundary map through the connecting map
`H_(n+1)(M, (M ∖ K) ∪ ∂M) ⟶ H_n((M ∖ K) ∪ ∂M, M ∖ K)` of the triple. For `P = ∂M`,
`Q = ∂M ∖ {z}`, `B'` the points of `∂M` other than `z`, and `β` the image of `α` under the
connecting map of the pair `(M, ∂M)`, it reads it through that connecting map. -/
theorem orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset
    (hn : Module.finrank ℝ E = n + 1) {U : Opens M}
    (s : (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.obj (op U))
    {P Q : Set M} (hQP : Q ⊆ P)
    (α : ↑((TopPair.ofSubset (X := TopCat.of M) P).singularHomology (ModuleCat.of k k) (n + 1)))
    {B' : Set ((f.halfSpaceModelWithCorners hf).boundary M)}
    (β : ↑((TopPair.ofSubset (X := TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M))
      B').singularHomology (ModuleCat.of k k) n))
    (hBP : (f.halfSpaceModelWithCorners hf).boundary M ⊆ P) (hB'Q : MapsTo Subtype.val B' Q)
    (hβ : TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap hQP
        (TopCat.ofHom (ContinuousMap.subtypeVal _)) (fun y ↦ hBP y.property) hB'Q)
        (ModuleCat.of k k) n β =
      (TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of M) hQP (n + 1) n) α)
    (hs : ∀ (x : (f.halfSpaceModelWithCorners hf).interior M) (hxU : x.val ∈ U) (hxP : x.val ∉ P),
      ((orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U x.val hxU ≫
        (orientationSheafStalkIsoOfMemInterior k M _ x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hn)) s =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) (n + 1) α)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) (hzU : z.val ∈ U) (hzB' : z ∉ B')
    (hP : ∀ᶠ x in 𝓝 z.val, x ∈ P → x ∈ (f.halfSpaceModelWithCorners hf).boundary M)
    (hQ : ∀ᶠ x in 𝓝 z.val, x ∈ Q → x ∈ (f.halfSpaceModelWithCorners hf).boundary M ∧ x ≠ z) :
    ((orientationSheafBoundaryMap k M hf hn).hom.app (op U) ≫
        (orientationSheafIsoOfBoundarylessManifold k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).hom.hom.app
          (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U)) ≫
        orientationKSheafKRestrictSingleton k ((f.halfSpaceModelWithCorners hf).boundary M)
          (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) z _
          (Opens.mem_map.2 hzU) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) {z})
          (Module.Dual.finrank_ker_eq_of_ne_zero
            (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn))) s =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M)))
        (subset_compl_singleton_iff.2 hzB')) (ModuleCat.of k k) n β := by
  -- A local collar of `∂M` at `z` with values in a neighbourhood `V` of `z` on which `P` and `Q`
  -- meet only `∂M`, and `Q` misses `z`.
  set V := {x : M | x ∈ U ∧ (x ∈ P → x ∈ (f.halfSpaceModelWithCorners hf).boundary M) ∧
    (x ∈ Q → x ∈ (f.halfSpaceModelWithCorners hf).boundary M ∧ x ≠ z)}
  have hV : V ∈ 𝓝 z.val := Filter.Eventually.and (U.isOpen.mem_nhds hzU) (hP.and hQ)
  obtain ⟨D, c, hzD, hc, hDB, hD, hcI, hσV, hBσ, -⟩ :=
    exists_isCollar_boundary_of_mem_nhds M hf hn z hV
  set z' : D := ⟨z.val, hzD⟩
  have hσU : IsCollar.collarSegment c z' ⊆ U := fun x hx ↦ (hσV hx).1
  set p : (f.halfSpaceModelWithCorners hf).interior M :=
    ⟨c (z', CollarModel.half), hcI _ CollarModel.coe_half_pos⟩
  have hpP : p.val ∉ P := fun h ↦ disjoint_left.1
    (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary p.property
    ((hσV (IsCollar.apply_half_mem_collarSegment c z')).2.1 h)
  have hQσ : Disjoint Q (IsCollar.collarSegment c z') := disjoint_left.2 fun y hyQ hyσ ↦
    ((hσV hyσ).2.2 hyQ).2 (hBσ ⟨((hσV hyσ).2.2 hyQ).1, hyσ⟩)
  -- The germ at `z` is the inverse collar suspension of the germ of `s` at `p`, which is the image
  -- of `α`; it remains to see that the collar suspension sends the image of `β` to that of `α`.
  have hG := ConcreteCategory.congr_hom
    (orientationSheafBoundaryMap_germ k M hf hn hc hDB hcI z' hD U hσU) s
  refine hG.trans ?_
  simp only [ConcreteCategory.comp_apply] at hs ⊢
  rw [hs p (hσU (IsCollar.apply_half_mem_collarSegment c z')) hpP]
  have hpair : TopPair.ofSubsetMap (𝟙 (TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M)))
        (subset_compl_singleton_iff.2 hzB') ≫
        IsCollar.boundaryCollarSegmentMap hc z' hDB hBσ =
      TopTriple.ofSubsetInnerPairMap hQP (TopCat.ofHom (ContinuousMap.subtypeVal _))
          (fun y ↦ hBP y.property) hB'Q ≫
        TopTriple.innerPair.map (TopTriple.ofSubsetMap hQP
          (IsCollar.compl_collarSegment_subset c z')
          (𝟙 _) (fun _ hx ↦ subset_compl_singleton_iff.2 hpP hx)
          (fun _ hx ↦ hQσ.subset_compl_right hx)) := by
    refine TopPair.ofInclusion_hom_ext fun x ↦ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, IsCollar.boundaryCollarSegmentMap_fst_apply]
    -- `erw`: the map `𝟙 _` of `TopTriple.ofSubsetMap` is a morphism of `TopCat.of M`, so its sets
    -- of points live in `↥(TopCat.of M)` rather than `M`, and agree only up to unfolding.
    erw [TopTriple.innerPair_map_ofSubsetMap_fst_apply, ConcreteCategory.id_apply]
    exact (congrArg Subtype.val ((TopPair.ofSubsetMap_fst_apply
      (𝟙 (TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M)))
      (subset_compl_singleton_iff.2 hzB') x).trans
      (ConcreteCategory.id_apply x))).trans (TopTriple.ofSubsetInnerPairMap_fst_apply hQP
        (TopCat.ofHom (ContinuousMap.subtypeVal _)) (fun y ↦ hBP y.property) hB'Q x).symm
  have key : (IsCollar.localHomologyCollarSuspensionIso hc z' hDB hBσ (ModuleCat.of k k) hD n).hom
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _)
        (subset_compl_singleton_iff.2 hzB')) (ModuleCat.of k k) n β) =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hpP))
        (ModuleCat.of k k) (n + 1) α := by
    have := IsCollar.isIso_singularHomologyδ_collarSegmentTriple hc z' (ModuleCat.of k k) n
    apply (ConcreteCategory.bijective_of_isIso (TopTriple.singularHomologyδOfSubset
      (ModuleCat.of k k) (IsCollar.compl_collarSegment_subset c z') (n + 1) n rfl)).1
    rw [← ConcreteCategory.comp_apply,
      IsCollar.localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset,
      ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hpair,
      TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, hβ,
      ← ConcreteCategory.comp_apply,
      TopTriple.singularHomologyδOfSubset_naturality (ModuleCat.of k k) hQP
        (IsCollar.compl_collarSegment_subset c z') (𝟙 _)
        (fun _ hx ↦ subset_compl_singleton_iff.2 hpP hx) (fun _ hx ↦ hQσ.subset_compl_right hx),
      ConcreteCategory.comp_apply]
  rw [← key, Iso.hom_inv_id_apply]

/-- **The inverse image of the orientation sheaf on the boundary.** For a Hausdorff space `M`
charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a space `E` of dimension
`n + 1`, with the half-space model `I = f.halfSpaceModelWithCorners hf`, the boundary `∂M`
charted on `ker f` and `i : ∂M → M` the inclusion, the isomorphism of sheaves on `∂M` from the
inverse image `i^* 𝔬_M` (Mathlib's `TopCat.Sheaf.pullback`) to the orientation sheaf of `∂M`.
Its forward map is the morphism that the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction`
attaches to `orientationSheafBoundaryMap`; it is an isomorphism since that map is one on the
stalks at boundary points (`isIso_stalkFunctor_map_orientationSheafBoundaryMap`). -/
def orientationSheafBoundaryIso (hn : Module.finrank ℝ E = n + 1) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).obj
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) ≅
      orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
        𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) :=
  TopCat.Sheaf.pullbackIsoOfIsIsoStalkFunctorMap Topology.IsInducing.subtypeVal
    (orientationSheafBoundaryMap k M hf hn)
    fun z ↦ isIso_stalkFunctor_map_orientationSheafBoundaryMap k M hf hn z.property

/-- The forward map of `orientationSheafBoundaryIso` is the morphism that the adjunction between
the inverse image and the pushforward along `∂M → M` attaches to `orientationSheafBoundaryMap`. -/
theorem orientationSheafBoundaryIso_hom (hn : Module.finrank ℝ E = n + 1) :
    (orientationSheafBoundaryIso k M hf hn).hom =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction _ _).homEquiv _ _).symm
        (orientationSheafBoundaryMap k M hf hn) :=
  TopCat.Sheaf.pullbackIsoOfIsIsoStalkFunctorMap_hom _ _ _

/-- **The stalk maps of `orientationSheafBoundaryIso`.** At a boundary point `z`, the map on
stalks of `orientationSheafBoundaryIso` is that of `orientationSheafBoundaryMap` at `z` in `M`,
read on the source through the stalk of the inverse image (`TopCat.Sheaf.stalkPullbackIso`) and
on the target through the stalk of the pushforward along the embedding `∂M → M`
(`TopCat.Presheaf.stalkPushforwardIso`). -/
theorem stalkFunctor_map_orientationSheafBoundaryIso_hom (hn : Module.finrank ℝ E = n + 1)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        (orientationSheafBoundaryIso k M hf hn).hom.hom =
      (TopCat.Sheaf.stalkPullbackIso
          _ (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
          (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) z).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (z : M)).map
          (orientationSheafBoundaryMap k M hf hn).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso
          (f := TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
          Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf z).hom :=
  TopCat.Sheaf.stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom
    (f := TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
    Topology.IsInducing.subtypeVal (orientationSheafBoundaryMap k M hf hn)
    (fun z ↦ isIso_stalkFunctor_map_orientationSheafBoundaryMap k M hf hn z.property) z

/-- `stalkFunctor_map_orientationSheafBoundaryIso_hom` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem stalkFunctor_map_orientationSheafBoundaryIso_hom_assoc (hn : Module.finrank ℝ E = n + 1)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) {Z : ModuleCat.{w} k} (h : _ ⟶ Z) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        (orientationSheafBoundaryIso k M hf hn).hom.hom ≫ h =
      (TopCat.Sheaf.stalkPullbackIso
          _ (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
          (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) z).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (z : M)).map
          (orientationSheafBoundaryMap k M hf hn).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso
          (f := TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
          Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf z).hom ≫ h := by
  apply reassoc_of% @stalkFunctor_map_orientationSheafBoundaryIso_hom

/-- **The stalk of the orientation sheaf at a boundary point.** At a boundary point `z` of `M`,
the stalk of the orientation sheaf of `M` is isomorphic to the stalk at `z` of the orientation
sheaf of `∂M`: by the stalk of the inverse image along `∂M → M`
(`TopCat.Sheaf.stalkPullbackIso`), followed by the map on stalks of
`orientationSheafBoundaryIso`. Its forward map is the map on stalks of
`orientationSheafBoundaryMap`, read in the stalk of `∂M` (`orientationSheafStalkIso_hom`). -/
def orientationSheafStalkIso (hn : Module.finrank ℝ E = n + 1)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) :
    (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.stalk (z : M) ≅
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
        𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.stalk z :=
  TopCat.Sheaf.stalkPullbackIso _
      (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) z ≪≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
      (X := TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M)) z).mapIso
      ((TopCat.Sheaf.forget _ _).mapIso (orientationSheafBoundaryIso k M hf hn))

/-- The forward map of `orientationSheafStalkIso` is the map on stalks at `z` of
`orientationSheafBoundaryMap`, followed by the identification
`TopCat.Presheaf.stalkPushforwardIso` of the stalk of the pushforward along `∂M → M` at `z` with
the stalk of the orientation sheaf of `∂M`. -/
theorem orientationSheafStalkIso_hom (hn : Module.finrank ℝ E = n + 1)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) :
    (orientationSheafStalkIso k M hf hn z).hom =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (z : M)).map
          (orientationSheafBoundaryMap k M hf hn).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso
          (f := TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
          Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf z).hom := by
  rw [orientationSheafStalkIso]
  -- term steps: `stalkPullbackIso` ends in the stalk at the image of `z` under
  -- `TopCat.ofHom (ContinuousMap.subtypeVal _)`, which is `↑z` only by unfolding, so `rw` with
  -- `Iso.trans_hom` and `Iso.eq_inv_comp` produces ill-typed motives
  exact (Iso.trans_hom _ _).trans ((Iso.eq_inv_comp _).1
    ((Functor.mapIso_hom _ _).trans (stalkFunctor_map_orientationSheafBoundaryIso_hom k M hf hn z)))

/-- `orientationSheafStalkIso_hom` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem orientationSheafStalkIso_hom_assoc (hn : Module.finrank ℝ E = n + 1)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) {Z : ModuleCat.{w} k} (h : _ ⟶ Z) :
    (orientationSheafStalkIso k M hf hn z).hom ≫ h =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (z : M)).map
          (orientationSheafBoundaryMap k M hf hn).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso
          (f := TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
          Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf z).hom ≫ h := by
  apply reassoc_of% @orientationSheafStalkIso_hom

/-- The stalk isomorphism of the inverse image along `∂M → M` (`TopCat.Sheaf.stalkPullbackIso`) at
a boundary point `z`, followed by the map on stalks at `z` of `orientationSheafBoundaryIso`, is the
forward map of `orientationSheafStalkIso` at `z`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom_hom
    (hn : Module.finrank ℝ E = n + 1) (z : (f.halfSpaceModelWithCorners hf).boundary M) :
    (TopCat.Sheaf.stalkPullbackIso _
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) z).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        (orientationSheafBoundaryIso k M hf hn).hom.hom =
      (orientationSheafStalkIso k M hf hn z).hom :=
  (rfl)

/-- `orientationSheafStalkIso` sends the germ at a boundary point `z` of a section of the
orientation sheaf of `M` over `U` to the germ at `z` of its image under
`orientationSheafBoundaryMap`, a section of the orientation sheaf of `∂M` over `U ∩ ∂M`. -/
@[simp]
theorem germ_orientationSheafStalkIso_hom (hn : Module.finrank ℝ E = n + 1)
    (U : Opens M) (z : (f.halfSpaceModelWithCorners hf).boundary M) (hz : (z : M) ∈ U) :
    (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U z hz ≫
        (orientationSheafStalkIso k M hf hn z).hom =
      (orientationSheafBoundaryMap k M hf hn).hom.app (op U) ≫
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
          ((Opens.map (TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).obj U)
          z hz := by
  rw [orientationSheafStalkIso_hom]
  exact (TopCat.Presheaf.stalkFunctor_map_germ_assoc _ _ _ _ _).trans <|
    whisker_eq _ (TopCat.Presheaf.germ_stalkPushforwardIso_hom
    (f := TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
    Topology.IsInducing.subtypeVal
    (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
      𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf U z hz)

/-- `germ_orientationSheafStalkIso_hom` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
@[simp]
theorem germ_orientationSheafStalkIso_hom_assoc (hn : Module.finrank ℝ E = n + 1)
    (U : Opens M) (z : (f.halfSpaceModelWithCorners hf).boundary M) (hz : (z : M) ∈ U)
    {Z : ModuleCat.{w} k} (h : _ ⟶ Z) :
    (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U z hz ≫
        (orientationSheafStalkIso k M hf hn z).hom ≫ h =
      (orientationSheafBoundaryMap k M hf hn).hom.app (op U) ≫
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
          ((Opens.map (TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).obj U)
          z hz ≫ h := by
  apply reassoc_of% @germ_orientationSheafStalkIso_hom

/-- **`orientationSheafStalkIso` in local homology, through a collar.** With `D`, `c`, `z`, `p`
and `U ⊇ σ` as in `orientationSheafBoundaryMap_germ`, send the germ at `z` of a section of
`orientationSheaf k M I` over `U` by `orientationSheafStalkIso` to the stalk of the orientation
sheaf of `∂M`, and read it in `H_n(∂M, ∂M ∖ z; k)` through `orientationSheafStalkLocalHomologyIso`.
The result is the image of the germ of the section at the interior point `p`, read in
`H_(n+1)(M, M ∖ p; k)` through `orientationSheafStalkIsoOfMemInterior`, under the inverse of the
collar suspension `TauCeti.IsCollar.localHomologyCollarSuspensionIso`. -/
@[reassoc]
theorem germ_orientationSheafStalkIso_hom_comp_orientationSheafStalkLocalHomologyIso_hom
    (hn : Module.finrank ℝ E = n + 1) {D : Set M}
    {c : D × Ico (0 : ℝ) 1 → M} (hc : IsCollar (Subtype.val : D → M) c)
    (hDB : D ⊆ (f.halfSpaceModelWithCorners hf).boundary M)
    (hcI : ∀ x, 0 < (x.2 : ℝ) → c x ∈ (f.halfSpaceModelWithCorners hf).interior M) (z : D)
    (hD : D ∈ 𝓝[(f.halfSpaceModelWithCorners hf).boundary M] (z : M)) (U : Opens M)
    (hσU : IsCollar.collarSegment c z ⊆ U) :
    (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U
        ((⟨z, hDB z.property⟩ : (f.halfSpaceModelWithCorners hf).boundary M) : M)
        (hσU (hc.coe_mem_collarSegment z)) ≫
      (orientationSheafStalkIso k M hf hn ⟨z, hDB z.property⟩).hom ≫
      (orientationSheafStalkLocalHomologyIso k ((f.halfSpaceModelWithCorners hf).boundary M)
        (I := 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) ⟨z, hDB z.property⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) _)
        (Module.Dual.finrank_ker_eq_of_ne_zero
          (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn)) =
    (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U
        (c (z, CollarModel.half)) (hσU (IsCollar.apply_half_mem_collarSegment c z)) ≫
      (orientationSheafStalkIsoOfMemInterior k M _
        ⟨c (z, CollarModel.half), hcI _ CollarModel.coe_half_pos⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({c (z, CollarModel.half)} : Set M))
        hn) ≫
      (IsCollar.localHomologyCollarSuspensionIso hc z hDB
        (hc.inter_collarSegment_subset_of_disjoint z
          (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary hcI)
        (ModuleCat.of k k) hD n).inv := by
  exact (germ_orientationSheafStalkIso_hom_assoc k M hf hn U ⟨z, hDB z.property⟩ _ _).trans
    (orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom
      k M hf hn hc hDB hcI z hD U hσU)

/-- **The boundary map on stalks at a point equal to a boundary point.** Let `z` be a boundary
point of `M` and `y` a point that `z` specializes to, such as a point equal to `z` only after
unfolding coercions. The stalk map of `orientationSheafBoundaryMap` at `y`, followed by the
specialization map of the pushforward along `∂M → M` from `y` to `z` and the comparison map
`TopCat.Presheaf.stalkPushforward` at `z`, is the specialization map of the orientation sheaf of
`M` from `y` to `z` followed by `orientationSheafStalkIso` at `z`. -/
theorem stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes
    (hn : Module.finrank ℝ E = n + 1) (z : (f.halfSpaceModelWithCorners hf).boundary M) (y : M)
    (hzy : (z : M) ⤳ y) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafBoundaryMap k M hf hn).hom ≫
      ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).obj
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))).presheaf.stalkSpecializes hzy ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.stalkPushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M))) z =
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes hzy ≫
        (orientationSheafStalkIso k M hf hn z).hom := by
  rw [orientationSheafStalkIso_hom]
  refine Eq.trans ?_
    (whisker_eq _ (whisker_eq _ (TopCat.Presheaf.stalkPushforwardIso_hom _ _ _))).symm
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker
    (TopCat.Presheaf.stalkSpecializes_stalkFunctor_map _ hzy).symm _).trans
      (Category.assoc _ _ _))

/-- `stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the left side.
theorem stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes_assoc
    (hn : Module.finrank ℝ E = n + 1) (z : (f.halfSpaceModelWithCorners hf).boundary M) (y : M)
    (hzy : (z : M) ⤳ y) {Z : ModuleCat.{w} k} (h : _ ⟶ Z) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafBoundaryMap k M hf hn).hom ≫
      ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).obj
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))).presheaf.stalkSpecializes hzy ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.stalkPushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M))) z ≫
        h =
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes hzy ≫
        (orientationSheafStalkIso k M hf hn z).hom ≫ h := by
  apply reassoc_of% @stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes

/-- **The composite of the two maps of the short exact sequence of orientation sheaves is zero.**
The morphism `orientationRelBoundarySheafToOrientationSheaf : 𝔬_rel ⟶ 𝔬_M` followed by the
boundary map `orientationSheafBoundaryMap : 𝔬_M ⟶ i_* 𝔬_∂M` is zero: on the stalk at a boundary
point the source vanishes (`isZero_stalk_orientationRelBoundarySheaf`), and at an interior point
the target does, the boundary being closed. -/
@[reassoc (attr := simp)]
theorem orientationRelBoundarySheafToOrientationSheaf_comp_orientationSheafBoundaryMap
    (hn : Module.finrank ℝ E = n + 1) :
    orientationRelBoundarySheafToOrientationSheaf k M hf ≫ orientationSheafBoundaryMap k M hf hn =
      0 :=
  TopCat.Sheaf.comp_eq_zero_of_isZero_stalk _ _ fun x ↦ by
    by_cases hx : x ∈ (f.halfSpaceModelWithCorners hf).boundary M
    · exact .inl (isZero_stalk_orientationRelBoundarySheaf k hf hx)
    · exact .inr (TopCat.Sheaf.isZero_stalk_pushforward_subtypeVal_of_isClosed
        (X := TopCat.of M) (ModelWithCorners.isClosed_boundary_of_finiteDimensional _ M) _ hx)

/-- **The short exact sequence of orientation sheaves.** For a Hausdorff space `M` charted on the
half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a space `E` of dimension `n + 1`, with
the half-space model `I = f.halfSpaceModelWithCorners hf`, its boundary `∂M` charted on `ker f`
and `i : ∂M → M` the inclusion, the sequence of sheaves of `k`-modules on `M`
`0 ⟶ 𝔬_rel ⟶ 𝔬_M ⟶ i_* 𝔬_∂M ⟶ 0` is short exact. The first map is
`orientationRelBoundarySheafToOrientationSheaf`, the isomorphism `orientationRelBoundarySheafIso`
of the relative orientation sheaf with `j_! j^* 𝔬_M` followed by the counit of extension by zero
along the inclusion `j` of the interior; the second is the boundary map
`orientationSheafBoundaryMap`, whose transpose under the adjunction between `i^*` and `i_*` is
`orientationSheafBoundaryIso`.

Equivalently, its stalks at every point are short exact
(`TopCat.Sheaf.shortExact_iff_stalkFunctor_map_shortExact`), which is how
[Pardon2016, Definition A.6.2] states it. Pardon takes for the second map the one induced by the
connecting map of the pair `(M, ∂M)`; `orientationSheafBoundaryMap` is defined through the
relative cone instead, and agrees with Pardon's map on germs
(`orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`). -/
theorem orientationSheaf_shortExact (hn : Module.finrank ℝ E = n + 1) :
    (ShortComplex.mk _ _
      (orientationRelBoundarySheafToOrientationSheaf_comp_orientationSheafBoundaryMap
        k M hf hn)).ShortExact :=
  TopCat.Sheaf.shortExact_of_isZero_stalk_of_isIso_stalkFunctor_map _
    ((f.halfSpaceModelWithCorners hf).boundary M)
    (fun _ hx ↦ isZero_stalk_orientationRelBoundarySheaf k hf hx)
    (fun _ hx ↦ isIso_stalkFunctor_map_orientationSheafBoundaryMap k M hf hn hx)
    (fun _ hx ↦ TopCat.Sheaf.isZero_stalk_pushforward_subtypeVal_of_isClosed (X := TopCat.of M)
      (ModelWithCorners.isClosed_boundary_of_finiteDimensional _ M) _ hx)
    (fun _ hx ↦ isIso_stalkFunctor_map_orientationRelBoundarySheafToOrientationSheaf k M hf
      (by rw [← ModelWithCorners.compl_boundary]; exact hx))

end HalfSpace

section Nontrivial

/-! ### Nontriviality of the stalks

Over a nontrivial ring `k`, every stalk of the orientation sheaf of a space charted on the
half-space or on `ℝⁿ` is nontrivial. At an interior point and on a manifold without boundary
this is `nontrivial_stalk_orientationSheaf_of_mem_interior` and
`nontrivial_stalk_orientationSheaf_of_boundarylessManifold`. At a boundary point the stalk is the
stalk of the orientation sheaf of the boundary (`orientationSheafStalkIso`), to which the second
applies. -/

variable (k : Type w) [Ring k] [Nontrivial k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Over a nontrivial ring `k`, for `M` charted on the half-space `{x | 0 ≤ f x}` of a nonzero
functional `f` on a space `E` of dimension `n + 1`, the stalk of the orientation sheaf of `M` at a
boundary point is nontrivial. -/
theorem nontrivial_stalk_orientationSheaf_of_mem_boundary {n : ℕ} {f : StrongDual ℝ E}
    (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M] (hn : Module.finrank ℝ E = n + 1)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) :
    Nontrivial ((orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.stalk z.val) :=
  haveI := nontrivial_stalk_orientationSheaf_of_boundarylessManifold k
    (I := 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) z
  (orientationSheafStalkIso k M hf hn z).toLinearEquiv.toEquiv.nontrivial

/-- **The stalks of the orientation sheaf are nontrivial.** Over a nontrivial ring `k`, for a
space `M` charted on the model space `HalfSpaceOrSelf N` of any dimension `N`, `N = 0` included,
the stalk of the orientation sheaf of `M` at every point, interior or on the boundary, is
nontrivial. -/
theorem nontrivial_stalk_orientationSheaf_halfSpaceOrSelf {N : ℕ}
    [ChartedSpace (HalfSpaceOrSelf.{w} N) M] (x : M) :
    Nontrivial ((orientationSheaf k M (modelWithCornersHalfSpaceOrSelf N)).presheaf.stalk x) := by
  by_cases hx : x ∈ (modelWithCornersHalfSpaceOrSelf.{w} N).interior M
  · exact nontrivial_stalk_orientationSheaf_of_mem_interior k _ ⟨x, hx⟩
  rw [← ModelWithCorners.compl_boundary, Set.notMem_compl_iff] at hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
    (ne_zero_of_mem_boundary_modelWithCornersHalfSpaceOrSelf hx)
  rw [modelWithCornersHalfSpaceOrSelf_succ] at hx ⊢
  exact nontrivial_stalk_orientationSheaf_of_mem_boundary k
    (halfSpaceFunctionalOrZero_succ_ne_zero m)
    Module.finrank_ulift_euclideanSpace_fin ⟨x, hx⟩

end Nontrivial

end SymplecticGeometry

end
