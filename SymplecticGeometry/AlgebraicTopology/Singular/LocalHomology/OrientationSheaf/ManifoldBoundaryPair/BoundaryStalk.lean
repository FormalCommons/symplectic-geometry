/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.InteriorStalk

/-!
# Germs of the orientation sheaf of a manifold with boundary at its boundary, in local homology

Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a space `X`, a
`TauCeti.IsManifoldBoundaryPair`. A section of `h.orientationSheaf k` over an open set `U` of `Y`
has a germ at each point `y ∈ B ∩ U`. Through the stalk of the inverse image along `B → Y`
(`TopCat.Sheaf.stalkPullbackIso`) and the boundary isomorphism
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso`, that germ is a germ of the
orientation sheaf of `B`, a manifold of dimension `n - 1` without boundary, so every point of `B`
is interior and the germ reads in `H_m(B, B ∖ {y}; k)`, `m = (n - 1).toNat`, through
`TauCeti.IsManifoldBoundaryPair.orientationSheafStalkLocalHomologyIso` for `h.boundary`. This
file names that map, so that statements about the boundary isomorphism on germs need not write
the composite out.

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafGermBoundaryLocalHomology k h hm U y hyU`: the
  map from the sections of `h.orientationSheaf k` over `U` to `H_m(B, B ∖ {y}; k)`, for
  `hm : (n - 1).toNat = m`, described above. Its unfolding is
  `orientationSheafGermBoundaryLocalHomology_def`.

## Main results

* `orientationSheafGermBoundaryLocalHomology_eq`: the same map, with the reading of the stalk of
  the orientation sheaf of `B` written out through `orientationSheaf_def` and
  `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`.
* `orientationSheafGermBoundaryLocalHomology_res`: the map commutes with restriction, as
  `TopCat.Presheaf.germ_res` does for germs; `orientationSheafGermBoundaryLocalHomology_res'` and
  `orientationSheafGermBoundaryLocalHomology_res_apply` are its forms for `simp`, as
  `TopCat.Presheaf.germ_res'` and `TopCat.Presheaf.germ_res_apply` are for germs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the boundary map of orientation sheaves).
-/

public section

open CategoryTheory Opposite TopologicalSpace SymplecticGeometry

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ}

/-- **The germ of a section of the orientation sheaf at a boundary point, read in local homology
of the boundary.** Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n`,
`m = (n - 1).toNat`, `U` an open set of `Y` and `y` a point of `B` in `U`. This is the map from
the sections of `h.orientationSheaf k` over `U` to `H_m(B, B ∖ {y}; k)` that takes the germ at
`y`, reads it in the stalk at `y` of the inverse image along `B → Y`
(`TopCat.Sheaf.stalkPullbackIso`), sends it by the stalk map of `orientationSheafBoundaryIso` to
the stalk of the orientation sheaf of `B`, and reads that stalk in local homology through
`orientationSheafStalkLocalHomologyIso` for `h.boundary`, whose charts have no boundary. -/
noncomputable def orientationSheafGermBoundaryLocalHomology (h : IsManifoldBoundaryPair Y B n)
    {m : ℕ} (hm : (n - 1).toNat = m) (U : Opens Y) (y : B)
    (hyU : TopCat.ofHom (ContinuousMap.inclusion h.subset) y ∈ U) :
    (h.orientationSheaf k).presheaf.obj (op U) ⟶
      localHomology (ModuleCat.of k k) ({y} : Set B) m :=
  haveI := h.t2Space_boundary
  letI := h.boundary.chartedSpace
  (h.orientationSheaf k).presheaf.germ U (TopCat.ofHom (ContinuousMap.inclusion h.subset) y)
      hyU ≫
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h.subset))
      (h.orientationSheaf k) y).hom ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
      (h.orientationSheafBoundaryIso k).hom.hom ≫
    (h.boundary.orientationSheafStalkLocalHomologyIso k hm
      ⟨y, by rw [h.boundary.interior_chartedSpace]; exact Set.notMem_empty _⟩).hom

/-- `orientationSheafGermBoundaryLocalHomology` is the germ at `y`, followed by
`TopCat.Sheaf.stalkPullbackIso` along `B → Y`, the stalk map of `orientationSheafBoundaryIso`,
and `orientationSheafStalkLocalHomologyIso` of the boundary. -/
theorem orientationSheafGermBoundaryLocalHomology_def (h : IsManifoldBoundaryPair Y B n)
    {m : ℕ} (hm : (n - 1).toNat = m) (U : Opens Y) (y : B)
    (hyU : TopCat.ofHom (ContinuousMap.inclusion h.subset) y ∈ U) :
    h.orientationSheafGermBoundaryLocalHomology k hm U y hyU =
      haveI := h.t2Space_boundary
      letI := h.boundary.chartedSpace
      (h.orientationSheaf k).presheaf.germ U (TopCat.ofHom (ContinuousMap.inclusion h.subset) y)
          hyU ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h.subset))
          (h.orientationSheaf k) y).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
          (h.orientationSheafBoundaryIso k).hom.hom ≫
        (h.boundary.orientationSheafStalkLocalHomologyIso k hm
          ⟨y, by rw [h.boundary.interior_chartedSpace]; exact Set.notMem_empty _⟩).hom :=
  (rfl)

/-- `orientationSheafGermBoundaryLocalHomology` with the reading of the stalk of the orientation
sheaf of `B` written out: after the stalk map of `orientationSheafBoundaryIso`, pass to the
library's orientation sheaf of `B` by `orientationSheaf_def`, read the stalk at `y` through
`orientationSheafStalkIsoOfMemInterior`, and identify the degree with `m`. -/
theorem orientationSheafGermBoundaryLocalHomology_eq (h : IsManifoldBoundaryPair Y B n)
    {m : ℕ} (hm : (n - 1).toNat = m) (U : Opens Y) (y : B)
    (hyU : TopCat.ofHom (ContinuousMap.inclusion h.subset) y ∈ U) :
    h.orientationSheafGermBoundaryLocalHomology k hm U y hyU =
      haveI := h.t2Space_boundary
      letI := h.boundary.chartedSpace
      (h.orientationSheaf k).presheaf.germ U (TopCat.ofHom (ContinuousMap.inclusion h.subset) y)
          hyU ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h.subset))
          (h.orientationSheaf k) y).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
          (h.orientationSheafBoundaryIso k).hom.hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
          (eqToHom (h.boundary.orientationSheaf_def k)).hom ≫
        (orientationSheafStalkIsoOfMemInterior k B
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          ⟨y, by rw [h.boundary.interior_chartedSpace]; exact Set.notMem_empty _⟩).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y} : Set B))
          (Module.finrank_ulift_euclideanSpace_fin.trans hm)) := by
  rw [orientationSheafGermBoundaryLocalHomology_def, orientationSheafStalkLocalHomologyIso_hom_def]

/-- `orientationSheafGermBoundaryLocalHomology` commutes with restriction: for `U ⊆ V` and
`y ∈ B ∩ U`, restricting a section from `V` to `U` and reading its germ at `y` is reading its germ
at `y` from `V`. This is `TopCat.Presheaf.germ_res` for this map. Its form applied to a section,
`orientationSheafGermBoundaryLocalHomology_res_apply`, is a `simp` lemma, as
`TopCat.Presheaf.germ_res_apply` is. -/
@[reassoc, elementwise]
theorem orientationSheafGermBoundaryLocalHomology_res (h : IsManifoldBoundaryPair Y B n)
    {m : ℕ} (hm : (n - 1).toNat = m) {U V : Opens Y} (i : U ⟶ V) (y : B)
    (hyU : TopCat.ofHom (ContinuousMap.inclusion h.subset) y ∈ U) :
    (h.orientationSheaf k).presheaf.map i.op ≫
        h.orientationSheafGermBoundaryLocalHomology k hm U y hyU =
      h.orientationSheafGermBoundaryLocalHomology k hm V y (i.le hyU) := by
  rw [orientationSheafGermBoundaryLocalHomology_def, orientationSheafGermBoundaryLocalHomology_def,
    TopCat.Presheaf.germ_res_assoc]

-- `_res` itself is not `simp`: `_res'` below proves it. Only its elementwise form is.
attribute [simp] orientationSheafGermBoundaryLocalHomology_res_apply

-- `simp` rewrites with `orientationSheafGermBoundaryLocalHomology_res_apply`.
example (h : IsManifoldBoundaryPair Y B n) {m : ℕ} (hm : (n - 1).toNat = m) {U V : Opens Y}
    (i : U ⟶ V) (y : B) (hyU : TopCat.ofHom (ContinuousMap.inclusion h.subset) y ∈ U)
    (s : (h.orientationSheaf k).presheaf.obj (op V)) :
    h.orientationSheafGermBoundaryLocalHomology k hm U y hyU
        ((h.orientationSheaf k).presheaf.map i.op s) =
      h.orientationSheafGermBoundaryLocalHomology k hm V y (i.le hyU) s := by
  simp

/-- A form of `orientationSheafGermBoundaryLocalHomology_res` for a morphism `i : op V ⟶ op U`,
whose left side `simp` can match more often, as `TopCat.Presheaf.germ_res'` is for `germ_res`. -/
@[reassoc (attr := simp)]
theorem orientationSheafGermBoundaryLocalHomology_res' (h : IsManifoldBoundaryPair Y B n)
    {m : ℕ} (hm : (n - 1).toNat = m) {U V : Opens Y} (i : op V ⟶ op U) (y : B)
    (hyU : TopCat.ofHom (ContinuousMap.inclusion h.subset) y ∈ U) :
    (h.orientationSheaf k).presheaf.map i ≫
        h.orientationSheafGermBoundaryLocalHomology k hm U y hyU =
      h.orientationSheafGermBoundaryLocalHomology k hm V y (i.unop.le hyU) :=
  orientationSheafGermBoundaryLocalHomology_res k h hm i.unop y hyU

end TauCeti.IsManifoldBoundaryPair

end
