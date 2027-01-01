/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk

/-!
# Stalks and germs of the orientation sheaf of a manifold with boundary, read in local homology

Let `(B, bB)` be a Hausdorff manifold with boundary of dimension `d` inside a space `X`, a
`TauCeti.IsManifoldBoundaryPair`. At a point `x` of the manifold interior of `B` for the charts
`hB.chartedSpace`, the stalk of `hB.orientationSheaf k` is the local homology
`H_m(B, B ∖ {x}; k)`, `m = d.toNat`, through `TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`
and `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`. This file names that isomorphism of
the stalk, and the map that sends a section over an open set `U ∋ x` to its germ at `x`, read in
that local homology, so that statements about stalks and germs need not write the composite out.
It also reads the stalk at a point outside `bB` as `k` itself. (That a scalar acting as zero on
`hB.orientationSheaf k` is zero, once `B` is nonempty, is
`CategoryTheory.Sheaf.IsLocallyConstantIn.smul_id_eq_zero_iff` for
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_isLocallyConstant`.)

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafStalkLocalHomologyIso k hB hm x`: the
  isomorphism from the stalk of `hB.orientationSheaf k` at `x` to `H_m(B, B ∖ {x}; k)`, for
  `hm : d.toNat = m`. Its maps are `orientationSheafStalkLocalHomologyIso_hom_def` and
  `orientationSheafStalkLocalHomologyIso_inv_def`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafGermLocalHomology k hB hm U x hxU`: the map from
  the sections of `hB.orientationSheaf k` over `U` to `H_m(B, B ∖ {x}; k)` that takes the germ at
  `x` and reads it through `orientationSheafStalkLocalHomologyIso`. Its unfolding is
  `orientationSheafGermLocalHomology_def`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafStalkIsoSelf k hB x hx`: for a point `x` of `B`
  outside `bB`, an isomorphism from the stalk of `hB.orientationSheaf k` at `x` to `k`, from
  `SymplecticGeometry.orientationSheafInteriorStalkIsoSelf`. Its unfolding is
  `orientationSheafStalkIsoSelf_def`.

## Main results

* `orientationSheafGermLocalHomology_eq`: the same map, written as the passage to the library's
  orientation sheaf on sections, followed by the germ there.
* `orientationSheafGermLocalHomology_res`: the map commutes with restriction, as
  `TopCat.Presheaf.germ_res` does for germs; `orientationSheafGermLocalHomology_res'` and
  `orientationSheafGermLocalHomology_res_apply` are its forms for `simp`, as
  `TopCat.Presheaf.germ_res'` and `TopCat.Presheaf.germ_res_apply` are for germs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6 (the
  orientation sheaf as the sheaf of local homology).
-/

public section

open CategoryTheory Opposite TopologicalSpace SymplecticGeometry

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {B bB : Set X} [T2Space B]
  {d : ℤ}

/-- **The stalk of the orientation sheaf of a manifold with boundary, read in local homology.**
Let `(B, bB)` be a Hausdorff manifold with boundary of dimension `d`, `m = d.toNat`, and `x` a
point in the manifold interior of `B` for the charts `hB.chartedSpace`. This is the isomorphism
from the stalk of `hB.orientationSheaf k` at `x` to `H_m(B, B ∖ {x}; k)` that passes to the
library's orientation sheaf by `orientationSheaf_def`, reads the stalk at `x` as local homology
through `orientationSheafStalkIsoOfMemInterior`, whose degree is the dimension of the model, and
identifies that degree with `m`. Its maps are `orientationSheafStalkLocalHomologyIso_hom_def` and
`orientationSheafStalkLocalHomologyIso_inv_def`. -/
noncomputable def orientationSheafStalkLocalHomologyIso (hB : IsManifoldBoundaryPair B bB d)
    {m : ℕ} (hm : d.toNat = m)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B) :
    (hB.orientationSheaf k).presheaf.stalk x.val ≅
      localHomology (ModuleCat.of k k) ({x.val} : Set B) m :=
  letI := hB.chartedSpace
  (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of B) x.val).mapIso
      ((TopCat.Sheaf.forget _ _).mapIso (eqToIso (hB.orientationSheaf_def k))) ≪≫
    orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) x ≪≫
    eqToIso (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
      (Module.finrank_ulift_euclideanSpace_fin.trans hm))

/-- The map of `orientationSheafStalkLocalHomologyIso` is the stalk map at `x` of
`orientationSheaf_def`, followed by `orientationSheafStalkIsoOfMemInterior` and by the
identification of the degree `finrank ℝ (ULift (EuclideanSpace ℝ (Fin d.toNat)))` with `m`. -/
theorem orientationSheafStalkLocalHomologyIso_hom_def (hB : IsManifoldBoundaryPair B bB d)
    {m : ℕ} (hm : d.toNat = m)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B) :
    (hB.orientationSheafStalkLocalHomologyIso k hm x).hom =
      letI := hB.chartedSpace
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
          (eqToHom (hB.orientationSheaf_def k)).hom ≫
        (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
          x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
          (Module.finrank_ulift_euclideanSpace_fin.trans hm)) :=
  (rfl)

/-- The inverse of `orientationSheafStalkLocalHomologyIso` identifies the degree `m` with
`finrank ℝ (ULift (EuclideanSpace ℝ (Fin d.toNat)))`, applies the inverse of
`orientationSheafStalkIsoOfMemInterior`, and then takes the stalk map at `x` of the inverse of
`orientationSheaf_def`. -/
theorem orientationSheafStalkLocalHomologyIso_inv_def (hB : IsManifoldBoundaryPair B bB d)
    {m : ℕ} (hm : d.toNat = m)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B) :
    (hB.orientationSheafStalkLocalHomologyIso k hm x).inv =
      letI := hB.chartedSpace
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
          (Module.finrank_ulift_euclideanSpace_fin.trans hm)).symm ≫
        (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
          x).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of B) x.val).map
          (eqToHom (hB.orientationSheaf_def k).symm).hom :=
  (rfl)

/-- **The germ of a section of the orientation sheaf, read in local homology.** Let `(B, bB)` be
a Hausdorff manifold with boundary of dimension `d`, `m = d.toNat`, `U` an open set of `B`, and `x`
a point of `U` in the manifold interior of `B` for the charts `hB.chartedSpace`. This is the map
from the sections of `hB.orientationSheaf k` over `U` to `H_m(B, B ∖ {x}; k)` that takes the germ
at `x` and reads it in local homology through `orientationSheafStalkLocalHomologyIso`. -/
noncomputable def orientationSheafGermLocalHomology (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) (U : Opens B)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    (hB.orientationSheaf k).presheaf.obj (op U) ⟶
      localHomology (ModuleCat.of k k) ({x.val} : Set B) m :=
  (hB.orientationSheaf k).presheaf.germ U x.val hxU ≫
    (hB.orientationSheafStalkLocalHomologyIso k hm x).hom

/-- `orientationSheafGermLocalHomology` is the germ at `x`, followed by
`orientationSheafStalkLocalHomologyIso`. -/
theorem orientationSheafGermLocalHomology_def (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) (U : Opens B)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    hB.orientationSheafGermLocalHomology k hm U x hxU =
      (hB.orientationSheaf k).presheaf.germ U x.val hxU ≫
        (hB.orientationSheafStalkLocalHomologyIso k hm x).hom :=
  (rfl)

/-- `orientationSheafGermLocalHomology` passes a section to the library's orientation sheaf
`SymplecticGeometry.orientationSheaf k B (modelWithCornersHalfSpaceOrSelf d.toNat)` by
`orientationSheaf_def`, takes its germ at `x` there, reads it through
`orientationSheafStalkIsoOfMemInterior`, and identifies the degree with `m`. -/
theorem orientationSheafGermLocalHomology_eq (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) (U : Opens B)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    hB.orientationSheafGermLocalHomology k hm U x hxU =
      letI := hB.chartedSpace
      (eqToHom (hB.orientationSheaf_def k)).hom.app (op U) ≫
        (SymplecticGeometry.orientationSheaf k B
          (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)).presheaf.germ U x.val hxU ≫
        (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
          x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
          (Module.finrank_ulift_euclideanSpace_fin.trans hm)) := by
  rw [orientationSheafGermLocalHomology_def, orientationSheafStalkLocalHomologyIso_hom_def,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc]

/-- `orientationSheafGermLocalHomology` commutes with restriction: for `U ⊆ V` and `x ∈ U`,
restricting a section from `V` to `U` and reading its germ at `x` in local homology is reading
its germ at `x` from `V`. This is `TopCat.Presheaf.germ_res` for this map. Its form applied to a
section, `orientationSheafGermLocalHomology_res_apply`, is a `simp` lemma, as
`TopCat.Presheaf.germ_res_apply` is. -/
@[reassoc, elementwise]
theorem orientationSheafGermLocalHomology_res (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) {U V : Opens B} (i : U ⟶ V)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    (hB.orientationSheaf k).presheaf.map i.op ≫
        hB.orientationSheafGermLocalHomology k hm U x hxU =
      hB.orientationSheafGermLocalHomology k hm V x (i.le hxU) := by
  rw [orientationSheafGermLocalHomology_def, orientationSheafGermLocalHomology_def,
    TopCat.Presheaf.germ_res_assoc]

-- `_res` itself is not `simp`: `_res'` below proves it. Only its elementwise form is.
attribute [simp] orientationSheafGermLocalHomology_res_apply

-- `simp` rewrites with `orientationSheafGermLocalHomology_res_apply`.
example (hB : IsManifoldBoundaryPair B bB d) {m : ℕ} (hm : d.toNat = m) {U V : Opens B}
    (i : U ⟶ V)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) (s : (hB.orientationSheaf k).presheaf.obj (op V)) :
    hB.orientationSheafGermLocalHomology k hm U x hxU
        ((hB.orientationSheaf k).presheaf.map i.op s) =
      hB.orientationSheafGermLocalHomology k hm V x (i.le hxU) s := by
  simp

/-- A form of `orientationSheafGermLocalHomology_res` for a morphism `i : op V ⟶ op U`, whose left
side `simp` can match more often, as `TopCat.Presheaf.germ_res'` is for `germ_res`. -/
@[reassoc (attr := simp)]
theorem orientationSheafGermLocalHomology_res' (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) {U V : Opens B} (i : op V ⟶ op U)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    (hB.orientationSheaf k).presheaf.map i ≫
        hB.orientationSheafGermLocalHomology k hm U x hxU =
      hB.orientationSheafGermLocalHomology k hm V x (i.unop.le hxU) :=
  orientationSheafGermLocalHomology_res k hB hm i.unop x hxU

/-- **The stalk of the orientation sheaf of a manifold with boundary at an interior point is
`k`.** Let `(B, bB)` be a Hausdorff manifold with boundary and `x` a point of `B` outside `bB`.
The stalk of `hB.orientationSheaf k` at `x` is isomorphic to `k`: pass to the library's
orientation sheaf by `orientationSheaf_def`, and apply
`SymplecticGeometry.orientationSheafInteriorStalkIsoSelf` at `x`, a point of the manifold interior
for the charts `hB.chartedSpace` (`interior_chartedSpace`). -/
noncomputable def orientationSheafStalkIsoSelf (hB : IsManifoldBoundaryPair B bB d) (x : B)
    (hx : (x : X) ∉ bB) : (hB.orientationSheaf k).presheaf.stalk x ≅ ModuleCat.of k k :=
  letI := hB.chartedSpace
  (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of B) x).mapIso
      ((TopCat.Sheaf.forget _ _).mapIso (eqToIso (hB.orientationSheaf_def k))) ≪≫
    SymplecticGeometry.orientationSheafInteriorStalkIsoSelf k
      (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) ⟨x, hB.interior_chartedSpace.symm.subset hx⟩

/-- `orientationSheafStalkIsoSelf` is the stalk map at `x` of `orientationSheaf_def`, followed by
`SymplecticGeometry.orientationSheafInteriorStalkIsoSelf`. -/
theorem orientationSheafStalkIsoSelf_def (hB : IsManifoldBoundaryPair B bB d) (x : B)
    (hx : (x : X) ∉ bB) :
    hB.orientationSheafStalkIsoSelf k x hx =
      letI := hB.chartedSpace
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of B) x).mapIso
          ((TopCat.Sheaf.forget _ _).mapIso (eqToIso (hB.orientationSheaf_def k))) ≪≫
        SymplecticGeometry.orientationSheafInteriorStalkIsoSelf k
          (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
          ⟨x, hB.interior_chartedSpace.symm.subset hx⟩ :=
  (rfl)

end TauCeti.IsManifoldBoundaryPair

end
