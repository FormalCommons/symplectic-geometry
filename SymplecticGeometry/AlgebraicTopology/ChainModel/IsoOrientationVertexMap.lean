/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap

/-!
# Transport of orientation modules along an isomorphism of cells given by a map of vertices

Let `e : X.Iso Y` be an isomorphism of cells (`SymplecticGeometry.PLCell.Iso`) and let
`φ : X.triangulation.ι ↪ Y.triangulation.ι` be a map of vertices that realizes `e` through the
triangulations: the barycentric coordinates of `e x` are those of `x` pushed forward along `φ`.
Then `φ` maps the subcomplex of each stratum `s`, and its boundary subcomplex, onto faces of the
subcomplex of `e.idxIso s` and of its boundary subcomplex. When `φ` is moreover strictly
increasing, this file shows that the transport of orientation modules
`SymplecticGeometry.PLCell.Iso.orientationEquiv` along `e` is the map of relative top cycles given
by `φ`: on functions on finite sets of vertices, it moves the coefficient of each face `σ` to the
face `σ.map φ`.

The proof compares the two sides in singular homology. Under the identifications
`SymplecticGeometry.PLCell.realizationPolyhedronPairIso` of the pairs of closed strata with pairs
of polyhedra, the map of pairs `SymplecticGeometry.PLCell.Iso.closedStratumPairHom` of `e` is the
map of pairs of polyhedra of the simplicial map given by `φ`. Its effect on singular homology is
then computed by the naturality of the comparison between relative simplicial and singular
homology (`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality`) and of
the identification of relative top cycles with top-degree homology
(`PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology_relativeTopCyclesMap`).

The dimensions of `s` and of `e.idxIso s` agree only propositionally
(`SymplecticGeometry.PLCell.Iso.dim_idxIso`), so the steps that involve the orientation module of
`Y` are stated in a degree `n` together with an equality `Y.dim t = n`, which `subst` removes.

## Main results

* `SymplecticGeometry.PLCell.Iso.map_mem_subcomplex_iff`,
  `SymplecticGeometry.PLCell.Iso.map_mem_pseudomanifoldBoundary_iff`: `φ` maps a face of the
  triangulating complex of `X` into the subcomplex of `e.idxIso s`, respectively its boundary
  subcomplex, exactly when the face lies in the subcomplex of `s`, respectively its boundary
  subcomplex.
* `SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`: the transport along
  `e` is `Finsupp.mapDomain (Finset.map φ)` on functions on finite sets of vertices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
-/

public section

noncomputable section

open CategoryTheory Set

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti PreAbstractSimplicialComplex AbstractSimplicialComplex

variable {X Y : PLCell.{u}}

namespace Iso

variable (e : X.Iso Y) {φ : X.triangulation.ι ↪ Y.triangulation.ι}
  (hφ : ∀ x, (Y.triangulation.e.symm (e x)).val =
    Finsupp.mapDomain φ (X.triangulation.e.symm x).val)

include hφ

/-- If a map of vertices `φ` realizes `e`, the barycentric support of `e x` is the image under
`φ` of the barycentric support of `x`. -/
theorem support_e_symm_apply_eq_map (x : X) :
    (Y.triangulation.e.symm (e x)).val.support =
      (X.triangulation.e.symm x).val.support.map φ := by
  rw [hφ, Finsupp.mapDomain_support_of_injective φ.injective, Finset.map_eq_image]

/-- If a map of vertices `φ` realizes `e`, it maps a face `σ` of the triangulating complex of
`X` into the subcomplex of `t = e.idxIso s` exactly when `σ` lies in the subcomplex of `s`. -/
theorem map_mem_subcomplex_iff {σ : Finset X.triangulation.ι}
    (hσ : σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex) {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) :
    σ.map φ ∈ Y.subcomplex t ↔ σ ∈ X.subcomplex s := by
  obtain ⟨x, hx, -⟩ := X.exists_support_eq hσ
  rw [← hx, ← support_e_symm_apply_eq_map e hφ, ← Y.stratum_le_iff, ← X.stratum_le_iff,
    stratum_apply, ← h, OrderIso.le_iff_le]

/-- If a map of vertices `φ` realizes `e`, it maps a face `σ` of the triangulating complex of
`X` into the boundary subcomplex of the subcomplex of `t = e.idxIso s` exactly when `σ` lies in
the boundary subcomplex of the subcomplex of `s`. -/
theorem map_mem_pseudomanifoldBoundary_iff {σ : Finset X.triangulation.ι}
    (hσ : σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex) {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) :
    σ.map φ ∈ (Y.subcomplex t).pseudomanifoldBoundary (Y.dim t) ↔
      σ ∈ (X.subcomplex s).pseudomanifoldBoundary (X.dim s) := by
  obtain ⟨x, hx, -⟩ := X.exists_support_eq hσ
  rw [← hx, ← support_e_symm_apply_eq_map e hφ, ← Y.stratum_lt_iff, ← X.stratum_lt_iff,
    stratum_apply, ← h, OrderIso.lt_iff_lt]

/-- A map of vertices that realizes `e`, as a simplicial map of the triangulating complexes. -/
private def vertexSimplicialMap :
    SimplicialMap X.triangulation.K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex where
  toFun := φ
  map_face' σ hσ := by
    obtain ⟨x, hx, -⟩ := X.exists_support_eq hσ
    rw [← hx, ← Finset.map_eq_image, ← support_e_symm_apply_eq_map e hφ]
    exact support_mem _ _

private theorem coe_vertexSimplicialMap : ⇑(vertexSimplicialMap e hφ) = φ :=
  (rfl)

omit hφ in
/-- The pair of polyhedra of the subcomplex of `t` and of its boundary subcomplex in a degree
`n = Y.dim t` is the pair of the closed stratum of `t` and of the lower closed strata. -/
private def polyhedronPairIsoOfDimEq (t : Y.Idx) {n : ℕ} (ht : Y.dim t = n) :
    Y.triangulation.K.realizationPolyhedronPair
        ((Y.subcomplex t).pseudomanifoldBoundary_le (k := n)) ≅
      Y.closedStratumPair t :=
  polyhedronPairIso _ _ (Y.stratum_le_iff · t) fun y ↦ by rw [← ht]; exact Y.stratum_lt_iff y t

/-- Under the identifications of the pairs of closed strata with pairs of polyhedra, the map of
pairs of `e` is the map of pairs of polyhedra of the simplicial map given by `φ`. -/
private theorem realizationPolyhedronPairIso_hom_comp_closedStratumPairHom {s : X.Idx}
    {t : Y.Idx} (h : e.idxIso s = t) (ht : Y.dim t = X.dim s)
    (hM : (X.subcomplex s).map (vertexSimplicialMap e hφ) ≤ Y.subcomplex t)
    (hL : ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)).map (vertexSimplicialMap e hφ) ≤
      (Y.subcomplex t).pseudomanifoldBoundary (X.dim s)) :
    (X.realizationPolyhedronPairIso s).hom ≫ e.closedStratumPairHom h =
      realizationPolyhedronPairMap _ _ _ hM hL ≫ (polyhedronPairIsoOfDimEq t ht).hom := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    closedStratumPairHom_fst_apply, realizationPolyhedronPairIso_hom_fst_apply,
    polyhedronPairIsoOfDimEq, polyhedronPairIso_hom_fst_apply,
    coe_realizationPolyhedronPairMap_fst_apply]
  apply Y.triangulation.e.symm.injective
  apply Subtype.ext
  rw [hφ, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    SimplicialMap.realizationMap_val, coe_vertexSimplicialMap]

omit hφ in
/-- The identification of the orientation module of `t` with singular homology, read in a degree
`n = Y.dim t`, on a relative top cycle of degree `n` moved to degree `Y.dim t`. -/
private theorem orientationEquivSingularHomology_cast (t : Y.Idx) {n : ℕ} (ht : Y.dim t = n)
    (w : (Y.subcomplex t).relativeTopCycles ℤ n) :
    ((Y.closedStratumPair t).singularHomologyCongrDegreeIso
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ht).hom.hom
      (Y.orientationEquivSingularHomology t
        (LinearEquiv.ofEq _ _ (orientation_def t).symm (cast (by rw [ht]) w))) =
      (TopPair.singularHomologyMap (polyhedronPairIsoOfDimEq t ht).hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom
        ((relativeOrderedSimplicialHomologyIsoSingularHomology Y.triangulation.K (ULift.{u} ℤ)
            ((Y.subcomplex t).pseudomanifoldBoundary_le (k := n)) n).hom.hom
          (relativeTopCyclesEquivHomology (Y.subcomplex_le t)
            (fun _ hσ ↦ ht ▸ (Y.isPseudomanifold t).isPure.card_le hσ)
            ((Y.subcomplex t).relativeTopCyclesAddEquiv ULift.ringEquiv.symm n w))) := by
  subst ht
  have hP : polyhedronPairIsoOfDimEq t rfl = Y.realizationPolyhedronPairIso t := by
    refine CategoryTheory.Iso.ext (TopPair.hom_ext_of_fst _ ?_)
    ext x
    apply Subtype.ext
    rw [polyhedronPairIsoOfDimEq, polyhedronPairIso_hom_fst_apply,
      realizationPolyhedronPairIso_hom_fst_apply]
  rw [TopPair.singularHomologyCongrDegreeIso_hom, eqToHom_refl, ModuleCat.hom_id,
    LinearMap.id_apply, orientationEquivSingularHomology_apply, cast_eq, hP]
  rfl

omit hφ in
/-- Moving a relative top cycle of `t` from a degree `n = Y.dim t` to degree `Y.dim t` keeps its
function on finite sets of vertices. -/
private theorem toFinsetFinsupp_cast (t : Y.Idx) {n : ℕ} (ht : Y.dim t = n)
    (w : (Y.subcomplex t).relativeTopCycles ℤ n) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ (Y.dim t)
        (LinearEquiv.ofEq _ _ (orientation_def t).symm
          (cast (by rw [ht]) w) : Y.orientation t).val =
      OrderedSimplicialChain.toFinsetFinsupp ℤ n w.val := by
  subst ht
  rfl

/-- **Transport of orientation modules along a map of vertices.** Let `e : X.Iso Y` be an
isomorphism of cells and `φ` a strictly increasing map of vertices that realizes `e` through the
triangulations: the barycentric coordinates of `e x` are those of `x` pushed forward along `φ`.
Then for `e.idxIso s = t`, the transport of orientation modules along `e` moves, on functions on
finite sets of vertices, the coefficient of each face `σ` of the subcomplex of `s` to the face
`σ.map φ` of the subcomplex of `t`. -/
theorem toFinsetFinsupp_orientationEquiv_apply (hmono : StrictMono φ) {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) (z : X.orientation s) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ (Y.dim t) (e.orientationEquiv h z).val =
      Finsupp.mapDomain (Finset.map φ)
        (OrderedSimplicialChain.toFinsetFinsupp ℤ (X.dim s) z.val) := by
  have hd : Y.dim t = X.dim s := by rw [← h, dim_idxIso]
  have hM : (X.subcomplex s).map (vertexSimplicialMap e hφ) ≤ Y.subcomplex t := by
    rintro _ ⟨σ, hσ, rfl⟩
    dsimp only
    rw [coe_vertexSimplicialMap, ← Finset.map_eq_image]
    exact (map_mem_subcomplex_iff e hφ (X.subcomplex_le s hσ) h).mpr hσ
  have hL : ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)).map (vertexSimplicialMap e hφ) ≤
      (Y.subcomplex t).pseudomanifoldBoundary (X.dim s) := by
    rintro _ ⟨σ, hσ, rfl⟩
    dsimp only
    rw [coe_vertexSimplicialMap, ← Finset.map_eq_image, ← hd]
    exact (map_mem_pseudomanifoldBoundary_iff e hφ
      (X.subcomplex_le s ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s) hσ)) h).mpr hσ
  have hk : ∀ σ ∈ X.subcomplex s, σ.card ≤ X.dim s + 1 :=
    fun _ hσ ↦ (X.isPseudomanifold s).isPure.card_le hσ
  have hk' : ∀ σ ∈ Y.subcomplex t, σ.card ≤ X.dim s + 1 :=
    fun _ hσ ↦ hd ▸ (Y.isPseudomanifold t).isPure.card_le hσ
  set z₀ := LinearEquiv.ofEq _ _ (orientation_def s) z
  set w := relativeTopCyclesMap ℤ hM hL z₀
  have key : e.orientationEquiv h z =
      LinearEquiv.ofEq _ _ (orientation_def t).symm (cast (by rw [hd]) w) := by
    apply (Y.orientationEquivSingularHomology t).injective
    apply (ModuleCat.mono_iff_injective ((Y.closedStratumPair t).singularHomologyCongrDegreeIso
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hd).hom).mp inferInstance
    rw [orientationEquivSingularHomology_orientationEquiv e h rfl hd z, Iso.inv_hom_id_apply,
      orientationEquivSingularHomology_cast t hd w, TopPair.singularHomologyCongrDegreeIso_hom,
      eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, orientationEquivSingularHomology_apply,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← TopPair.singularHomologyMap_comp,
      realizationPolyhedronPairIso_hom_comp_closedStratumPairHom e hφ h hd hM hL,
      TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    refine congrArg (ModuleCat.Hom.hom _) ?_
    rw [relativeTopCyclesAddEquiv_relativeTopCyclesMap,
      relativeTopCyclesEquivHomology_relativeTopCyclesMap (X.subcomplex_le s)
        (Y.subcomplex_le t) hk hk' (g := vertexSimplicialMap e hφ)]
    have hnat := congrArg (fun f ↦ ModuleCat.Hom.hom f
        (relativeTopCyclesEquivHomology (X.subcomplex_le s) hk
          ((X.subcomplex s).relativeTopCyclesAddEquiv ULift.ringEquiv.symm (X.dim s) z₀)))
      (relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality (ULift.{u} ℤ)
        (vertexSimplicialMap e hφ) ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s))
        ((Y.subcomplex t).pseudomanifoldBoundary_le (k := X.dim s)) hM hL (X.dim s))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    exact hnat.symm
  rw [key, toFinsetFinsupp_cast t hd w]
  refine (toFinsetFinsupp_relativeTopCyclesMap_apply (fun _ _ ↦ hmono.strictMonoOn _) hM hL
    z₀).trans ?_
  rw [funext fun σ ↦ (Finset.map_eq_image φ σ).symm]
  simp only [z₀, LinearEquiv.coe_ofEq_apply]

end Iso

end PLCell

end SymplecticGeometry

end
