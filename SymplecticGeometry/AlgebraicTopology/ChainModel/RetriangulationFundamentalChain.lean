/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic

/-!
# The fundamental chains of a cell for a compatible retriangulation

Let `r` be a retriangulation of the triangulation of a cell `X` that is compatible with its strata
(`hr : X.IsCompatible r`), and let `hr.toPLCell` be the cell `X` triangulated by `r`
(`SymplecticGeometry.PLCell.IsCompatible.toPLCell`). The orientation module of a stratum `s` of
`X` is made of chains of the triangulation of `X`, not of `r`; it is carried to the orientation
module of `s` in `hr.toPLCell` by the transport along the isomorphism of cells
`hr.isoToPLCell`, which is the identity on points and on strata
(`SymplecticGeometry.PLCell.Iso.orientationEquiv`). The **fundamental chain of `s` for `r`**,
`SymplecticGeometry.PLCell.IsCompatible.fundamentalChain hr s`, is this transport followed by the
fundamental chain of `s` in `hr.toPLCell` (`SymplecticGeometry.PLCell.fundamentalChain`): a
`ℤ`-linear map from `X.orientation s` to the ordered simplicial chains, in degree `X.dim s`, of
the vertex scheme of `r.complex`.

It is injective, its chains are supported on the stratum subcomplex of `r` at `s`, the
simplices of `r` in the closed stratum of `s`, and it satisfies the boundary formula of
`SymplecticGeometry.PLCell.boundary_fundamentalChain` with the incidence maps of `X`, since the
transport commutes with the incidence maps
(`SymplecticGeometry.PLCell.Iso.orientationEquiv_incidence`).

The affine singular chain of the fundamental chain of `z` for `r`, moved to the closed stratum of
`s` by the triangulation homeomorphism of `r`, is
`SymplecticGeometry.PLCell.IsCompatible.fundamentalSingularChainOn hr s z`. It is the fundamental
singular chain in the closed stratum of `hr.toPLCell`, so it is a relative cycle of
`X.closedStratumPair s` whose class is the orientation class of its transport in `hr.toPLCell`
(`SymplecticGeometry.PLCell.homologyπ_fundamentalSingularChainOn`). The map of pairs of closed
strata of `hr.isoToPLCell` is the identity, so the naturality of the orientation classes under
isomorphisms of cells
(`SymplecticGeometry.PLCell.Iso.orientationEquivSingularHomology_orientationEquiv`) shows that
this class is `X.orientationEquivSingularHomology s z`, the class of the fundamental singular
chain of `z` in `X`: the two chains are homologous relative to the strata below `s`.

For the trivial retriangulation `default`, the coordinate complex of the triangulation of `X`,
the isomorphism `hr.isoToPLCell` is realized in barycentric coordinates by the map of vertices
`v ↦ Pi.single v 1`, which is increasing for the order of `default`. So the fundamental chain of
`z` for `default`, read as a function on finite sets of vertices, is that of `z` with each face
`σ` replaced by its image under this map
(`SymplecticGeometry.PLCell.IsCompatible.toFinsetFinsupp_fundamentalChain_default`).

At a stratum `s` of dimension `0`, the subcomplex of `s` is one vertex `v`, the stratum subcomplex
of `r` at `s` is the vertex of `r` at `Pi.single v 1`, and the closed stratum of `s` is a point.
No map of vertices realizes `hr.isoToPLCell` in general, but on that point the constant map to
the vertex of `r` does, and that suffices for the transport of orientation modules
(`SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply_of_subcomplex_eq_simplex`).
So the fundamental chain of `z` for `r` has the coefficient of `{v}` in `z` on that vertex
(`SymplecticGeometry.PLCell.IsCompatible.toFinsetFinsupp_fundamentalChain_of_dim_eq_zero`).

## Main definitions

* `SymplecticGeometry.PLCell.IsCompatible.fundamentalChain`: the fundamental chain of a stratum
  for a compatible retriangulation.
* `SymplecticGeometry.PLCell.IsCompatible.fundamentalSingularChainOn`: its affine singular chain,
  as a singular chain of the closed stratum.

## Main results

* `SymplecticGeometry.PLCell.IsCompatible.fundamentalChain_injective`: it is injective.
* `SymplecticGeometry.PLCell.IsCompatible.fundamentalChain_mem_supportedOn`: it is supported on
  the stratum subcomplex of `r` at `s`.
* `SymplecticGeometry.PLCell.IsCompatible.boundary_fundamentalChain`: its boundary is the sum of
  the fundamental chains for `r` of the images of `z` under the incidence maps of `X` to the
  strata of codimension one.
* `IsCompatible.orientationEquivSingularHomology_isoToPLCell_orientationEquiv`:
  the transport of `z` to `hr.toPLCell` has the singular class of `z`.
* `SymplecticGeometry.PLCell.IsCompatible.d_singularChainComplexπ_fundamentalSingularChainOn`,
  `SymplecticGeometry.PLCell.IsCompatible.homologyπ_fundamentalSingularChainOn`: that singular
  chain is a relative cycle of `X.closedStratumPair s`, whose class is
  `X.orientationEquivSingularHomology s z`.
* `IsCompatible.homologyπ_fundamentalSingularChainOn_eq_homologyπ_fundamentalSingularChainOn`:
  it is homologous, relative to the strata below `s`, to the fundamental singular chain of `z`.
* `SymplecticGeometry.PLCell.IsCompatible.toFinsetFinsupp_fundamentalChain_default`: for the
  trivial retriangulation, the fundamental chain of `z`, on finite sets of vertices, is the chain
  of `z` with each vertex `v` replaced by `Pi.single v 1`.
* `SymplecticGeometry.PLCell.IsCompatible.toFinsetFinsupp_fundamentalChain_of_dim_eq_zero`: at a
  stratum of dimension `0` with vertex `v`, the fundamental chain of `z`, on finite sets of
  vertices, is the coefficient of `{v}` in `z` at the vertex `Pi.single v 1` of `r`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, the chains of
  cells in the proof of Lemma 8.7.4
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.OrderedSimplicialChain

namespace SymplecticGeometry

namespace PLCell

namespace IsCompatible

universe u

variable {X : PLCell.{u}} {r : X.triangulation.Retriangulation} (hr : X.IsCompatible r)

/-- The **fundamental chain** of a stratum `s` of a cell `X` for a compatible retriangulation `r`:
the transport of `X.orientation s` to the orientation module of `s` in the cell triangulated by
`r`, along the isomorphism `hr.isoToPLCell`, followed by the fundamental chain of `s` in that
cell. Its values are ordered simplicial chains, in degree `X.dim s`, of the vertex scheme of
`r.complex`. -/
def fundamentalChain (s : X.Idx) :
    X.orientation s →ₗ[ℤ] OrderedSimplicialChain hr.toPLCell.triangulation.K ℤ (X.dim s) :=
  hr.toPLCell.fundamentalChain s ∘ₗ
    (hr.isoToPLCell.orientationEquiv (t := s) (by simp)).toLinearMap

theorem fundamentalChain_def (s : X.Idx) :
    hr.fundamentalChain s =
      hr.toPLCell.fundamentalChain s ∘ₗ
        (hr.isoToPLCell.orientationEquiv (t := s) (by simp)).toLinearMap :=
  (rfl)

theorem fundamentalChain_apply (s : X.Idx) (z : X.orientation s) :
    hr.fundamentalChain s z =
      hr.toPLCell.fundamentalChain s (hr.isoToPLCell.orientationEquiv (t := s) (by simp) z) :=
  (rfl)

/-- The fundamental chain for a compatible retriangulation is injective. -/
theorem fundamentalChain_injective (s : X.Idx) : Function.Injective (hr.fundamentalChain s) :=
  (PLCell.fundamentalChain_injective (X := hr.toPLCell) s).comp (LinearEquiv.injective _)

/-- The fundamental chain of a stratum `s` for a compatible retriangulation `r` is supported on
the stratum subcomplex of `r` at `s`: the simplices of `r` whose closed simplices lie in the
closed stratum of `s`. -/
theorem fundamentalChain_mem_supportedOn (s : X.Idx) (z : X.orientation s) :
    hr.fundamentalChain s z ∈
      supportedOn hr.toPLCell.triangulation.K ℤ (stratumSubcomplex r s) (X.dim s) :=
  PLCell.fundamentalChain_mem_supportedOn (X := hr.toPLCell) s _

/-- The **boundary formula** of the fundamental chain for a compatible retriangulation: for a
stratum `s` of dimension `n + 1`, the boundary of the fundamental chain of `z` for `r` is the sum,
over the strata `t < s` of dimension `n`, of the fundamental chains for `r` of the images of `z`
under the incidence maps of `X` from `s` to `t`. The degrees are moved to `n + 1` and `n` by
`LinearEquiv.cast`, as in `PLCell.boundary_fundamentalChain`. -/
theorem boundary_fundamentalChain {s : X.Idx} {n : ℕ} (hn : X.dim s = n + 1)
    (z : X.orientation s) :
    boundary ℤ n (LinearEquiv.cast (R := ℤ)
        (M := OrderedSimplicialChain hr.toPLCell.triangulation.K ℤ) hn
        (hr.fundamentalChain s z)) =
      ∑ᶠ t : {t // t < s ∧ X.dim t = n},
        LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain hr.toPLCell.triangulation.K ℤ)
          t.prop.2
          (hr.fundamentalChain t.val (X.incidence t.prop.1 (hn.trans (by rw [t.prop.2])) z)) := by
  rw [fundamentalChain_apply, PLCell.boundary_fundamentalChain (X := hr.toPLCell) hn]
  refine finsum_congr fun t => ?_
  rw [fundamentalChain_apply, Iso.orientationEquiv_incidence]

/-! ### The singular class of the fundamental chain for a compatible retriangulation -/

/-- The map of pairs of closed strata induced by the isomorphism from `X` to the cell triangulated
by a compatible retriangulation is the identity. -/
@[simp]
theorem closedStratumPairHom_isoToPLCell (s : X.Idx) (h : hr.isoToPLCell.idxIso s = s) :
    hr.isoToPLCell.closedStratumPairHom h = 𝟙 (X.closedStratumPair s) := by
  refine TopPair.ofInclusion_hom_ext fun x ↦ ?_
  rw [Iso.closedStratumPairHom_fst_apply, ← hom_def hr.isoToPLCell, isoToPLCell_apply,
    TopPair.Hom.fst_id, TopCat.id_app]

/-- The **fundamental singular chain of `s` for `r` in its closed stratum**: the singular chain
of the closed stratum `X.stratum ⁻¹' Iic s`, with coefficients in `ULift ℤ`, whose singular
simplices are the affine singular simplices of the cells of the fundamental chain of `z` for `r`
(`SymplecticGeometry.PLCell.IsCompatible.fundamentalChain`), moved to the closed stratum by the
triangulation homeomorphism of `r`. It is the fundamental singular chain in its closed stratum of
the cell triangulated by `r`, after the transport of orientation modules along
`hr.isoToPLCell`. -/
def fundamentalSingularChainOn (s : X.Idx) :
    X.orientation s →ₗ[ℤ] ((TopCat.toSSet.obj (X.closedStratumPair s).fst).chainComplex
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).X (X.dim s) :=
  hr.toPLCell.fundamentalSingularChainOn s ∘ₗ
    (hr.isoToPLCell.orientationEquiv (t := s) (by simp)).toLinearMap

theorem fundamentalSingularChainOn_def (s : X.Idx) :
    hr.fundamentalSingularChainOn s =
      hr.toPLCell.fundamentalSingularChainOn s ∘ₗ
        (hr.isoToPLCell.orientationEquiv (t := s) (by simp)).toLinearMap :=
  (rfl)

theorem fundamentalSingularChainOn_apply (s : X.Idx) (z : X.orientation s) :
    hr.fundamentalSingularChainOn s z =
      hr.toPLCell.fundamentalSingularChainOn s
        (hr.isoToPLCell.orientationEquiv (t := s) (by simp) z) :=
  (rfl)

/-- The fundamental singular chain of `s` for `r` in its closed stratum is the image, under the
map of singular chains of the triangulation homeomorphism of `r` from the polyhedron of the
stratum subcomplex of `r` at `s` to the closed stratum, of the affine singular chain of the
fundamental chain of `z` for `r`, with its coefficients moved from `ℤ` to `ULift ℤ`. -/
theorem fundamentalSingularChainOn_eq (s : X.Idx) (z : X.orientation s) :
    hr.fundamentalSingularChainOn s z =
      (((singularChains (ULift.{u} ℤ)).map
        (TopPair.Hom.fst (hr.toPLCell.realizationPolyhedronPairIso s).hom)).f (X.dim s)).hom
        (((affineSingularChainMapOn hr.toPLCell.triangulation.K (ULift.{u} ℤ)
          (stratumSubcomplex r s)).f (X.dim s)).hom
          ⟨Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom (map_zero _)
              (hr.fundamentalChain s z),
            (mapRange_mem_supportedOn_iff
              (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).injective).mpr
              (hr.fundamentalChain_mem_supportedOn s z)⟩) :=
  PLCell.fundamentalSingularChainOn_apply (X := hr.toPLCell) s _

/-- The fundamental singular chain of `s` for `r` in its closed stratum is a **relative cycle** of
`X.closedStratumPair s`. -/
theorem d_singularChainComplexπ_fundamentalSingularChainOn (s : X.Idx) (z : X.orientation s)
    (j : ℕ) :
    (((X.closedStratumPair s).singularChainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).d (X.dim s) j).hom
      ((((X.closedStratumPair s).singularChainComplexπ
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f (X.dim s)).hom
        (hr.fundamentalSingularChainOn s z)) = 0 :=
  PLCell.d_singularChainComplexπ_fundamentalSingularChainOn (X := hr.toPLCell) s _ j

/-- The transport of `z : X.orientation s` along `hr.isoToPLCell` to the orientation module of `s`
in `hr.toPLCell` has the same class as `z` in the singular homology of `X.closedStratumPair s`. -/
theorem orientationEquivSingularHomology_isoToPLCell_orientationEquiv (s : X.Idx)
    (z : X.orientation s) :
    hr.toPLCell.orientationEquivSingularHomology s
        (hr.isoToPLCell.orientationEquiv (t := s) (by simp) z) =
      X.orientationEquivSingularHomology s z := by
  have h := Iso.orientationEquivSingularHomology_orientationEquiv hr.isoToPLCell (t := s)
    (by simp) rfl rfl z
  rw [closedStratumPairHom_isoToPLCell, TopPair.singularHomologyMap_id] at h
  simp only [TopPair.singularHomologyCongrDegreeIso_hom, TopPair.singularHomologyCongrDegreeIso_inv,
    eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply] at h
  exact h

/-- **The fundamental chain for a compatible retriangulation represents the orientation class.**
The class in the singular homology of `X.closedStratumPair s` of the relative cycle given by the
fundamental singular chain of `z` for `r` in the closed stratum of `s` is the image of `z` under
`SymplecticGeometry.PLCell.orientationEquivSingularHomology`. -/
theorem homologyπ_fundamentalSingularChainOn (s : X.Idx) (z : X.orientation s) :
    (((X.closedStratumPair s).singularChainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).homologyπ (X.dim s)).hom
      (HomologicalComplex.moduleCatCyclesMk _
        ((((X.closedStratumPair s).singularChainComplexπ
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f (X.dim s)).hom
          (hr.fundamentalSingularChainOn s z)) _ rfl
        (hr.d_singularChainComplexπ_fundamentalSingularChainOn s z _)) =
      X.orientationEquivSingularHomology s z := by
  have h := PLCell.homologyπ_fundamentalSingularChainOn (X := hr.toPLCell) s
    (hr.isoToPLCell.orientationEquiv (t := s) (by simp) z)
  exact h.trans (hr.orientationEquivSingularHomology_isoToPLCell_orientationEquiv s z)

/-- The fundamental singular chain of `s` for `r` and the fundamental singular chain of `s`, both
in the closed stratum of `s`, are **homologous relative to the strata below `s`**: as relative
cycles of `X.closedStratumPair s`, they have the same class in singular homology. -/
theorem homologyπ_fundamentalSingularChainOn_eq_homologyπ_fundamentalSingularChainOn (s : X.Idx)
    (z : X.orientation s) :
    (((X.closedStratumPair s).singularChainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).homologyπ (X.dim s)).hom
      (HomologicalComplex.moduleCatCyclesMk _
        ((((X.closedStratumPair s).singularChainComplexπ
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f (X.dim s)).hom
          (hr.fundamentalSingularChainOn s z)) _ rfl
        (hr.d_singularChainComplexπ_fundamentalSingularChainOn s z _)) =
    (((X.closedStratumPair s).singularChainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).homologyπ (X.dim s)).hom
      (HomologicalComplex.moduleCatCyclesMk _
        ((((X.closedStratumPair s).singularChainComplexπ
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f (X.dim s)).hom
          (X.fundamentalSingularChainOn s z)) _ rfl
        (PLCell.d_singularChainComplexπ_fundamentalSingularChainOn s z _)) := by
  rw [homologyπ_fundamentalSingularChainOn, PLCell.homologyπ_fundamentalSingularChainOn]

/-! ### The trivial retriangulation -/

open OrderedTriangulation.Retriangulation in
/-- **The fundamental chain for the trivial retriangulation.** As a function on finite sets of
vertices, the fundamental chain of `z` for the trivial retriangulation `default`, the coordinate
complex of the triangulation of `X`, is the function of `z` moved along the map of vertices
`v ↦ Pi.single v 1` (`OrderedTriangulation.Retriangulation.defaultVerticesOrderIso`): the
coefficient of each face `σ` of the subcomplex of `s` goes to the face of the vectors
`Pi.single v 1` for `v ∈ σ`. -/
theorem toFinsetFinsupp_fundamentalChain_default (s : X.Idx) (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.dim s) ((isCompatible_default (X := X)).fundamentalChain s z) =
      Finsupp.mapDomain (Finset.map defaultVerticesOrderIso.toEmbedding)
        (toFinsetFinsupp ℤ (X.dim s) z.val) := by
  rw [fundamentalChain_apply]
  refine (PLCell.toFinsetFinsupp_fundamentalChain (X := isCompatible_default.toPLCell) s _).trans
    (Iso.toFinsetFinsupp_orientationEquiv_apply _ (fun x ↦ ?_)
      (fun _ _ ↦ defaultVerticesOrderIso.strictMono.strictMonoOn _) _ z)
  rw [← hom_def isCompatible_default.isoToPLCell, isoToPLCell_apply]
  exact coe_default_e_symm_apply x


/-! ### Strata of dimension zero -/

open OrderedTriangulation.Retriangulation (Vertex) in
/-- **The fundamental chain for a compatible retriangulation at a stratum of dimension zero.** Let
`s` be a stratum of dimension `0` whose subcomplex has the face `{v}`, so that it is the single
vertex `v`, and let `w` be the vertex of `r` at the point `Pi.single v 1`. Such a vertex exists,
since `r.complex` subdivides the coordinate complex, whose vertices are the points
`Pi.single v 1` (`OrderedTriangulation.Retriangulation.single_mem_vertices`). As a function on
finite sets of vertices, the fundamental chain of `z` for `r` is the single function at `{w}` with
the coefficient of `{v}` in `z`. -/
theorem toFinsetFinsupp_fundamentalChain_of_dim_eq_zero {s : X.Idx} (hs : X.dim s = 0)
    {v : X.triangulation.ι} (hv : {v} ∈ X.subcomplex s) {w : Vertex r.complex}
    (hw : w.val = Pi.single v 1) (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.dim s) (hr.fundamentalChain s z) =
      Finsupp.single {w} (toFinsetFinsupp ℤ (X.dim s) z.val {v}) := by
  rw [fundamentalChain_apply]
  refine (PLCell.toFinsetFinsupp_fundamentalChain (X := hr.toPLCell) s _).trans
    (Iso.toFinsetFinsupp_orientationEquiv_apply_of_subcomplex_eq_simplex _ _
      ((hs ▸ X.isPseudomanifold s :
        (X.subcomplex s).IsPseudomanifold 0).eq_simplex_of_singleton_mem hv)
      ((hs ▸ hr.isPseudomanifold_stratumSubcomplex s :
        (stratumSubcomplex r s).IsPseudomanifold 0).eq_simplex_of_singleton_mem
          (singleton_mem_stratumSubcomplex hv hw)) z)

end IsCompatible

end PLCell

end SymplecticGeometry

end
