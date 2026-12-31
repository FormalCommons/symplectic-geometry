/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import SymplecticGeometry.Algebra.Category.ModuleCat.RestrictScalars
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffinePairHomology
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopHomology
import SymplecticGeometry.Topology.PL.Triangulation.SingularChain
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# The fundamental chains of the strata of a cell

Let `s` be a stratum of a cell `X` (`SymplecticGeometry.PLCell`). An element `z` of the orientation
module `X.orientation s` is an ordered simplicial chain of degree `X.dim s` of the complex
`addSingletons ι (X.subcomplex s)` on the vertices of `X`. Its **fundamental chain**
`SymplecticGeometry.PLCell.fundamentalChain X s z` is the same chain read in the triangulating
complex `X.triangulation.K` of the whole cell: the image of `z` under the inclusion of complexes,
which sends each cell to the cell with the same vertices. It is supported on the subcomplex of
`s`, and as a function on finite sets of vertices
(`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`) it is the function of `z`.

Its boundary is the sum, over the strata `t < s` of dimension one less, of the fundamental chains
of the images of `z` under the incidence maps `SymplecticGeometry.PLCell.incidence`
(`SymplecticGeometry.PLCell.boundary_fundamentalChain`). On functions on finite sets of vertices
the boundary is the face operator `TauCeti.IntervalDiagram.flagFaceSum`, the incidence map from
`s` to `t` is the part of `∂z` on the faces of `t`, and every face of `∂z` lies on exactly one
stratum of codimension one in `s`
(`SymplecticGeometry.PLCell.sum_filter_flagFaceSum_toFinsetFinsupp`). For a stratum of dimension
`0` there is nothing to state: the boundary goes from degree `n + 1` to degree `n`, and chains of
degree `0` are cycles.

The **fundamental singular chain** `SymplecticGeometry.PLCell.fundamentalSingularChain X s z` is
the image of the fundamental chain, with coefficients moved to `ULift ℤ`, under the singular
chain map of the triangulation of `X`
(`SymplecticGeometry.OrderedTriangulation.singularChainMap`): each cell goes to its affine
singular simplex in the realization of `X.triangulation.K` (`TauCeti.affineSingularChainLinearMap`),
moved to `X` along the triangulation homeomorphism. `ULift ℤ`, the
integers in the universe of `X`, are the coefficients that
`SymplecticGeometry.PLCell.orientationEquivSingularHomology` uses. It satisfies the same boundary
formula (`SymplecticGeometry.PLCell.d_fundamentalSingularChain`), since the change of
coefficients (`TauCeti.orderedSimplicialChainComplexCoeffMap`) and the singular chain map are
maps of chain complexes.

The fundamental chains of the strata `t` in these formulas are taken in `X` itself, not in the
face `X.face t`. The cells of the fundamental chain of `t` lie in the subcomplex of `t`
(`SymplecticGeometry.PLCell.fundamentalChain_mem_supportedOn`), which triangulates the closed
stratum of `t`, the underlying space of `X.face t`; the orientation module of the top stratum of
`X.face t` is identified with that of `t` by `SymplecticGeometry.PLCell.faceOrientationEquiv`.

The fundamental singular chain comes from a singular chain of the closed stratum
`X.stratum ⁻¹' Iic s`, `SymplecticGeometry.PLCell.fundamentalSingularChainOn X s z`: the affine
singular chain of the fundamental chain in the polyhedron of the subcomplex of `s`, moved to the
closed stratum by the triangulation homeomorphism
(`SymplecticGeometry.PLCell.map_fundamentalSingularChainOn`). It is a relative cycle of the pair
`X.closedStratumPair s`
(`SymplecticGeometry.PLCell.d_singularChainComplexπ_fundamentalSingularChainOn`), and its
relative singular homology class is `X.orientationEquivSingularHomology s z`
(`SymplecticGeometry.PLCell.homologyπ_fundamentalSingularChainOn`). The proof reads the
comparison of relative simplicial and singular homology on classes of relative cycles
(`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap`): it sends the
class of `z` to the class of its relative affine singular chain.

These are the chains of cells that the comparison of the chain models with singular chains uses.
Nothing here is specific to circle actions; it is part of the general chain-model infrastructure.

## Main definitions

* `SymplecticGeometry.PLCell.fundamentalChain`: the fundamental chain of a stratum, an ordered
  simplicial chain of the triangulating complex.
* `SymplecticGeometry.PLCell.fundamentalSingularChain`: the fundamental singular chain of a
  stratum, a singular chain of the cell.
* `SymplecticGeometry.PLCell.fundamentalSingularChainOn`: the same chain as a singular chain of
  the closed stratum.

## Main results

* `SymplecticGeometry.PLCell.toFinsetFinsupp_fundamentalChain`: as a function on finite sets of
  vertices, the fundamental chain of `z` is the function of `z`.
* `SymplecticGeometry.PLCell.fundamentalChain_mem_supportedOn`: it is supported on the subcomplex
  of the stratum.
* `SymplecticGeometry.PLCell.boundary_fundamentalChain`,
  `SymplecticGeometry.PLCell.d_fundamentalSingularChain`: the boundary of the fundamental chain,
  simplicial or singular, of `z` is the sum of the fundamental chains of the images of `z` under
  the incidence maps to the strata of codimension one.
* `SymplecticGeometry.PLCell.fundamentalChain_circleOrientation`: the fundamental chain of the
  standard generator of the model circle is `[0,1] + [1,2] - [0,2]`, with the edges
  `AbstractSimplicialComplex.RealizationCell.edge`.
* `SymplecticGeometry.PLCell.d_circle_fundamentalSingularChain`: the fundamental singular chain
  of the model circle is a cycle, and so is its image under any continuous map
  (`SymplecticGeometry.PLCell.singularChains_d_map_fundamentalSingularChain`).
* `SymplecticGeometry.PLCell.map_fundamentalSingularChainOn`: the fundamental singular chain comes
  from a singular chain of the closed stratum.
* `SymplecticGeometry.PLCell.d_singularChainComplexπ_fundamentalSingularChainOn`,
  `SymplecticGeometry.PLCell.homologyπ_fundamentalSingularChainOn`: that chain is a relative
  cycle of `X.closedStratumPair s`, whose class is `X.orientationEquivSingularHomology s z`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, the chains of
  cells in the proof of Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the map from simplicial to singular
  chains
-/

public section

noncomputable section

open CategoryTheory Finset PreAbstractSimplicialComplex TauCeti TauCeti.OrderedSimplicialChain
  AbstractSimplicialComplex Set

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-! ### The fundamental chain -/

/-- The **fundamental chain** of a stratum `s` of a cell `X`: the linear map that sends `z` in the
orientation module of `s`, a chain of `addSingletons ι (X.subcomplex s)`, to the same chain in the
triangulating complex of `X`, its image under the inclusion of complexes. -/
def fundamentalChain (s : X.Idx) :
    X.orientation s →ₗ[ℤ] OrderedSimplicialChain X.triangulation.K ℤ (X.dim s) :=
  OrderedSimplicialChain.map ℤ
      (SimplicialMap.inclusion (addSingletons_le_iff.mpr (X.subcomplex_le s))) (X.dim s) ∘ₗ
    (X.orientation s).subtype

variable {X}

theorem fundamentalChain_def (s : X.Idx) :
    X.fundamentalChain s =
      OrderedSimplicialChain.map ℤ
          (SimplicialMap.inclusion (addSingletons_le_iff.mpr (X.subcomplex_le s))) (X.dim s) ∘ₗ
        (X.orientation s).subtype :=
  (rfl)

theorem fundamentalChain_apply (s : X.Idx) (z : X.orientation s) :
    X.fundamentalChain s z =
      OrderedSimplicialChain.map ℤ
        (SimplicialMap.inclusion (addSingletons_le_iff.mpr (X.subcomplex_le s))) (X.dim s) z.val :=
  (rfl)

/-- As a function on finite sets of vertices, the fundamental chain of `z` is the function of
`z`. -/
@[simp]
theorem toFinsetFinsupp_fundamentalChain (s : X.Idx) (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.dim s) (X.fundamentalChain s z) = toFinsetFinsupp ℤ (X.dim s) z.val := by
  rw [fundamentalChain_apply, toFinsetFinsupp_map_inclusion]

/-- The fundamental chain of `z` vanishes, as a function on finite sets of vertices, off the
faces of the subcomplex of `s` with `X.dim s + 1` vertices. -/
theorem toFinsetFinsupp_fundamentalChain_apply_eq_zero {s : X.Idx} (z : X.orientation s)
    {t : Finset X.triangulation.ι} (ht : ¬(t ∈ X.subcomplex s ∧ t.card = X.dim s + 1)) :
    toFinsetFinsupp ℤ (X.dim s) (X.fundamentalChain s z) t = 0 := by
  rw [toFinsetFinsupp_fundamentalChain]
  exact Finsupp.notMem_support_iff.mp fun h =>
    ht (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z h)

/-- The fundamental chain is injective. -/
theorem fundamentalChain_injective (s : X.Idx) : Function.Injective (X.fundamentalChain s) :=
  (OrderedSimplicialChain.map_injective_of_injective ℤ (X.dim s)
    (SimplicialMap.inclusion_injective _)).comp Subtype.val_injective

/-- The fundamental chain of a stratum is supported on the subcomplex of the stratum. -/
theorem fundamentalChain_mem_supportedOn (s : X.Idx) (z : X.orientation s) :
    X.fundamentalChain s z ∈ supportedOn X.triangulation.K ℤ (X.subcomplex s) (X.dim s) :=
  map_inclusion_mem_supportedOn_of_mem_relativeTopCycles _ ((orientation_def s).le z.property)

/-- The **boundary formula** of the fundamental chain: for a stratum `s` of dimension `n + 1`,
the boundary of the fundamental chain of `z` is the sum, over the strata `t < s` of dimension `n`,
of the fundamental chains of the images of `z` under the incidence maps from `s` to `t`. The
degree of the fundamental chain of `s` is moved from `X.dim s` to `n + 1`, and that of `t` from
`X.dim t` to `n`, by `LinearEquiv.cast`. -/
theorem boundary_fundamentalChain {s : X.Idx} {n : ℕ} (hn : X.dim s = n + 1)
    (z : X.orientation s) :
    boundary ℤ n (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain X.triangulation.K ℤ) hn
        (X.fundamentalChain s z)) =
      ∑ᶠ t : {t // t < s ∧ X.dim t = n},
        LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain X.triangulation.K ℤ) t.prop.2
          (X.fundamentalChain t.val (X.incidence t.prop.1 (hn.trans (by rw [t.prop.2])) z)) := by
  classical
  let := Fintype.ofFinite {t // t < s ∧ X.dim t = n}
  rw [finsum_eq_sum_of_fintype]
  refine toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_boundary, toFinsetFinsupp_cast, toFinsetFinsupp_fundamentalChain, map_sum]
  simp_rw [toFinsetFinsupp_cast, toFinsetFinsupp_fundamentalChain, toFinsetFinsupp_incidence]
  rw [sum_filter_flagFaceSum_toFinsetFinsupp (fun _ ht => ht.1), eq_comm,
    Finsupp.filter_eq_self_iff]
  -- Every face of `∂z` lies on a stratum below `s` of dimension `n`.
  intro σ hσ
  have hσF := Finsupp.mem_support_iff.mpr hσ
  have hz := mem_relativeTopCycles_iff_toFinsetFinsupp.mp ((orientation_def s).le z.property)
  have hσc := (mem_and_card_of_mem_support_flagFaceSum _ hσF).2
  obtain ⟨t, ⟨hts, hσt⟩, -⟩ := X.existsUnique_lt_mem_subcomplex (hz.2 σ hσF) hσc
  have hdim := X.dim_add_one_eq_of_lt_of_mem_subcomplex hts hσt hσc
  exact ⟨⟨t, hts, by omega⟩, hσt⟩

/-- The fundamental chain of the standard generator `circleOrientation` of the orientation module
of the model circle is `[0,1] + [1,2] - [0,2]`, read in the triangulating complex
`circle.triangulation.K`. -/
theorem fundamentalChain_circleOrientation :
    circle.fundamentalChain ⊤ circleOrientation =
      Finsupp.single (RealizationCell.edge (a := 0) (b := 1)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 +
        Finsupp.single (RealizationCell.edge (a := 1) (b := 2)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 -
        Finsupp.single (RealizationCell.edge (a := 0) (b := 2)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 := by
  refine OrderedSimplicialChain.toFinsetFinsupp_injective ?_
  simp [toFinsetFinsupp_circleOrientation, OrderedSimplicialChain.toFinsetFinsupp_single]

/-! ### The fundamental singular chain -/

/-- The chain map from the ordered simplicial chains of the triangulating complex of `X` with
coefficients in `ℤ` to the singular chains of `X` with coefficients in `ULift ℤ`, seen as complexes
of `ℤ`-modules: the change of coefficients along `ℤ ≃+* ULift ℤ`
(`TauCeti.orderedSimplicialChainComplexCoeffMap`), followed by the singular chain map of the
triangulation (`SymplecticGeometry.OrderedTriangulation.singularChainMap`). -/
private def toSingularChainMap :
    orderedSimplicialChainComplex X.triangulation.K ℤ ⟶
      ((ModuleCat.restrictScalars
          (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom).mapHomologicalComplex _).obj
        ((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)) :=
  orderedSimplicialChainComplexCoeffMap X.triangulation.K
      (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom ≫
    ((ModuleCat.restrictScalars
        (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom).mapHomologicalComplex _).map
      (X.triangulation.singularChainMap (ULift.{u} ℤ))

/-- The singular chains of `X` with coefficients in `ULift ℤ` given by the ordered simplicial
chains of its triangulating complex: the chain map `toSingularChainMap` in degree `k`, read on
ordered chains. -/
private def toSingularChain (k : ℕ) :
    OrderedSimplicialChain X.triangulation.K ℤ k →+
      ((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).X k :=
  (eqToHom (orderedSimplicialChainComplex_X ℤ k).symm ≫
    (toSingularChainMap (X := X)).f k).hom.toAddMonoidHom

private theorem toSingularChain_apply (k : ℕ) (y : OrderedSimplicialChain X.triangulation.K ℤ k) :
    toSingularChain k y =
      (eqToHom (orderedSimplicialChainComplex_X (ULift.{u} ℤ) k).symm ≫
          (X.triangulation.singularChainMap (ULift.{u} ℤ)).f k).hom
        (Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom
          (map_zero _) y) := by
  have h : eqToHom (orderedSimplicialChainComplex_X ℤ k).symm ≫ (toSingularChainMap (X := X)).f k =
      ModuleCat.semilinearMapAddEquiv _ _ _
          (Finsupp.mapRange.linearMap
            (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom.toSemilinearMap) ≫
        (ModuleCat.restrictScalars _).map
          (eqToHom (orderedSimplicialChainComplex_X (ULift.{u} ℤ) k).symm ≫
            (X.triangulation.singularChainMap (ULift.{u} ℤ)).f k) := by
    rw [toSingularChainMap, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      ← eqToHom_comp_orderedSimplicialChainComplexCoeffMap_f_comp_assoc, Functor.map_comp,
      ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hy := congrArg (fun g ↦ g.hom y) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hy
  rw [ModuleCat.hom_semilinearMapAddEquiv_apply] at hy
  -- `hy` is the claim: `toSingularChain k` is by definition the left side of `hy`, and the
  -- restriction of scalars has the carrier of the singular chains.
  exact hy

/-- The singular chains of the ordered chains commute with the boundaries. -/
private theorem d_toSingularChain {k n : ℕ} (h : k = n + 1)
    (y : OrderedSimplicialChain X.triangulation.K ℤ k) :
    (((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).d k n).hom (toSingularChain k y) =
      toSingularChain n (boundary ℤ n
        (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain X.triangulation.K ℤ) h y)) := by
  subst h
  rw [LinearEquiv.cast_refl_apply]
  have hd := congrArg (fun g ↦ g.hom y)
    (eqToHom (orderedSimplicialChainComplex_X ℤ (n + 1)).symm ≫=
      (toSingularChainMap (X := X)).comm (n + 1) n)
  rw [orderedSimplicialChainComplex_d, Functor.mapHomologicalComplex_obj_d, Category.assoc,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hd
  simp only [← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom] at hd
  -- `hd` is the claim: `toSingularChain` is by definition read off `toSingularChainMap`, and the
  -- restriction of scalars has the carrier of the singular chains.
  exact hd

variable (X) in
/-- The **fundamental singular chain** of a stratum `s` of a cell `X`: the singular chain of `X`,
with coefficients in `ULift ℤ`, of the fundamental chain of `z`: its image under the singular chain
map of the triangulation (`SymplecticGeometry.OrderedTriangulation.singularChainMap`), which sends
each cell to its affine singular simplex in the realization of the triangulating complex, followed
by the triangulation homeomorphism. -/
def fundamentalSingularChain (s : X.Idx) :
    X.orientation s →ₗ[ℤ] ((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).X (X.dim s) :=
  ((toSingularChain (X.dim s)).comp (X.fundamentalChain s).toAddMonoidHom).toIntLinearMap

private theorem fundamentalSingularChain_eq_toSingularChain (s : X.Idx) (z : X.orientation s) :
    X.fundamentalSingularChain s z = toSingularChain (X.dim s) (X.fundamentalChain s z) :=
  (rfl)

/-- The fundamental singular chain of `z` is the image, under the map of singular chains of the
triangulation homeomorphism, of the affine singular chain of the fundamental chain of `z`, with
its coefficients moved from `ℤ` to `ULift ℤ`. -/
theorem fundamentalSingularChain_apply (s : X.Idx) (z : X.orientation s) :
    X.fundamentalSingularChain s z =
      (((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom X.triangulation.e.toContinuousMap)).f (X.dim s)).hom
        (affineSingularChainLinearMap X.triangulation.K (ULift.{u} ℤ) (X.dim s)
          (Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom
            (map_zero _) (X.fundamentalChain s z))) := by
  rw [fundamentalSingularChain_eq_toSingularChain, toSingularChain_apply, ModuleCat.comp_apply]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    OrderedTriangulation.singularChainMap_f_eqToHom_apply, singularChainComplexFunctor_obj_map]

/-- The **boundary formula** of the fundamental singular chain: for a stratum `s` of dimension
`n + 1`, the singular boundary of the fundamental singular chain of `z` is the sum, over the
strata `t < s` of dimension `n`, of the fundamental singular chains of the images of `z` under the
incidence maps from `s` to `t`, moved from degree `X.dim t` to degree `n`. -/
theorem d_fundamentalSingularChain {s : X.Idx} {n : ℕ} (hn : X.dim s = n + 1)
    (z : X.orientation s) :
    (((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).d (X.dim s) n).hom
        (X.fundamentalSingularChain s z) =
      ∑ᶠ t : {t // t < s ∧ X.dim t = n},
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).XIsoOfEq t.prop.2).hom.hom
          (X.fundamentalSingularChain t.val
            (X.incidence t.prop.1 (hn.trans (by rw [t.prop.2])) z)) := by
  classical
  let := Fintype.ofFinite {t // t < s ∧ X.dim t = n}
  rw [fundamentalSingularChain_eq_toSingularChain, d_toSingularChain hn,
    boundary_fundamentalChain hn, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [fundamentalSingularChain_apply, toSingularChain_apply, mapRange_cast, ModuleCat.comp_apply]
  simp only [OrderedTriangulation.singularChainMap_f_eqToHom_apply]
  -- Moving to an equal degree after the triangulation homeomorphism is moving the ordered
  -- chain.
  exact (XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap _ t.prop.2 _).symm

/-- The fundamental singular chain of the model circle is a cycle: its single stratum has no
stratum below it, so the boundary formula `PLCell.d_fundamentalSingularChain` has no terms. -/
theorem d_circle_fundamentalSingularChain (w : circle.orientation ⊤) :
    ((singularChains (ULift.{0} ℤ)).obj (TopCat.of circle)).d 1 0
      (circle.fundamentalSingularChain ⊤ w) = 0 := by
  have : IsEmpty {t : circle.Idx // t < ⊤ ∧ circle.dim t = 0} :=
    ⟨fun t ↦ t.prop.1.ne (Subsingleton.elim _ _)⟩
  -- The degree `circle.dim ⊤` of the boundary formula is `1` by `circle_dim`, a `rfl` lemma.
  exact (d_fundamentalSingularChain (X := circle) (s := ⊤) (n := 0) rfl w).trans
    (finsum_of_isEmpty _)

/-- The fundamental singular chain of the model circle, pushed forward along any continuous map
`f`, is a cycle. -/
theorem singularChains_d_map_fundamentalSingularChain {Y : TopCat.{0}}
    (f : TopCat.of circle ⟶ Y) (w : circle.orientation ⊤) :
    ((singularChains (ULift.{0} ℤ)).obj Y).d 1 0
      (((singularChains (ULift.{0} ℤ)).map f).f 1 (circle.fundamentalSingularChain ⊤ w)) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]
  exact (congrArg _ (d_circle_fundamentalSingularChain w)).trans (map_zero _)

/-! ### The fundamental singular chain as a relative cycle of the closed stratum -/

/-- The integral relative top cycle `z` of the subcomplex of `s`, with its coefficients moved to
`ULift ℤ`, as a chain of the triangulating complex supported on the subcomplex of `s`. -/
private def supportedChain (s : X.Idx) :
    X.orientation s →+ supportedOn X.triangulation.K (ULift.{u} ℤ) (X.subcomplex s) (X.dim s) :=
  (relativeTopCyclesToSupportedOn (X.subcomplex_le s) (X.dim s)).toAddMonoidHom.comp <|
    ((X.subcomplex s).relativeTopCyclesAddEquiv ULift.ringEquiv.symm (X.dim s)).toAddMonoidHom.comp
      (LinearEquiv.ofEq _ _ (orientation_def s)).toAddMonoidHom

private theorem supportedChain_apply (s : X.Idx) (z : X.orientation s) :
    supportedChain s z = relativeTopCyclesToSupportedOn (X.subcomplex_le s) (X.dim s)
      ((X.subcomplex s).relativeTopCyclesAddEquiv ULift.ringEquiv.symm (X.dim s)
        (LinearEquiv.ofEq _ _ (orientation_def s) z)) :=
  (rfl)

private theorem coe_supportedChain (s : X.Idx) (z : X.orientation s) :
    (supportedChain s z : OrderedSimplicialChain X.triangulation.K (ULift.{u} ℤ) (X.dim s)) =
      Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom (map_zero _)
        (X.fundamentalChain s z) := by
  rw [supportedChain_apply, coe_relativeTopCyclesToSupportedOn_apply,
    coe_relativeTopCyclesAddEquiv_apply, LinearEquiv.coe_ofEq_apply,
    fundamentalChain_apply, ← map_mapRange]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

variable (X) in
/-- The **fundamental singular chain of `s` in its closed stratum**: the singular chain of the
closed stratum `X.stratum ⁻¹' Iic s`, with coefficients in `ULift ℤ`, whose singular simplices are
the affine singular simplices of the cells of the fundamental chain of `z`, which lie in the
polyhedron of the subcomplex of `s`, moved to the closed stratum by the triangulation
homeomorphism (`SymplecticGeometry.PLCell.realizationPolyhedronPairIso`). Its image in `X` is the
fundamental singular chain (`SymplecticGeometry.PLCell.map_fundamentalSingularChainOn`). -/
def fundamentalSingularChainOn (s : X.Idx) :
    X.orientation s →ₗ[ℤ] ((TopCat.toSSet.obj (X.closedStratumPair s).fst).chainComplex
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).X (X.dim s) :=
  ((((singularChains (ULift.{u} ℤ)).map
        (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom)).f
          (X.dim s)).hom.toAddMonoidHom.comp
    ((((affineSingularChainMapOn X.triangulation.K (ULift.{u} ℤ) (X.subcomplex s)).f
        (X.dim s)).hom.toAddMonoidHom.comp (supportedChain s)))).toIntLinearMap

private theorem fundamentalSingularChainOn_eq_supportedChain (s : X.Idx)
    (z : X.orientation s) :
    X.fundamentalSingularChainOn s z =
      (((singularChains (ULift.{u} ℤ)).map
        (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom)).f (X.dim s)).hom
        (((affineSingularChainMapOn X.triangulation.K (ULift.{u} ℤ) (X.subcomplex s)).f
          (X.dim s)).hom (supportedChain s z)) :=
  (rfl)

/-- The fundamental singular chain of `s` in its closed stratum is the image, under the map of
singular chains of the triangulation homeomorphism from the polyhedron of the subcomplex of `s`
to the closed stratum, of the affine singular chain of the fundamental chain of `z`, with its
coefficients moved from `ℤ` to `ULift ℤ`, as a chain supported on the subcomplex of `s`. -/
theorem fundamentalSingularChainOn_apply (s : X.Idx) (z : X.orientation s) :
    X.fundamentalSingularChainOn s z =
      (((singularChains (ULift.{u} ℤ)).map
        (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom)).f (X.dim s)).hom
        (((affineSingularChainMapOn X.triangulation.K (ULift.{u} ℤ) (X.subcomplex s)).f
          (X.dim s)).hom
          ⟨Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom (map_zero _)
              (X.fundamentalChain s z),
            (mapRange_mem_supportedOn_iff
              (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).injective).mpr
              (X.fundamentalChain_mem_supportedOn s z)⟩) := by
  rw [fundamentalSingularChainOn_eq_supportedChain]
  congr 3
  exact Subtype.ext (coe_supportedChain s z)

/-- The fundamental singular chain of `s` in its closed stratum, read in `X` by the inclusion of
the closed stratum, is the fundamental singular chain of `s`. -/
theorem map_fundamentalSingularChainOn (s : X.Idx) (z : X.orientation s) :
    (((singularChains (ULift.{u} ℤ)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (X.stratum ⁻¹' Iic s)))).f (X.dim s)).hom
        (X.fundamentalSingularChainOn s z) =
      X.fundamentalSingularChain s z := by
  have h : TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (X.stratum ⁻¹' Iic s)) =
        TopCat.ofHom (ContinuousMap.subtypeVal _) ≫
          TopCat.ofHom X.triangulation.e.toContinuousMap := by
    ext x
    exact realizationPolyhedronPairIso_hom_fst_apply X s x
  rw [fundamentalSingularChainOn_eq_supportedChain]
  -- `erw`: the affine singular chain map lands in the singular chains of the polyhedron of the
  -- subcomplex of `s`, which is the ambient space of the pair of polyhedra only up to unfolding
  -- `AbstractSimplicialComplex.realizationPolyhedronPair`.
  erw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp, h, Functor.map_comp,
    HomologicalComplex.comp_f, ModuleCat.comp_apply]
  rw [singularChains_map_subtypeVal_affineSingularChainMapOn, coe_supportedChain,
    fundamentalSingularChain_apply]

/-- The class of the fundamental singular chain of `s` in the relative singular chains of
`X.closedStratumPair s` is the image of the relative top cycle `z`, under the relative affine
singular chain map and the triangulation homeomorphism. -/
theorem singularChainComplexπ_fundamentalSingularChainOn (s : X.Idx)
    (z : X.orientation s) :
    (((X.closedStratumPair s).singularChainComplexπ
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f (X.dim s)).hom
        (X.fundamentalSingularChainOn s z) =
      ((TopPair.singularChainComplexMap (X.realizationPolyhedronPairIso s).hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f (X.dim s)).hom
        (((relativeAffineSingularChainMap (ULift.{u} ℤ)
          ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s))).f (X.dim s)).hom
          (relativeTopCyclesToRelativeChain (X.subcomplex_le s) (X.dim s)
            ((X.subcomplex s).relativeTopCyclesAddEquiv ULift.ringEquiv.symm (X.dim s)
              (LinearEquiv.ofEq _ _ (orientation_def s) z)))) := by
  rw [relativeTopCyclesToRelativeChain_eq_mk, ← supportedChain_apply]
  rw [relativeAffineSingularChainMap_f_quotientMk]
  have := congrArg (fun φ ↦ (φ.f (X.dim s)).hom
      (((affineSingularChainMapOn X.triangulation.K (ULift.{u} ℤ) (X.subcomplex s)).f
        (X.dim s)).hom (supportedChain s z)))
    (TopPair.singularChainComplexπ_pair_naturality (X.realizationPolyhedronPairIso s).hom
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)))
  simp only [HomologicalComplex.comp_f] at this
  exact this

/-- The fundamental singular chain of `s` in its closed stratum is a **relative cycle** of
`X.closedStratumPair s`: its boundary lies in the union of the closed strata below `s`, so its
class in the relative singular chains is killed by the differential. -/
theorem d_singularChainComplexπ_fundamentalSingularChainOn (s : X.Idx) (z : X.orientation s)
    (j : ℕ) :
    (((X.closedStratumPair s).singularChainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).d (X.dim s) j).hom
      ((((X.closedStratumPair s).singularChainComplexπ
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f (X.dim s)).hom
        (X.fundamentalSingularChainOn s z)) = 0 := by
  rw [singularChainComplexπ_fundamentalSingularChainOn, HomologicalComplex.Hom.comm_apply,
    HomologicalComplex.Hom.comm_apply, d_relativeTopCyclesToRelativeChain, map_zero, map_zero]

/-- **The fundamental singular chain represents the orientation class.** The class in the
singular homology of `X.closedStratumPair s` of the relative cycle given by the fundamental
singular chain of `z` in the closed stratum of `s`
(`SymplecticGeometry.PLCell.d_singularChainComplexπ_fundamentalSingularChainOn`) is the image of
`z` under `SymplecticGeometry.PLCell.orientationEquivSingularHomology`. -/
theorem homologyπ_fundamentalSingularChainOn (s : X.Idx) (z : X.orientation s) :
    (((X.closedStratumPair s).singularChainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).homologyπ (X.dim s)).hom
      (HomologicalComplex.moduleCatCyclesMk _
        ((((X.closedStratumPair s).singularChainComplexπ
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f (X.dim s)).hom
          (X.fundamentalSingularChainOn s z)) _ rfl
        (d_singularChainComplexπ_fundamentalSingularChainOn s z _)) =
      X.orientationEquivSingularHomology s z := by
  have hx := d_relativeTopCyclesToRelativeChain (X.subcomplex_le s)
    ((ComplexShape.down ℕ).next (X.dim s)) ((X.subcomplex s).relativeTopCyclesAddEquiv
      ULift.ringEquiv.symm (X.dim s) (LinearEquiv.ofEq _ _ (orientation_def s) z))
  rw [orientationEquivSingularHomology_apply,
    relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap,
    ← homologyπ_eq_relativeTopCyclesEquivHomology (X.subcomplex_le s)
      (fun _ hσ ↦ (X.isPseudomanifold s).isPure.card_le hσ)
      (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ rfl hx),
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  congr 2
  exact singularChainComplexπ_fundamentalSingularChainOn s z

end PLCell

end SymplecticGeometry

end
