/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesRestrict
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Data.Finset.Sort

/-!
# The chain of an orientation on the stratum complex

Let `X` be a cell, `s` a stratum and `K = X.stratumComplex s` the geometric complex in
`X.triangulation.ι → ℝ` spanned by the faces of the subcomplex of `s`. The vertices of `K` are
the points `Pi.single v 1` for the vertices `v` of the subcomplex of `s`
(`AbstractSimplicialComplex.vertices_coordSubcomplex_of_le`, since `K` is the coordinate
subcomplex spanned by the subcomplex of `s`), which gives a bijection
`SymplecticGeometry.PLCell.stratumComplexVerticesEquiv` from the vertices of the subcomplex onto
those of `K`. Ordering the vertices of `K` through it, as the vertices `v` are ordered in
`X.triangulation.ι` (`SymplecticGeometry.PLCell.stratumComplexVerticesLinearOrder`), it is strictly
increasing, and it carries the faces of the restriction of the subcomplex of `s` to its vertices
onto those of Tau Ceti's vertex scheme `K.vertexScheme`.

An element `z` of the orientation module of `s` is a relative top cycle of the subcomplex of `s`.
Through `PreAbstractSimplicialComplex.relativeTopCyclesRestrictEquiv` it is one of the restriction
of that subcomplex to its vertices, and `PreAbstractSimplicialComplex.relativeTopCyclesMap` of the
bijection makes it a relative top cycle of `K.vertexScheme` in degree `X.dim s`: this is the linear
map `SymplecticGeometry.PLCell.stratumComplexChain`. As a function on finite sets of points, its
value is that of `z` moved along `v ↦ Pi.single v 1`
(`SymplecticGeometry.PLCell.toFinsetFinsupp_stratumComplexChain_apply`), as for the fundamental
chain of the trivial retriangulation
(`SymplecticGeometry.PLCell.IsCompatible.toFinsetFinsupp_fundamentalChain_default`).

## Main definitions

* `SymplecticGeometry.PLCell.stratumComplexVerticesEquiv`: the vertices `v` of the subcomplex of
  `s` and the vertices `Pi.single v 1` of the stratum complex.
* `SymplecticGeometry.PLCell.stratumComplexVerticesLinearOrder`: the order on the vertices of the
  stratum complex given by the order of `X.triangulation.ι`.
* `SymplecticGeometry.PLCell.stratumComplexChain`: the linear map from the orientation module of
  `s` to the relative top cycles of the vertex scheme of the stratum complex.

## Main results

* `SymplecticGeometry.PLCell.strictMono_stratumComplexVerticesEquiv`: the bijection of vertices is
  strictly increasing.
* `SymplecticGeometry.PLCell.map_stratumComplexVerticesEquiv_restrict`: it carries the faces of
  the restricted subcomplex of `s` onto those of the vertex scheme of the stratum complex.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_stratumComplexChain_apply`: the coefficient formula.
* `SymplecticGeometry.PLCell.exists_realizationCell_stratumComplex`: a face of the subcomplex of
  `s` as a cell of the vertex scheme of the stratum complex, with its vertices in increasing order.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6).
-/

public section

noncomputable section

universe u

namespace SymplecticGeometry

namespace PLCell

open PreAbstractSimplicialComplex TauCeti OrderedSimplicialChain

variable {X : PLCell.{u}} (s : X.Idx)

/-- The bijection `v ↦ Pi.single v 1` from the vertices of the subcomplex of `s` onto the vertices
of the stratum complex of `s`: `AbstractSimplicialComplex.coordSubcomplexVerticesEquiv` for the
subcomplex of `s`, of which the stratum complex is the coordinate subcomplex. -/
def stratumComplexVerticesEquiv : (X.subcomplex s).vertices ≃ (X.stratumComplex s).vertices :=
  (AbstractSimplicialComplex.coordSubcomplexVerticesEquiv (X.subcomplex_le s)).trans
    (Set.equivOfEq (congrArg Geometry.SimplicialComplex.vertices (stratumComplex_def s).symm))

/-- The bijection `stratumComplexVerticesEquiv` sends a vertex `v` to the point `Pi.single v 1`. -/
@[simp]
theorem coe_stratumComplexVerticesEquiv_apply (v : (X.subcomplex s).vertices) :
    (stratumComplexVerticesEquiv s v : X.triangulation.ι → ℝ) =
      Pi.single (v : X.triangulation.ι) 1 := by
  simp only [stratumComplexVerticesEquiv, Equiv.trans_apply, Set.equivOfEq_apply,
    AbstractSimplicialComplex.coe_coordSubcomplexVerticesEquiv_apply]

/-- The inverse of `stratumComplexVerticesEquiv` sends the vertex `Pi.single v 1` back to `v`. -/
@[simp]
theorem stratumComplexVerticesEquiv_symm_mk_single (v : (X.subcomplex s).vertices)
    (hv : Pi.single (v : X.triangulation.ι) (1 : ℝ) ∈ (X.stratumComplex s).vertices) :
    (stratumComplexVerticesEquiv s).symm ⟨Pi.single (v : X.triangulation.ι) 1, hv⟩ = v :=
  (stratumComplexVerticesEquiv s).symm_apply_eq.mpr <|
    Subtype.ext (coe_stratumComplexVerticesEquiv_apply s v).symm

/-- The linear order on the vertices of the stratum complex of `s` that orders the points
`Pi.single v 1` as the vertices `v` are ordered in `X.triangulation.ι`. -/
abbrev stratumComplexVerticesLinearOrder : LinearOrder (X.stratumComplex s).vertices :=
  LinearOrder.lift' (stratumComplexVerticesEquiv s).symm
    (stratumComplexVerticesEquiv s).symm.injective

/-- For the order `stratumComplexVerticesLinearOrder`, the bijection `stratumComplexVerticesEquiv`
is strictly increasing. The order is named, since the vertices also carry the pointwise order of
`X.triangulation.ι → ℝ`, which instance search would find first. -/
theorem strictMono_stratumComplexVerticesEquiv :
    @StrictMono _ _ _ (stratumComplexVerticesLinearOrder s).toPartialOrder.toPreorder
      (stratumComplexVerticesEquiv s) := fun v w hvw =>
  -- The order is lifted along the inverse bijection, so its comparisons are those of the preimages.
  show (stratumComplexVerticesEquiv s).symm (stratumComplexVerticesEquiv s v) <
      (stratumComplexVerticesEquiv s).symm (stratumComplexVerticesEquiv s w) by
    simpa only [Equiv.symm_apply_apply] using hvw

/-- The bijection `stratumComplexVerticesEquiv` carries the faces of the restriction of the
subcomplex of `s` to its vertices onto the faces of Tau Ceti's vertex scheme of the stratum complex
of `s`. This is `AbstractSimplicialComplex.map_coordSubcomplexVerticesEquiv_restrict` for the
subcomplex of `s`. -/
theorem map_stratumComplexVerticesEquiv_restrict [DecidableEq (X.stratumComplex s).vertices] :
    ((X.subcomplex s).restrict (X.subcomplex s).vertices).map (stratumComplexVerticesEquiv s) =
      (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex := by
  -- Transport the general statement along the equation that defines the stratum complex.
  have key : ∀ (L : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ))
      (hL : X.triangulation.K.coordSubcomplex (X.subcomplex s) = L) [DecidableEq L.vertices],
      ((X.subcomplex s).restrict (X.subcomplex s).vertices).map
          ((AbstractSimplicialComplex.coordSubcomplexVerticesEquiv (X.subcomplex_le s)).trans
            (Set.equivOfEq (congrArg Geometry.SimplicialComplex.vertices hL))) =
        L.vertexScheme.toPreAbstractSimplicialComplex := by
    rintro L rfl _
    convert AbstractSimplicialComplex.map_coordSubcomplexVerticesEquiv_restrict
      (X.subcomplex_le s) using 3
    exact Equiv.ext fun v => Subtype.ext (by simp only [Equiv.trans_apply, Set.equivOfEq_apply])
  exact key _ (stratumComplex_def s).symm

/-- The bijection `stratumComplexVerticesEquiv` carries the faces of the boundary subcomplex, as a
pseudomanifold of dimension `k`, of the restriction of the subcomplex of `s` to its vertices onto
those of the boundary subcomplex of Tau Ceti's vertex scheme of the stratum complex of `s`. -/
theorem map_stratumComplexVerticesEquiv_pseudomanifoldBoundary
    [DecidableEq (X.stratumComplex s).vertices] (k : ℕ) :
    (((X.subcomplex s).restrict (X.subcomplex s).vertices).pseudomanifoldBoundary k).map
        (stratumComplexVerticesEquiv s) =
      pseudomanifoldBoundary
        (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex k := by
  rw [← pseudomanifoldBoundary_map (stratumComplexVerticesEquiv s).injective,
    map_stratumComplexVerticesEquiv_restrict]

/-- **The chain of an orientation on the stratum complex.** The linear map from the orientation
module of `s` to the integral relative top cycles, in degree `X.dim s`, of Tau Ceti's vertex scheme
of the stratum complex of `s`, its vertices ordered by `stratumComplexVerticesLinearOrder`: a
relative top cycle of the subcomplex of `s`, read on the restriction of that subcomplex to its
vertices, is relabelled along `v ↦ Pi.single v 1`. -/
def stratumComplexChain :
    letI := stratumComplexVerticesLinearOrder s
    X.orientation s →ₗ[ℤ]
      (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ
        (X.dim s) :=
  letI := stratumComplexVerticesLinearOrder s
  relativeTopCyclesMap ℤ (map_stratumComplexVerticesEquiv_restrict s).le
      (map_stratumComplexVerticesEquiv_pseudomanifoldBoundary s _).le ∘ₗ
    (LinearEquiv.ofEq _ _ (orientation_def s) ≪≫ₗ
      (relativeTopCyclesRestrictEquiv (X.subcomplex s) _ ℤ subset_rfl (X.dim s)).symm).toLinearMap

/-- The value of `stratumComplexChain` on a chain `z` is `relativeTopCyclesMap` of the bijection
`stratumComplexVerticesEquiv` applied to `z`, read as a relative top cycle of the restriction of the
subcomplex of `s` to its vertices. -/
theorem stratumComplexChain_apply (z : X.orientation s) :
    letI := stratumComplexVerticesLinearOrder s
    stratumComplexChain s z =
      relativeTopCyclesMap ℤ (map_stratumComplexVerticesEquiv_restrict s).le
        (map_stratumComplexVerticesEquiv_pseudomanifoldBoundary s _).le
        ((relativeTopCyclesRestrictEquiv (X.subcomplex s) _ ℤ subset_rfl (X.dim s)).symm
          (LinearEquiv.ofEq _ _ (orientation_def s) z)) :=
  (rfl)

/-- **The coefficients of the chain of an orientation on the stratum complex.** As a function on
finite sets of points of `X.triangulation.ι → ℝ`, the chain `stratumComplexChain s z` is the
function of `z` on finite sets of vertices moved along `v ↦ Pi.single v 1`: the coefficient of
each face `σ` of the subcomplex of `s` goes to the face of the points `Pi.single v 1` for
`v ∈ σ`. -/
theorem toFinsetFinsupp_stratumComplexChain_apply (z : X.orientation s) :
    letI := stratumComplexVerticesLinearOrder s
    Finsupp.mapDomain (Finset.map (Function.Embedding.subtype _))
        (toFinsetFinsupp ℤ (X.dim s) (stratumComplexChain s z).val) =
      Finsupp.mapDomain
        (Finset.map ⟨fun v => Pi.single v (1 : ℝ), Pi.single_left_injective one_ne_zero⟩)
        (toFinsetFinsupp ℤ (X.dim s) z.val) := by
  let := stratumComplexVerticesLinearOrder s
  rw [stratumComplexChain_apply]
  set w := (relativeTopCyclesRestrictEquiv (X.subcomplex s) _ ℤ subset_rfl (X.dim s)).symm
    (LinearEquiv.ofEq _ _ (orientation_def s) z)
  have hz : (z : OrderedSimplicialChain (addSingletons _ (X.subcomplex s)) ℤ (X.dim s)) =
      relativeTopCyclesRestrictEquiv (X.subcomplex s) _ ℤ subset_rfl (X.dim s) w := by
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply]
  rw [hz, relativeTopCyclesRestrictEquiv_apply,
    toFinsetFinsupp_relativeTopCyclesMap_apply
      (fun _ _ _ _ _ _ hvw => strictMono_stratumComplexVerticesEquiv s hvw),
    toFinsetFinsupp_relativeTopCyclesMap_apply
      (fun _ _ => (Set.subtypeVal_strictMono _).strictMonoOn _),
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext σ
  classical
  simp only [Function.comp_apply, Finset.map_eq_image, Finset.image_image]
  congr 1
  exact funext (coe_stratumComplexVerticesEquiv_apply s)

open AbstractSimplicialComplex in
/-- A face `σ` of the subcomplex of `s` with `n + 2` vertices, as an `(n + 1)`-cell of the vertex
scheme of the stratum complex: its vertex set is the set of points `Pi.single v 1`, `v ∈ σ`, and
for the order `stratumComplexVerticesLinearOrder s` its vertices in increasing order are these
points, listed in the increasing order of `σ`. -/
theorem exists_realizationCell_stratumComplex {s : X.Idx} {n : ℕ}
    {σ : Finset X.triangulation.ι} (hσ : σ ∈ X.subcomplex s) (hσc : σ.card = n + 2) :
    letI := stratumComplexVerticesLinearOrder s
    ∃ S : RealizationCell (addSingletons (X.stratumComplex s).vertices
        (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      S.val.val.map (Function.Embedding.subtype (· ∈ (X.stratumComplex s).vertices)) =
          σ.map ⟨fun v => Pi.single v (1 : ℝ), Pi.single_left_injective one_ne_zero⟩ ∧
        ∀ i, (S.vertexEmbedding i : X.triangulation.ι → ℝ) =
          Pi.single (σ.orderEmbOfFin hσc i) 1 := by
  classical
  let := stratumComplexVerticesLinearOrder s
  let σ₀ : Finset (X.subcomplex s).vertices := σ.subtype (· ∈ (X.subcomplex s).vertices)
  have hσ₀ : σ₀.map (Function.Embedding.subtype _) = σ :=
    Finset.subtype_map_of_mem fun _ hv => coe_subset_vertices hσ hv
  have hσ₀c : σ₀.card = n + 2 := by
    rw [← Finset.card_map (Function.Embedding.subtype _), hσ₀, hσc]
  let σ' : Finset (X.stratumComplex s).vertices :=
    σ₀.map (stratumComplexVerticesEquiv s).toEmbedding
  have hσ' : σ' ∈ (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex := by
    rw [← map_stratumComplexVerticesEquiv_restrict s, mem_map_iff]
    refine ⟨σ₀, ?_, by simp only [σ', Finset.map_eq_image]; congr!⟩
    rw [mem_restrict_iff_map, hσ₀]
    exact hσ
  have hσ'c : σ'.card = n + 2 := by rw [Finset.card_map, hσ₀c]
  refine ⟨addSingletonsCell hσ' hσ'c, ?_, fun i => ?_⟩
  · rw [addSingletonsCell_val_val, ← hσ₀, Finset.map_map, Finset.map_map]
    exact congrArg (fun f => Finset.map f σ₀)
      (Function.Embedding.ext fun v => coe_stratumComplexVerticesEquiv_apply s v)
  · -- The bijection `stratumComplexVerticesEquiv s` and the inclusion of the vertices of the
    -- subcomplex of `s` are increasing, so they carry increasing enumerations to each other.
    have hσi : ⇑(σ.orderEmbOfFin hσc) =
        fun i => (σ₀.orderEmbOfFin hσ₀c i : X.triangulation.ι) :=
      (Finset.orderEmbOfFin_unique hσc
        (fun i => Finset.mem_subtype.mp (Finset.orderEmbOfFin_mem ..))
        fun _ _ hij => Subtype.coe_lt_coe.mpr ((σ₀.orderEmbOfFin hσ₀c).strictMono hij)).symm
    rw [hσi, RealizationCell.coe_vertexEmbedding]
    simp only [addSingletonsCell_val_val]
    exact (congrArg Subtype.val (Finset.orderEmbOfFin_map_of_strictMonoOn
      (fun _ _ _ _ h => strictMono_stratumComplexVerticesEquiv s h) hσ'c i)).trans
      (coe_stratumComplexVerticesEquiv_apply s _)

end PLCell

end SymplecticGeometry

end
