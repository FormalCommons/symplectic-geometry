/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
import SymplecticGeometry.Data.Finset.Image
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Defs
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology

/-!
# The standard simplex on a finite linearly ordered type, as a cell

For a nonempty finite linearly ordered type `ι : Type u`, the cell
`SymplecticGeometry.PLCell.stdSimplex ι : PLCell.{u}` is Mathlib's standard simplex
`Convexity.StdSimplex ℝ ι`, triangulated by the full complex on `ι`
(`SymplecticGeometry.OrderedTriangulation.stdSimplex`) and stratified by its faces. The strata are
indexed by the nonempty finite subsets `V` of `ι`, ordered by inclusion. A point lies in the
closed stratum of `V` when its weights are supported in `V`
(`SymplecticGeometry.PLCell.stdSimplex_stratum_le_iff`), and in the open one when their support is
`V` (`SymplecticGeometry.PLCell.stdSimplex_stratum_eq_iff`). The cell lives in the universe of
`ι`, so that taking `ι = ULift.{u} (Fin (n + 1))` gives a standard `n`-simplex in any universe.

An equivalence `e : ι ≃ κ` gives an isomorphism of these cells
(`SymplecticGeometry.PLCell.stdSimplexCongr`): on points it pushes the weights forward along `e`
(Tau Ceti's `Equiv.stdSimplexHomeomorph`), which in barycentric coordinates is the map of
vertices `e`, hence piecewise linear (`OrderedTriangulation.isPLMap_of_mapDomain`); on indices it
takes the image under `e`. The isomorphism need not keep the orders of `ι` and `κ`; an order
isomorphism `e : ι ≃o κ` gives one through `e.toEquiv`.

The definition of the cell and its API follow those of `SymplecticGeometry.PLCell.simplex`, the
case `ι = Fin (n + 1)` in universe `0`, in
`SymplecticGeometry/AlgebraicTopology/ChainModel/Cell/Basic.lean`.

## Main definitions

* `SymplecticGeometry.PLCell.stdSimplex ι`: the standard simplex on `ι`, stratified by its faces.
* `SymplecticGeometry.PLCell.stdSimplexCongr e`: the isomorphism of standard simplices along an
  equivalence of vertex types.

## Main results

* `SymplecticGeometry.PLCell.stdSimplex_stratum_le_iff`,
  `SymplecticGeometry.PLCell.stdSimplex_stratum_eq_iff`: the closed and open strata.
* `SymplecticGeometry.PLCell.stdSimplex_dim_top`: the top stratum has dimension
  `Fintype.card ι - 1`.
* `SymplecticGeometry.PLCell.coe_stdSimplexCongr`,
  `SymplecticGeometry.PLCell.coe_coe_stdSimplexCongr_idxIso_apply`: the maps of points and of
  indices of `stdSimplexCongr`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

variable (ι : Type u) [LinearOrder ι] [Fintype ι] [Nonempty ι]

open PreAbstractSimplicialComplex in
/-- The **standard simplex** on a nonempty finite linearly ordered type `ι`, as a cell: Mathlib's
standard simplex `Convexity.StdSimplex ℝ ι`, triangulated by the full complex on `ι`
(`OrderedTriangulation.stdSimplex ι`) and stratified by its faces. The strata are indexed by the
nonempty finite subsets `V` of `ι`, ordered by inclusion; the stratum of a point is the support of
its weights, so that the closed stratum of `V` is the face spanned by `V`, triangulated by
`simplex V`, of dimension `V.card - 1`. The body is exposed, and `implicit_reducible` so that
`(stdSimplex ι).Idx` unfolds to `{V // V.Nonempty}` when implicit arguments are unified. -/
@[expose, implicit_reducible]
def stdSimplex : PLCell.{u} where
  carrier := Convexity.StdSimplex ℝ ι
  triangulation := OrderedTriangulation.stdSimplex ι
  Idx := {V : Finset ι // V.Nonempty}
  orderTop := Subtype.orderTop Finset.univ_nonempty
  stratum x := ⟨x.weights.support, x.support_weights_nonempty⟩
  subcomplex V := PreAbstractSimplicialComplex.simplex V.val
  subcomplex_le _ _ hσ := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (mem_simplex.mp hσ).1
  stratum_le_iff x V := by
    rw [AbstractSimplicialComplex.mem_realizationPolyhedron,
      OrderedTriangulation.coe_stdSimplex_e_symm_apply]
    exact Subtype.mk_le_mk.trans ((and_iff_right x.support_weights_nonempty).symm.trans
      mem_simplex.symm)
  closure_preimage_singleton V := by
    have h : ∀ x : Convexity.StdSimplex ℝ ι,
        (⟨x.weights.support, x.support_weights_nonempty⟩ : {V : Finset ι // V.Nonempty}) = V ↔
          x.weights.support = V.val := fun _ => Subtype.ext_iff
    simp only [preimage, mem_singleton_iff, mem_Iic, h]
    -- The order of `Finset` is inclusion by definition.
    exact Convexity.StdSimplex.closure_setOfPred_support_eq V.val
  dim V := V.val.card - 1
  isPseudomanifold V := isPseudomanifold_simplex (Nat.sub_add_cancel V.property.card_pos).symm
  mem_pseudomanifoldBoundary_iff V σ := by
    have hV : V.val.card = V.val.card - 1 + 1 := (Nat.sub_add_cancel V.property.card_pos).symm
    rw [pseudomanifoldBoundary_simplex hV]
    exact mem_simplexBoundary.trans
      ⟨fun ⟨hσ, hσV⟩ => ⟨⟨σ, hσ⟩, hσV, mem_simplex.mpr ⟨hσ, subset_rfl⟩⟩,
        fun ⟨_, hWV, hσW⟩ => ⟨(mem_simplex.mp hσW).1,
          (mem_simplex.mp hσW).2.trans_ssubset (Subtype.coe_lt_coe.mpr hWV)⟩⟩

/-- The standard simplex on `ι` is triangulated by `OrderedTriangulation.stdSimplex ι`. As a
`dsimp` lemma, it rewrites `(stdSimplex ι).triangulation` to `OrderedTriangulation.stdSimplex ι`,
so that the `OrderedTriangulation.stdSimplex_*` lemmas apply to it. -/
@[simp]
theorem stdSimplex_triangulation :
    (stdSimplex ι).triangulation = OrderedTriangulation.stdSimplex ι :=
  -- A bare `rfl`, not `(rfl)`: only then is this a `dsimp` lemma.
  rfl

/-- The top stratum of the standard simplex on `ι` is indexed by the set of all vertices. -/
@[simp]
theorem coe_top_stdSimplex : (Subtype.val (⊤ : (stdSimplex ι).Idx) : Finset ι) = Finset.univ :=
  (rfl)

variable {ι}

/-- The closed stratum of `V` in the standard simplex is triangulated by the full simplex on
`V`. -/
@[simp]
theorem stdSimplex_subcomplex (V : (stdSimplex ι).Idx) :
    (stdSimplex ι).subcomplex V = PreAbstractSimplicialComplex.simplex V.val :=
  (rfl)

/-- The stratum of `V` in the standard simplex has dimension `V.card - 1`. -/
@[simp]
theorem stdSimplex_dim (V : (stdSimplex ι).Idx) : (stdSimplex ι).dim V = V.val.card - 1 :=
  (rfl)

variable (ι) in
/-- The top stratum of the standard simplex on `ι` has dimension `Fintype.card ι - 1`. -/
theorem stdSimplex_dim_top : (stdSimplex ι).dim ⊤ = Fintype.card ι - 1 := by
  rw [stdSimplex_dim, coe_top_stdSimplex, Finset.card_univ]

/-- The stratum of a point of the standard simplex is the support of its weights. -/
theorem stdSimplex_stratum (x : stdSimplex ι) :
    (stdSimplex ι).stratum x =
      ⟨(Convexity.StdSimplex.weights x).support,
        Convexity.StdSimplex.support_weights_nonempty x⟩ :=
  (rfl)

/-- A point of the standard simplex lies in the closed stratum of `V` exactly when its weights
are supported in `V`. -/
@[simp]
theorem stdSimplex_stratum_le_iff {x : stdSimplex ι} {V : (stdSimplex ι).Idx} :
    (stdSimplex ι).stratum x ≤ V ↔ (Convexity.StdSimplex.weights x).support ⊆ V.val :=
  (stdSimplex_stratum x).symm ▸ Subtype.mk_le_mk

/-- A point of the standard simplex lies in the open stratum of `V` exactly when the support of
its weights is `V`. -/
@[simp]
theorem stdSimplex_stratum_eq_iff {x : stdSimplex ι} {V : (stdSimplex ι).Idx} :
    (stdSimplex ι).stratum x = V ↔ (Convexity.StdSimplex.weights x).support = V.val :=
  (stdSimplex_stratum x).symm ▸ Subtype.ext_iff

/-! ### Isomorphisms along equivalences of vertex types -/

variable {κ : Type u} [LinearOrder κ] [Fintype κ] [Nonempty κ]

/-- The **isomorphism of standard simplices along an equivalence** `e : ι ≃ κ` of vertex types:
a point goes to the point with its weights pushed forward along `e`, and a nonempty set of
vertices goes to its image under `e`. -/
def stdSimplexCongr (e : ι ≃ κ) : Iso (stdSimplex ι) (stdSimplex κ) where
  toPLHomeomorph :=
    { toHomeomorph := e.stdSimplexHomeomorph
      -- In barycentric coordinates, the map pushes the weights forward along `e`.
      isPLMap := OrderedTriangulation.isPLMap_of_mapDomain e fun y => by
        refine (OrderedTriangulation.coe_stdSimplex_e_symm_apply _).trans ?_
        rw [Equiv.coe_stdSimplexHomeomorph, Convexity.StdSimplex.weights_map]
        -- The triangulation of `stdSimplex ι` is `OrderedTriangulation.stdSimplex ι` by
        -- definition (`stdSimplex_triangulation`); it cannot be rewritten, since it occurs in the
        -- type of `y`.
        exact congrArg _ (OrderedTriangulation.weights_stdSimplex_e_apply y) }
  -- On indices, the order isomorphism of finite sets along `e`, restricted to nonempty ones.
  idxIso :=
    { toEquiv := e.finsetCongrOrderIso.toEquiv.subtypeEquiv fun _ => by
        rw [Equiv.toEquiv_finsetCongrOrderIso, Equiv.finsetCongr_apply, Finset.map_nonempty]
      -- `Equiv.subtypeEquiv_apply` holds by definition, and the order of a subtype is that of
      -- the values.
      map_rel_iff' := Subtype.coe_le_coe.symm.trans
        (e.finsetCongrOrderIso.le_iff_le.trans Subtype.coe_le_coe) }
  stratum_apply' x := Subtype.ext <| by
    rw [OrderedTriangulation.PLHomeomorph.coe_mk, Equiv.coe_stdSimplexHomeomorph,
      stdSimplex_stratum, stdSimplex_stratum, RelIso.coe_fn_mk, Equiv.subtypeEquiv_apply,
      Subtype.coe_mk, Subtype.coe_mk, OrderIso.coe_toEquiv, Equiv.finsetCongrOrderIso_apply,
      Subtype.coe_mk, Convexity.StdSimplex.weights_map, ← Equiv.coe_toEmbedding,
      Finsupp.support_mapDomain_embedding]

/-- The isomorphism `stdSimplexCongr e` pushes the weights of a point forward along `e`. -/
@[simp]
theorem coe_stdSimplexCongr (e : ι ≃ κ) :
    ⇑(stdSimplexCongr e) = Convexity.StdSimplex.map (R := ℝ) e := by
  rw [stdSimplexCongr, Iso.coe_mk, OrderedTriangulation.PLHomeomorph.coe_mk,
    Equiv.coe_stdSimplexHomeomorph]

/-- The isomorphism `stdSimplexCongr e` reads the weights of a point along `e.symm`. -/
theorem weights_stdSimplexCongr_apply (e : ι ≃ κ) (x : stdSimplex ι) (j : κ) :
    Convexity.StdSimplex.weights (stdSimplexCongr e x) j =
      Convexity.StdSimplex.weights (x : Convexity.StdSimplex ℝ ι) (e.symm j) := by
  rw [coe_stdSimplexCongr, Convexity.StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply]

/-- The map of indices of `stdSimplexCongr e` takes the image under `e`. -/
@[simp]
theorem coe_coe_stdSimplexCongr_idxIso_apply (e : ι ≃ κ) (V : (stdSimplex ι).Idx) :
    ((stdSimplexCongr e).idxIso V).val = V.val.map e.toEmbedding := by
  simp only [stdSimplexCongr, RelIso.coe_fn_mk]
  rw [Equiv.subtypeEquiv_apply, Subtype.coe_mk, OrderIso.coe_toEquiv,
    Equiv.finsetCongrOrderIso_apply]

/-- The isomorphism of standard simplices along the identity is the identity. -/
@[simp]
theorem stdSimplexCongr_refl : stdSimplexCongr (Equiv.refl ι) = Iso.refl (stdSimplex ι) :=
  Iso.ext fun x => by
    rw [coe_stdSimplexCongr, Iso.coe_refl, Equiv.coe_refl, Convexity.StdSimplex.map_id']

/-- The inverse of the isomorphism along `e` is the isomorphism along `e.symm`. -/
@[simp]
theorem stdSimplexCongr_symm (e : ι ≃ κ) : (stdSimplexCongr e).symm = stdSimplexCongr e.symm :=
  Iso.ext fun x => by
    rw [← Iso.symm_apply_apply (stdSimplexCongr e) (stdSimplexCongr e.symm x),
      coe_stdSimplexCongr, coe_stdSimplexCongr, Convexity.StdSimplex.map_map_symm]

/-- The isomorphisms along `e` and then along `e'` compose to the isomorphism along
`e.trans e'`. -/
@[simp]
theorem stdSimplexCongr_trans {ν : Type u} [LinearOrder ν] [Fintype ν] [Nonempty ν]
    (e : ι ≃ κ) (e' : κ ≃ ν) :
    (stdSimplexCongr e).trans (stdSimplexCongr e') = stdSimplexCongr (e.trans e') :=
  Iso.ext fun x => by
    rw [Iso.trans_apply, coe_stdSimplexCongr, coe_stdSimplexCongr, coe_stdSimplexCongr,
      Equiv.coe_trans, Convexity.StdSimplex.map_comp]

end PLCell

end SymplecticGeometry

end
