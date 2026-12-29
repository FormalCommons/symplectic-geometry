/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import SymplecticGeometry.Data.Finset.Image
import SymplecticGeometry.Topology.PL.Triangulation.StdSimplex
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Defs
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology
import TauCeti.Analysis.Convex.StdSimplex.Faces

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
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.stdSimplexCongr`, in
`SymplecticGeometry/Topology/PL/Triangulation/StdSimplex.lean`); on indices it takes the image
under `e`. The isomorphism need not keep the orders of `ι` and `κ`; an order
isomorphism `e : ι ≃o κ` gives one through `e.toEquiv`.

The faces of the triangulation of `stdSimplex ι`, the full complex on `ι`, are the nonempty
subsets of `ι`, as are its strata; `SymplecticGeometry.PLCell.stdSimplexIdxOrderIso ι` is the
order isomorphism between the two that keeps the set of vertices. Its top element is the set of
all vertices, the greatest face of the triangulation.

The standard `n`-simplex `SymplecticGeometry.PLCell.simplex n : PLCell.{u}` is the case
`ι = ULift.{u} (Fin (n + 1))`, in every universe `u`; its lemmas restate those of
`stdSimplex` with `ULift (Fin (n + 1))` as vertices, and `simplex_dim_top` says that its top stratum
has dimension `n`. The identification of its faces with standard simplices of lower dimension is
in `SymplecticGeometry/AlgebraicTopology/ChainModel/Cell/Simplex/Basic.lean`.

## Main definitions

* `SymplecticGeometry.PLCell.stdSimplex ι`: the standard simplex on `ι`, stratified by its faces.
* `SymplecticGeometry.PLCell.stdSimplexFacet i`: the face of the standard simplex opposite to
  the vertex `i`.
* `SymplecticGeometry.PLCell.stdSimplexIdxOrderIso ι`: the faces of the triangulation of the
  standard simplex are its strata.
* `SymplecticGeometry.PLCell.stdSimplexCongr e`: the isomorphism of standard simplices along an
  equivalence of vertex types.
* `SymplecticGeometry.PLCell.simplex n`: the standard `n`-simplex, in any universe.

## Main results

* `SymplecticGeometry.PLCell.stdSimplex_stratum_le_iff`,
  `SymplecticGeometry.PLCell.stdSimplex_stratum_eq_iff`: the closed and open strata.
* `SymplecticGeometry.PLCell.exists_mem_eq_single_of_stdSimplex_stratum_le`: a point of an edge
  that lies in a closed face not containing the edge is a vertex of the edge.
* `SymplecticGeometry.PLCell.le_stdSimplexFacet_iff`,
  `SymplecticGeometry.PLCell.exists_le_stdSimplexFacet`: a stratum lies in the face opposite to
  `i` exactly when it misses `i`, and every proper stratum lies in such a face.
* `SymplecticGeometry.PLCell.stdSimplex_dim_stdSimplexFacet`,
  `SymplecticGeometry.PLCell.stdSimplex_dim_top_eq_dim_stdSimplexFacet_add_one`,
  `SymplecticGeometry.PLCell.exists_stdSimplexFacet_eq`,
  `SymplecticGeometry.PLCell.stdSimplex_dim_top_eq_add_one_iff`: the face opposite to a vertex
  has codimension one, and every stratum of codimension one is such a face.
* `SymplecticGeometry.PLCell.stdSimplexFacetEquiv`: hence the strata of codimension one correspond
  to the vertices.
* `SymplecticGeometry.PLCell.range_weights_stdSimplex_face`: the weights of the points of the
  face of the standard simplex at `V` form the convex hull of the coordinate vertices of `V`.
* `SymplecticGeometry.PLCell.stdSimplex_dim_top`: the top stratum has dimension
  `Fintype.card ι - 1`.
* `SymplecticGeometry.PLCell.simplex_dim_top`: the top stratum of the standard `n`-simplex has
  dimension `n`.
* `SymplecticGeometry.PLCell.simplex_card_sub_one_le`,
  `SymplecticGeometry.PLCell.simplex_card_sub_one_lt`: the other strata have smaller dimension.
* `SymplecticGeometry.PLCell.univ_mem_simplex_triangulation_K`,
  `SymplecticGeometry.PLCell.card_univ_simplex`: the set of all vertices of the standard
  `n`-simplex is a face of its triangulation, with `n + 1` vertices.
* `SymplecticGeometry.PLCell.card_face_simplex_eq`: a face `σ` of the triangulation of the
  standard simplex has `σ.card - 1 + 1` vertices, as many as the standard simplex of dimension
  `σ.card - 1`.
* `SymplecticGeometry.PLCell.coe_stdSimplexCongr`,
  `SymplecticGeometry.PLCell.coe_coe_stdSimplexCongr_idxIso_apply`: the maps of points and of
  indices of `stdSimplexCongr`.
* `SymplecticGeometry.PLCell.realizes_stdSimplexCongr`: the equivalence of vertices `e` realizes
  `stdSimplexCongr e`, which pushes barycentric weights forward along `e`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory Set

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
`dsimp` lemma, `simp only [stdSimplex_triangulation]` rewrites `(stdSimplex ι).triangulation` to
`OrderedTriangulation.stdSimplex ι`, so that the `OrderedTriangulation.stdSimplex_*` lemmas apply
to it.

It is not a `simp` lemma: `simp` would also rewrite `(stdSimplex ι).triangulation.ι` in implicit
type arguments, after which the general lemmas stated for `X.triangulation`, such as
`PLCell.Iso.faceOrderIso_apply_val`, no longer match when `X` is a standard simplex. -/
theorem stdSimplex_triangulation :
    (stdSimplex ι).triangulation = OrderedTriangulation.stdSimplex ι :=
  -- A bare `rfl`, not `(rfl)`: only then is this a `dsimp` lemma.
  rfl

/-- The top stratum of the standard simplex on `ι` is indexed by the set of all vertices. -/
@[simp]
theorem coe_top_stdSimplex : (Subtype.val (⊤ : (stdSimplex ι).Idx) : Finset ι) = Finset.univ :=
  (rfl)

instance : Nonempty (stdSimplex ι) :=
  inferInstanceAs (Nonempty (Convexity.StdSimplex ℝ ι))

/-- The standard simplex on `ι` is contractible, being convex. -/
instance : ContractibleSpace (stdSimplex ι) :=
  inferInstanceAs (ContractibleSpace (Convexity.StdSimplex ℝ ι))

instance : LocallyPathConnectedSpace (stdSimplex ι) :=
  inferInstanceAs (LocallyPathConnectedSpace (Convexity.StdSimplex ℝ ι))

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

/-- A point of the closed edge of the standard simplex at a pair of vertices `T` that also lies in
the closed face at some `V` not containing `T` is one of the two vertices of the edge. -/
theorem exists_mem_eq_single_of_stdSimplex_stratum_le {x : stdSimplex ι}
    {T V : (stdSimplex ι).Idx} (hT : T.val.card = 2) (hTV : ¬T ≤ V)
    (hxT : (stdSimplex ι).stratum x ≤ T) (hxV : (stdSimplex ι).stratum x ≤ V) :
    ∃ i ∈ T.val, x = Convexity.StdSimplex.single i := by
  classical
  rw [stdSimplex_stratum_le_iff] at hxT hxV
  have hlt : (T.val ∩ V.val).card < T.val.card :=
    Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
      fun h => hTV (Subtype.mk_le_mk.mpr (Finset.inter_eq_left.mp h))⟩
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp
    (Nat.le_of_lt_succ (hT ▸ hlt : _ < 2))
  have hx : (Convexity.StdSimplex.weights x).support = {i} :=
    (Convexity.StdSimplex.support_weights_nonempty x).subset_singleton_iff.mp
      ((Finset.subset_inter hxT hxV).trans hi)
  exact ⟨i, hxT (hx ▸ Finset.mem_singleton_self i),
    Convexity.StdSimplex.support_weights_eq_singleton.mp hx⟩

/-- The weights of the points of the face of the standard simplex at a nonempty set of vertices
`V` are the points of the convex hull of the coordinate vertices `Pi.single i 1`, `i ∈ V`. -/
theorem range_weights_stdSimplex_face (V : (stdSimplex ι).Idx) :
    (range fun x : (stdSimplex ι).face V => ⇑(Convexity.StdSimplex.weights x.val)) =
      convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V.val : Set ι)) := by
  classical
  ext y
  rw [TauCeti.mem_convexHull_pi_single_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨mem_range_self _, fun i hi => ?_⟩
    by_contra h
    exact hi (stdSimplex_stratum_le_iff.mp x.property (Finsupp.mem_support_iff.mpr h))
  · rintro ⟨⟨p, rfl⟩, hp⟩
    refine ⟨⟨p, stdSimplex_stratum_le_iff.mpr fun i hi => ?_⟩, rfl⟩
    by_contra h
    exact Finsupp.mem_support_iff.mp hi (hp i h)

/-- A stratum of the standard simplex other than the top one misses some vertex. -/
theorem exists_notMem_of_stdSimplex_ne_top {V : (stdSimplex ι).Idx} (hV : V ≠ ⊤) :
    ∃ i, i ∉ V.val := by
  by_contra! h
  exact hV (Subtype.ext ((Finset.eq_univ_of_forall h).trans (coe_top_stdSimplex ι).symm))

/-! ### The faces of codimension one -/

section Facet

variable [Nontrivial ι]

/-- The **face of the standard simplex opposite to the vertex `i`**: the stratum whose set of
vertices is that of all vertices but `i`. It is nonempty since `ι` has a second element. -/
def stdSimplexFacet (i : ι) : (stdSimplex ι).Idx :=
  ⟨Finset.univ.erase i, Finset.univ_nontrivial.erase_nonempty⟩

/-- The face opposite to `i` has the vertices other than `i`. -/
@[simp]
theorem coe_stdSimplexFacet [DecidableEq ι] (i : ι) :
    (stdSimplexFacet i).val = Finset.univ.erase i := by
  -- The definition erases `i` with the decidable equality of the order of `ι`.
  unfold stdSimplexFacet
  congr!

/-- A stratum lies in the face opposite to `i` exactly when `i` is not one of its vertices. -/
theorem le_stdSimplexFacet_iff {V : (stdSimplex ι).Idx} {i : ι} :
    V ≤ stdSimplexFacet i ↔ i ∉ V.val := by
  rw [← Subtype.coe_le_coe, coe_stdSimplexFacet]
  exact Finset.subset_erase.trans (and_iff_right (Finset.subset_univ _))

/-- The vertex `i` is not a vertex of the face opposite to `i`. -/
theorem notMem_stdSimplexFacet (i : ι) : i ∉ (stdSimplexFacet i).val :=
  le_stdSimplexFacet_iff.mp le_rfl

/-- The face opposite to a vertex is not the whole simplex. -/
theorem stdSimplexFacet_ne_top (i : ι) : stdSimplexFacet i ≠ ⊤ := fun h =>
  le_stdSimplexFacet_iff.mp h.ge (by rw [coe_top_stdSimplex]; exact Finset.mem_univ i)

/-- Every stratum other than the top one lies in the face opposite to some vertex. -/
theorem exists_le_stdSimplexFacet {V : (stdSimplex ι).Idx} (hV : V ≠ ⊤) :
    ∃ i, V ≤ stdSimplexFacet i :=
  (exists_notMem_of_stdSimplex_ne_top hV).imp fun _ => le_stdSimplexFacet_iff.mpr

/-- Faces opposite to distinct vertices are distinct. -/
theorem stdSimplexFacet_injective : Function.Injective (stdSimplexFacet (ι := ι)) :=
  fun i _ h => (Finset.erase_inj _ (Finset.mem_univ i)).mp (congrArg Subtype.val h)

/-- The face opposite to a vertex of the standard simplex on `ι` has `Fintype.card ι - 1`
vertices. -/
theorem card_stdSimplexFacet (i : ι) :
    (stdSimplexFacet i).val.card = Fintype.card ι - 1 := by
  rw [coe_stdSimplexFacet, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- A stratum that lies in the faces opposite to two distinct vertices `i` and `j` lies in a
stratum with `Fintype.card ι - 2` vertices that lies in both faces: the face whose vertices are
all but `i` and `j`. -/
theorem exists_le_stdSimplexFacet_inf {W : (stdSimplex ι).Idx} {i j : ι} (hij : i ≠ j)
    (hi : W ≤ stdSimplexFacet i) (hj : W ≤ stdSimplexFacet j) :
    ∃ V : (stdSimplex ι).Idx, W ≤ V ∧ V ≤ stdSimplexFacet i ∧ V ≤ stdSimplexFacet j ∧
      V.val.card = Fintype.card ι - 2 := by
  have hW : W.val ⊆ (Finset.univ.erase i).erase j :=
    Finset.subset_erase.2 ⟨Finset.subset_erase.2 ⟨Finset.subset_univ _,
      le_stdSimplexFacet_iff.1 hi⟩, le_stdSimplexFacet_iff.1 hj⟩
  refine ⟨⟨_, W.property.mono hW⟩, Subtype.coe_le_coe.1 hW, le_stdSimplexFacet_iff.2 ?_,
    le_stdSimplexFacet_iff.2 ?_, ?_⟩
  · simp
  · simp
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.sub_sub]

/-- A stratum with `Fintype.card ι - 2` vertices that lies in the faces opposite to two distinct
vertices `i` and `j` has as vertices all but `i` and `j`. -/
theorem coe_eq_erase_erase_of_le_stdSimplexFacet [DecidableEq ι] {V : (stdSimplex ι).Idx}
    {i j : ι} (hij : i ≠ j) (hi : V ≤ stdSimplexFacet i) (hj : V ≤ stdSimplexFacet j)
    (hV : V.val.card = Fintype.card ι - 2) : V.val = (Finset.univ.erase i).erase j := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨Finset.subset_erase.2
    ⟨Finset.subset_univ _, le_stdSimplexFacet_iff.1 hi⟩, le_stdSimplexFacet_iff.1 hj⟩) ?_
  rw [hV, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.sub_sub]

/-- The face opposite to a vertex of the standard simplex on `ι` has dimension
`Fintype.card ι - 2`, one less than the whole simplex. -/
theorem stdSimplex_dim_stdSimplexFacet (i : ι) :
    (stdSimplex ι).dim (stdSimplexFacet i) = Fintype.card ι - 2 := by
  rw [stdSimplex_dim, card_stdSimplexFacet, Nat.sub_sub]

/-- Every stratum of codimension one of the standard simplex on `ι` is the face opposite to a
vertex. -/
theorem exists_stdSimplexFacet_eq {s : (stdSimplex ι).Idx}
    (hs : (stdSimplex ι).dim ⊤ = (stdSimplex ι).dim s + 1) : ∃ i, stdSimplexFacet i = s := by
  rw [stdSimplex_dim_top, stdSimplex_dim] at hs
  -- `s` is a proper stratum, so it lies in the face opposite to some vertex `i`, and has as many
  -- vertices as that face.
  have hne : s ≠ ⊤ := fun h => by
    rw [h, coe_top_stdSimplex, Finset.card_univ] at hs
    omega
  obtain ⟨i, hi⟩ := exists_le_stdSimplexFacet hne
  refine ⟨i, (Subtype.ext (Finset.eq_of_subset_of_card_le (Subtype.coe_le_coe.mpr hi) ?_)).symm⟩
  rw [card_stdSimplexFacet]
  have := s.property.card_pos
  omega

/-- The face opposite to a vertex of the standard simplex on `ι` has codimension one. -/
theorem stdSimplex_dim_top_eq_dim_stdSimplexFacet_add_one (i : ι) :
    (stdSimplex ι).dim ⊤ = (stdSimplex ι).dim (stdSimplexFacet i) + 1 := by
  rw [stdSimplex_dim_top, stdSimplex_dim_stdSimplexFacet]
  have := Fintype.one_lt_card (α := ι)
  omega

/-- A stratum of the standard simplex on `ι` has codimension one exactly when it is the face
opposite to a vertex. -/
theorem stdSimplex_dim_top_eq_add_one_iff {s : (stdSimplex ι).Idx} :
    (stdSimplex ι).dim ⊤ = (stdSimplex ι).dim s + 1 ↔ ∃ i, stdSimplexFacet i = s :=
  ⟨exists_stdSimplexFacet_eq,
    fun ⟨i, hi⟩ => hi ▸ stdSimplex_dim_top_eq_dim_stdSimplexFacet_add_one i⟩

variable (ι) in
/-- **The strata of codimension one of the standard simplex are indexed by its vertices**: the
vertex `i` goes to the face opposite to it. -/
def stdSimplexFacetEquiv :
    ι ≃ {s : (stdSimplex ι).Idx // (stdSimplex ι).dim ⊤ = (stdSimplex ι).dim s + 1} :=
  Equiv.ofBijective
    (fun i => ⟨stdSimplexFacet i, stdSimplex_dim_top_eq_dim_stdSimplexFacet_add_one i⟩)
    ⟨fun _ _ h => stdSimplexFacet_injective (congrArg Subtype.val h),
      fun s => (exists_stdSimplexFacet_eq s.property).imp fun _ h => Subtype.ext h⟩

/-- The stratum that `stdSimplexFacetEquiv` gives a vertex is the face opposite to it. -/
@[simp]
theorem coe_stdSimplexFacetEquiv_apply (i : ι) :
    (stdSimplexFacetEquiv ι i).val = stdSimplexFacet i :=
  (rfl)

/-- A stratum of codimension one of the standard simplex is the face opposite to the vertex that
the inverse of `stdSimplexFacetEquiv` gives it. -/
@[simp]
theorem stdSimplexFacet_stdSimplexFacetEquiv_symm_apply
    (s : {s : (stdSimplex ι).Idx // (stdSimplex ι).dim ⊤ = (stdSimplex ι).dim s + 1}) :
    stdSimplexFacet ((stdSimplexFacetEquiv ι).symm s) = s.val :=
  congrArg Subtype.val ((stdSimplexFacetEquiv ι).apply_symm_apply s)

end Facet

/-! ### The faces of the triangulation -/

variable (ι) in
/-- The faces of the triangulation of the standard simplex on `ι`, the full complex on `ι`
(`OrderedTriangulation.stdSimplex_K`), are its nonempty sets of vertices, and so are its strata:
the order isomorphism between the two that keeps the set of vertices. The faces are stated for
`OrderedTriangulation.stdSimplex ι`, the form to which `stdSimplex_triangulation` rewrites the
triangulation of `stdSimplex ι`; faces of `(stdSimplex ι).triangulation.K` are accepted too. -/
def stdSimplexIdxOrderIso :
    @TauCeti.SetLike.Face ι _ _ (OrderedTriangulation.stdSimplex ι).K ≃o (stdSimplex ι).Idx where
  toEquiv := Equiv.subtypeEquivRight fun σ =>
    (Iff.of_eq (congrArg (σ ∈ ·) (OrderedTriangulation.stdSimplex_K ι))).trans
      TauCeti.AbstractSimplicialComplex.mem_top_iff
  -- Both orders are inclusion of the underlying sets of vertices.
  map_rel_iff' := Iff.rfl

/-- The stratum of the standard simplex that corresponds to a face of its triangulation has the
same set of vertices. -/
@[simp]
theorem coe_stdSimplexIdxOrderIso_apply
    (σ : @TauCeti.SetLike.Face ι _ _ (OrderedTriangulation.stdSimplex ι).K) :
    (stdSimplexIdxOrderIso ι σ).val = σ.val :=
  (rfl)

/-- The face of the triangulation of the standard simplex that corresponds to a stratum has the
same set of vertices. -/
@[simp]
theorem coe_stdSimplexIdxOrderIso_symm_apply (V : (stdSimplex ι).Idx) :
    ((stdSimplexIdxOrderIso ι).symm V).val = V.val :=
  (rfl)

variable (ι) in
/-- The greatest face of the triangulation of the standard simplex on `ι`, the face that
corresponds to the top stratum, is the set of all vertices. -/
theorem coe_stdSimplexIdxOrderIso_symm_top :
    ((stdSimplexIdxOrderIso ι).symm ⊤).val = (Finset.univ : Finset ι) := by
  rw [coe_stdSimplexIdxOrderIso_symm_apply, coe_top_stdSimplex]

/-- Every face of the triangulation of the standard simplex lies in the set of all vertices, the
face that corresponds to the top stratum. -/
theorem le_stdSimplexIdxOrderIso_symm_top
    (σ : @TauCeti.SetLike.Face ι _ _ (OrderedTriangulation.stdSimplex ι).K) :
    σ ≤ (stdSimplexIdxOrderIso ι).symm ⊤ :=
  (stdSimplexIdxOrderIso ι).le_symm_apply.mpr le_top

/-! ### Isomorphisms along equivalences of vertex types -/

variable {κ : Type u} [LinearOrder κ] [Fintype κ] [Nonempty κ]

/-- The **isomorphism of standard simplices along an equivalence** `e : ι ≃ κ` of vertex types:
a point goes to the point with its weights pushed forward along `e`, and a nonempty set of
vertices goes to its image under `e`. -/
def stdSimplexCongr (e : ι ≃ κ) : stdSimplex ι ⟶ stdSimplex κ where
  -- The triangulation of `stdSimplex ι` is `OrderedTriangulation.stdSimplex ι` by definition
  -- (`stdSimplex_triangulation`).
  toPLHomeomorph := OrderedTriangulation.PLHomeomorph.stdSimplexCongr e
  -- On indices, the order isomorphism of finite sets along `e`, restricted to nonempty ones.
  idxIso :=
    { toEquiv := e.finsetCongrOrderIso.toEquiv.subtypeEquiv fun _ => by
        rw [Equiv.toEquiv_finsetCongrOrderIso, Equiv.finsetCongr_apply, Finset.map_nonempty]
      -- `Equiv.subtypeEquiv_apply` holds by definition, and the order of a subtype is that of
      -- the values.
      map_rel_iff' := Subtype.coe_le_coe.symm.trans
        (e.finsetCongrOrderIso.le_iff_le.trans Subtype.coe_le_coe) }
  stratum_apply' x := Subtype.ext <| by
    rw [OrderedTriangulation.PLHomeomorph.coe_stdSimplexCongr,
      stdSimplex_stratum, stdSimplex_stratum, RelIso.coe_fn_mk, Equiv.subtypeEquiv_apply,
      Subtype.coe_mk, Subtype.coe_mk, OrderIso.coe_toEquiv, Equiv.finsetCongrOrderIso_apply,
      Subtype.coe_mk, Convexity.StdSimplex.weights_map, ← Equiv.coe_toEmbedding,
      Finsupp.support_mapDomain_embedding]

/-- The isomorphism `stdSimplexCongr e` pushes the weights of a point forward along `e`. -/
@[simp]
theorem coe_stdSimplexCongr (e : ι ≃ κ) :
    ⇑(stdSimplexCongr e) = Convexity.StdSimplex.map (R := ℝ) e := by
  rw [stdSimplexCongr, Iso.coe_mk, OrderedTriangulation.PLHomeomorph.coe_stdSimplexCongr]

/-- The isomorphism `stdSimplexCongr e` reads the weights of a point along `e.symm`. -/
theorem weights_stdSimplexCongr_apply (e : ι ≃ κ) (x : stdSimplex ι) (j : κ) :
    Convexity.StdSimplex.weights (stdSimplexCongr e x) j =
      Convexity.StdSimplex.weights (x : Convexity.StdSimplex ℝ ι) (e.symm j) := by
  rw [coe_stdSimplexCongr, Convexity.StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply]

/-- The equivalence of vertices `e` realizes the isomorphism `stdSimplexCongr e`: it pushes
barycentric coordinates forward along `e`. -/
theorem realizes_stdSimplexCongr (e : ι ≃ κ) :
    (stdSimplex ι).triangulation.Realizes (stdSimplex κ).triangulation e (stdSimplexCongr e) := by
  dsimp only [stdSimplex_triangulation]
  rw [coe_stdSimplexCongr]
  exact OrderedTriangulation.realizes_stdSimplex_map e

/-- The map of indices of `stdSimplexCongr e` takes the image under `e`. -/
@[simp]
theorem coe_coe_stdSimplexCongr_idxIso_apply (e : ι ≃ κ) (V : (stdSimplex ι).Idx) :
    ((stdSimplexCongr e).idxIso V).val = V.val.map e.toEmbedding :=
  e.finsetCongrOrderIso_apply V.val

/-- The isomorphism of standard simplices along the identity is the identity. -/
@[simp]
theorem stdSimplexCongr_refl : stdSimplexCongr (Equiv.refl ι) = 𝟙 (stdSimplex ι) :=
  ConcreteCategory.hom_ext _ _ fun x => by
    rw [coe_stdSimplexCongr, id_apply, Equiv.coe_refl, Convexity.StdSimplex.map_id', id]

/-- The inverse of the isomorphism along `e` is the isomorphism along `e.symm`. -/
@[simp]
theorem inv_stdSimplexCongr (e : ι ≃ κ) : inv (stdSimplexCongr e) = stdSimplexCongr e.symm :=
  ConcreteCategory.hom_ext _ _ fun x => by
    rw [← IsIso.hom_inv_id_apply (stdSimplexCongr e) (stdSimplexCongr e.symm x),
      coe_stdSimplexCongr, coe_stdSimplexCongr, Convexity.StdSimplex.map_map_symm]

/-- The isomorphisms along `e` and then along `e'` compose to the isomorphism along
`e.trans e'`. -/
@[simp]
theorem stdSimplexCongr_trans {ν : Type u} [LinearOrder ν] [Fintype ν] [Nonempty ν]
    (e : ι ≃ κ) (e' : κ ≃ ν) :
    stdSimplexCongr e ≫ stdSimplexCongr e' = stdSimplexCongr (e.trans e') :=
  ConcreteCategory.hom_ext _ _ fun x => by
    rw [comp_apply, coe_stdSimplexCongr, coe_stdSimplexCongr, coe_stdSimplexCongr,
      Equiv.coe_trans, Convexity.StdSimplex.map_comp]

/-! ### The standard `n`-simplex -/

/-- The **standard `n`-simplex** as a cell, in any universe: the standard simplex on the vertex
type `ULift (Fin (n + 1))`, that is Mathlib's `Convexity.StdSimplex ℝ (ULift (Fin (n + 1)))`,
triangulated by the full complex on its vertices and stratified by its faces. The strata are
indexed by the nonempty subsets `V` of `ULift (Fin (n + 1))`, ordered by inclusion, and the
stratum of `V` has dimension `V.card - 1`. The body is exposed, and `implicit_reducible` so that
`(simplex n).Idx` unfolds to `{V // V.Nonempty}` when implicit arguments are unified: then the
`simplex_*` lemmas on strata, such as `simplex_dim`, apply to faces written as `⟨V, hV⟩`. -/
@[expose, implicit_reducible]
def simplex (n : ℕ) : PLCell.{u} :=
  stdSimplex (ULift.{u} (Fin (n + 1)))

/-- The standard `n`-simplex is the standard simplex on `ULift (Fin (n + 1))`. -/
theorem simplex_eq_stdSimplex (n : ℕ) : simplex.{u} n = stdSimplex (ULift.{u} (Fin (n + 1))) :=
  (rfl)

/-- The standard `n`-simplex is contractible, being convex. -/
instance {n : ℕ} : ContractibleSpace (simplex.{u} n) :=
  inferInstanceAs (ContractibleSpace (stdSimplex (ULift.{u} (Fin (n + 1)))))

instance {n : ℕ} : LocallyPathConnectedSpace (simplex.{u} n) :=
  inferInstanceAs (LocallyPathConnectedSpace (stdSimplex (ULift.{u} (Fin (n + 1)))))

/-- The standard `0`-simplex has exactly one point. -/
instance : Unique (simplex.{u} 0) :=
  inferInstanceAs (Unique (Convexity.StdSimplex ℝ (ULift.{u} (Fin 1))))

/-- The standard `0`-simplex has exactly one stratum, its greatest one. -/
instance : Unique (simplex.{u} 0).Idx :=
  uniqueOfSubsingleton ⊤

/-- The standard `n`-simplex is triangulated by the full complex on `ULift (Fin (n + 1))`. As a
`dsimp` lemma, `simp only [simplex_triangulation]` rewrites `(simplex n).triangulation`, so that
the `OrderedTriangulation.stdSimplex_*` lemmas apply to it.

It is not a `simp` lemma: `simp` would also rewrite `(simplex n).triangulation.ι` in implicit
type arguments, after which the general lemmas stated for `X.triangulation`, such as
`PLCell.Iso.faceOrderIso_apply_val`, no longer match when `X` is a standard simplex. -/
theorem simplex_triangulation (n : ℕ) :
    (simplex.{u} n).triangulation = OrderedTriangulation.stdSimplex (ULift.{u} (Fin (n + 1))) :=
  -- A bare `rfl`, not `(rfl)`: only then is this a `dsimp` lemma.
  rfl

/-- The top stratum of the standard simplex is indexed by the set of all vertices. -/
@[simp]
theorem coe_top_simplex {n : ℕ} :
    (Subtype.val (⊤ : (simplex.{u} n).Idx) : Finset (ULift.{u} (Fin (n + 1)))) = Finset.univ :=
  (rfl)

/-- The closed stratum of `V` in the standard simplex is triangulated by the full simplex on
`V`. -/
@[simp]
theorem simplex_subcomplex {n : ℕ} (V : (simplex.{u} n).Idx) :
    (simplex.{u} n).subcomplex V = PreAbstractSimplicialComplex.simplex V.val :=
  (rfl)

/-- The stratum of `V` in the standard simplex has dimension `V.card - 1`. -/
@[simp]
theorem simplex_dim {n : ℕ} (V : (simplex.{u} n).Idx) : (simplex.{u} n).dim V = V.val.card - 1 :=
  (rfl)

/-- The standard `n`-simplex has `n + 1` vertices. -/
theorem card_univ_simplex {n : ℕ} :
    (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).card = n + 1 := by
  simp

/-- The top stratum of the standard `n`-simplex has dimension `n`. -/
theorem simplex_dim_top {n : ℕ} : (simplex.{u} n).dim ⊤ = n := by
  rw [simplex_dim, coe_top_simplex, card_univ_simplex, Nat.add_sub_cancel]

/-- A stratum of the standard `n`-simplex has dimension at most `n`. -/
theorem simplex_card_sub_one_le {n : ℕ} (V : (simplex.{u} n).Idx) : V.val.card - 1 ≤ n := by
  have := Finset.card_le_univ V.val
  rw [Fintype.card_ulift, Fintype.card_fin] at this
  omega

/-- A stratum of the standard `n`-simplex other than the top one has dimension less than `n`. -/
theorem simplex_card_sub_one_lt {n : ℕ} {V : (simplex.{u} n).Idx} (hV : V ≠ ⊤) :
    V.val.card - 1 < n := by
  have := (Finset.card_lt_iff_ne_univ V.val).mpr
    fun h => hV (Subtype.ext (h.trans coe_top_simplex.symm))
  rw [Fintype.card_ulift, Fintype.card_fin] at this
  have := V.property.card_pos
  omega

/-- The set of all vertices of the standard `n`-simplex is a face of its triangulation. -/
theorem univ_mem_simplex_triangulation_K {n : ℕ} :
    (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))) ∈ (simplex.{u} n).triangulation.K :=
  TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty

/-- A face `σ` of the triangulation of the standard simplex is nonempty, so `σ.card` is
`σ.card - 1 + 1`, the number of vertices of the standard simplex of dimension `σ.card - 1`. -/
theorem card_face_simplex_eq {n : ℕ} (σ : TauCeti.SetLike.Face (simplex.{u} n).triangulation.K) :
    σ.val.card = σ.val.card - 1 + 1 :=
  (Nat.sub_one_add_one (Finset.card_ne_zero.mpr
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mp σ.property))).symm

/-- The face of the triangulation of the standard `n`-simplex that corresponds to the top stratum,
the set of all vertices, has `n + 1` vertices. -/
theorem card_coe_stdSimplexIdxOrderIso_symm_top_sub_one {n : ℕ} :
    ((stdSimplexIdxOrderIso _).symm (⊤ : (simplex.{u} n).Idx)).val.card - 1 = n := by
  rw [coe_stdSimplexIdxOrderIso_symm_apply]
  exact simplex_dim_top

/-- The stratum of a point of the standard simplex is the support of its weights. -/
theorem simplex_stratum {n : ℕ} (x : simplex.{u} n) :
    (simplex.{u} n).stratum x =
      ⟨(Convexity.StdSimplex.weights x).support,
        Convexity.StdSimplex.support_weights_nonempty x⟩ :=
  (rfl)

/-- A point of the standard simplex lies in the closed stratum of `V` exactly when its weights
are supported in `V`. -/
@[simp]
theorem simplex_stratum_le_iff {n : ℕ} {x : simplex.{u} n} {V : (simplex.{u} n).Idx} :
    (simplex.{u} n).stratum x ≤ V ↔ (Convexity.StdSimplex.weights x).support ⊆ V.val :=
  stdSimplex_stratum_le_iff

/-- A point of the standard simplex lies in the open stratum of `V` exactly when the support of
its weights is `V`. -/
@[simp]
theorem simplex_stratum_eq_iff {n : ℕ} {x : simplex.{u} n} {V : (simplex.{u} n).Idx} :
    (simplex.{u} n).stratum x = V ↔ (Convexity.StdSimplex.weights x).support = V.val :=
  stdSimplex_stratum_eq_iff

end PLCell

end SymplecticGeometry

end
