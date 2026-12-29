/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import TauCeti.Combinatorics.PosetPolytope.Basic
public import TauCeti.Data.Fin.Tuple.Spacing
import SymplecticGeometry.Algebra.BigOperators.Powerset
import SymplecticGeometry.Analysis.Calculus.AddTorsor.AffineMap
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
import SymplecticGeometry.Data.Fin.Tuple.Spacing
import SymplecticGeometry.LinearAlgebra.Finsupp.Pi
import SymplecticGeometry.Order.Interval.Finset.Fin
public import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.LinearAlgebra.Fin.PartialSums
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Ordered coordinates on the simplex

This file describes the vertices of the `n`-simplex in ordered coordinates and the affine maps
between simplices given by maps of vertices. In these coordinates the simplex is Tau Ceti's order
polytope `TauCeti.orderPolytope (Fin n)`, the set of `x : Fin n → ℝ` with
`0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`; it is convex and compact with nonempty interior
(`TauCeti.convex_orderPolytope`, `TauCeti.isCompact_orderPolytope` and
`TauCeti.interior_orderPolytope_nonempty`, in Tau Ceti's
`TauCeti.Combinatorics.PosetPolytope.Vertices` and `TauCeti.Combinatorics.PosetPolytope.Facets`).
Its vertex `simplexVertex n i`, for `i : Fin (n + 1)`, has its first `n - i` coordinates equal
to `0` and the others equal to `1`. So vertex `0` is the origin and vertex `n` is the point with
all coordinates `1`, and the vertices are the points of the simplex whose coordinates are all `0`
or `1` (`exists_simplexVertex_eq_iff`). In a point `x` of the simplex the coordinates equal to `1`,
and also the positive ones, form an upper set of `Fin n`
(`TauCeti.isUpperSet_setOfPred_apply_eq_one`, `TauCeti.isUpperSet_setOfPred_apply_pos`), so by
`Fin.mem_iff_le_card_add_of_isUpperSet` they are the last `#{k | x k = 1}`, respectively
`#{k | 0 < x k}`, coordinates
(`apply_eq_one_iff_le_card_add`, `apply_pos_iff_le_card_add`). The first count is at most the
second, with equality exactly at the vertices (`card_filter_eq_one_eq_card_filter_pos_iff`), and
vertex `i` has `i` coordinates equal to `1` (`card_filter_simplexVertex_eq_one`).

A map of vertices `f : Fin (m + 1) → Fin (n + 1)`, monotone or not, gives the affine map
`simplexCoordsMap f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)` that sends vertex `i` to vertex `f i`; a
morphism `f` of `SimplexCategory` acts through `simplexCoordsMap f.toOrderHom`. It is defined
on the whole space, so that it is smooth, and it maps `orderPolytope (Fin m)` into
`orderPolytope (Fin n)` (`mapsTo_simplexCoordsMap`). These maps are functorial
(`simplexCoordsMap_id`, `simplexCoordsMap_comp`).

The map is built through barycentric coordinates: `simplexCoordsToBary n` sends a point to
its barycentric coordinates on `Fin (n + 1) → ℝ`, with respect to the vertices above, and
`baryToSimplexCoords n` goes back. In between acts Mathlib's `FunOnFinite.linearMap ℝ ℝ f`,
which sums weights over the fibres of `f`. This construction follows Tau Ceti's
`TauCeti.simplexMapAmbient`, which does the same in corner coordinates on
`EuclideanSpace ℝ (Fin n)`, where `TauCeti.fullSimplex` has vertex `0` at the origin and the other
vertices at the basis vectors. The barycentric coordinates are Tau Ceti's gaps
`TauCeti.tupleSpacings 0 1 x`, read in the reverse order, so their sum is one by
`TauCeti.sum_tupleSpacings`; the two passages are inverse to each other on the hyperplane of sum
one (`simplexCoordsToBary_baryToSimplexCoords`,
`baryToSimplexCoords_simplexCoordsToBary`), by `TauCeti.sum_Iic_tupleSpacings` and the
injectivity of `TauCeti.partialSumsLinearEquiv`. They exchange `orderPolytope (Fin n)` and the
nonnegative weights of sum one (`simplexCoordsToBary_nonneg`,
`sum_simplexCoordsToBary`, `baryToSimplexCoords_mem_orderPolytope`). Normalizing the squares
of the coordinates of a nonzero `z : Fin (n + 1) → ℝ` gives such weights, so the simplex is the
image of a compact set by a map defined and smooth on an open neighbourhood of that set
(`exists_contDiffOn_mapsTo_surjOn_orderPolytope`). A point `x` moves by barycentric weights `c`
to `moveOffPoint x c`, whose barycentric coordinates are those of `x` scaled by `1 - ∑ c`, plus
`c` (`simplexCoordsToBary_moveOffPoint`); for `x` in the simplex and `c` nonnegative with sum at
most `1` it stays in the simplex (`moveOffPoint_mem_orderPolytope`).

So the simplex is the convex hull of its vertices (`convexHull_range_simplexVertex`), and the
barycentric coordinates give a homeomorphism `orderPolytopeHomeomorphStdSimplex n` with Mathlib's
standard simplex `Convexity.StdSimplex ℝ (Fin (n + 1))`, which sends vertex `i` to the point mass
at `i` and intertwines `simplexCoordsRestrict f` with `Convexity.StdSimplex.map f`. Finally, the
affine map `simplexCoordsToCorner n` keeps the barycentric coordinates of the vertices other
than `0`, and so passes to Tau Ceti's corner coordinates: it sends vertex `i` to vertex `i` of
`TauCeti.fullSimplex n` (`simplexCoordsToCorner_simplexVertex`) and conjugates
`simplexCoordsMap f` to `TauCeti.simplexMapAmbient f`, for the same `f`
(`simplexCoordsToCorner_simplexCoordsMap`).
For a map of vertices `e`, the affine map `simplexFaceRetract e` goes the other way: it keeps
the barycentric coordinates of `x` at the vertices `e l` for `l ≠ 0`, drops the others, and puts
what remains of the total one at vertex `0`. So its barycentric coordinates are those of `x` at
the vertices `e l` when these sum to one. For an injective `e` it is a left
inverse of `simplexCoordsMap e` on the whole space (`simplexFaceRetract_simplexCoordsMap`), sends
the `n`-simplex into the `m`-simplex, and is the inverse of `simplexCoordsMap e` between the face
`simplexCoordsMap e '' orderPolytope (Fin m)` and the `m`-simplex
(`invOn_simplexFaceRetract_simplexCoordsMap`).

The last section extends functions from the boundary of the `(n + 1)`-simplex to the whole
simplex. Given functions `g i : orderPolytope (Fin n) → F`, one for each face `i : Fin (n + 2)`,
that agree where the faces meet, `simplexBoundaryExtension g` is a function on
`orderPolytope (Fin (n + 1))` that restricts to `g i` on the face `i`
(`simplexBoundaryExtension_simplexCoordsRestrict_succAbove`). It is a finite sum
`∑ j, simplexExtCoeff j x • g (simplexExtFace j) (simplexExtMap j x)` with smooth coefficients
and affine maps `simplexExtMap j` that send the simplex into the face simplex, all independent
of `g` and `F`, so that it applies to families with parameters. The construction, with `t` the
barycentric coordinates: for a vertex `v`, moving the weights of a set `S` of other vertices to `v`
(`simplexCoordsMap (S.piecewise (fun _ ↦ v) id)`) maps the simplex onto a face; near `v` the
simplex is an orthant, and the alternating sum over the nonempty `S` of the values at these
points is the usual inclusion–exclusion extension from the coordinate hyperplanes of an orthant,
correct on every face that contains `v`. Weighting it by `t v`, which vanishes on the face
opposite `v`, and summing over `v` gives an extension correct on every face. The alternating sum
cancels by `Finset.sum_powerset_neg_one_pow_card_smul_eq_zero`.
The same sum, applied to functions `G i` defined on all of `Fin n → ℝ` and depending on a
parameter, is `simplexBoundaryExtensionFamily G`; it agrees with `simplexBoundaryExtension` on the
simplex, and is `C^k` on the simplex times a set of parameters, in a normed space
(`contDiffOn_simplexBoundaryExtensionFamily`) or a manifold
(`contMDiffOn_simplexBoundaryExtensionFamily`), when the `G i` are.
`apply_eq_apply_of_simplexCoordsMap_succAbove_eq` derives the agreement of the `g i` from the
simplicial identities, in the form of Tau Ceti's `SSet.boundary.IsCompatible` for the faces of a
map out of the boundary `∂Δ[n + 1]`.
If the data on each face are constant near the vertices of the face, then near a vertex `v` of
the `(n + 1)`-simplex every point of the boundary carries the value at `v`
(`eventually_forall_simplexCoordsMap_succAbove_eq_imp`): the face opposite `v` keeps away from
`v`, and on a face through `v` the retraction `simplexFaceRetract` stays close to the vertex of
the face over `v`.

The ordered coordinates are those in which families of data over simplices are written in Floer
theory, for instance the families of Floer data that index the thickened moduli spaces of Floer
trajectories.

## Main definitions

* `simplexVertex n i`;
* `simplexCoordsToBary n`, `baryToSimplexCoords n`;
* `simplexCoordsMap f`, and its restriction `simplexCoordsRestrict f` to the simplices;
* `orderPolytopeHomeomorphStdSimplex n`;
* `simplexCoordsToCorner n`;
* `simplexFaceRetract e`, which inverts `simplexCoordsMap e` on its image for an injective `e`;
* `simplexBoundaryExtension g`, with `simplexExtCoeff`, `simplexExtFace` and `simplexExtMap`;
* `simplexBoundaryExtensionFamily G`, the same formula for families with a parameter.

## Main results

* `exists_contDiffOn_mapsTo_surjOn_orderPolytope`: some `φ`, smooth on an open `U` of
  `Fin (n + 1) → ℝ`, sends `U` into the simplex `orderPolytope (Fin n)` and a compact subset of
  `U` onto it.
* `exists_contDiffOn_forall_exists_eq_orderPolytope`: the same, with `φ` a map to the simplex.
* `exists_isCompact_forall_exists_tendsto_subseq_orderPolytope`: with such a `φ`, every sequence
  `b_k` in the simplex has parameters `p_k` in the compact set with `φ p_k = b_k`, and a
  subsequence along which `p_k` tends to some `p₀` and `b_k` to `φ p₀`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
-/

public section

open Convexity Finset Set TauCeti
open scoped Topology

namespace SymplecticGeometry

/-! ### Counting the coordinates of a point of the simplex -/

/-- The coordinate `k` of a point `x` of the simplex is `1` exactly when `k` is among the last
`#{l | x l = 1}` indices. -/
theorem apply_eq_one_iff_le_card_add {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (k : Fin n) : x k = 1 ↔ n ≤ #{l | x l = 1} + k := by
  rw [← Fin.mem_iff_le_card_add_of_isUpperSet
    (by simpa using isUpperSet_setOfPred_apply_eq_one hx), mem_filter]
  simp

/-- The coordinate `k` of a point `x` of the simplex is positive exactly when `k` is among the
last `#{l | 0 < x l}` indices. -/
theorem apply_pos_iff_le_card_add {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (k : Fin n) : 0 < x k ↔ n ≤ #{l | 0 < x l} + k := by
  rw [← Fin.mem_iff_le_card_add_of_isUpperSet (by simpa using isUpperSet_setOfPred_apply_pos hx),
    mem_filter]
  simp

/-- A point `x : Fin n → ℝ`, in the simplex or not, has no more coordinates equal to `1` than
positive coordinates. -/
theorem card_filter_eq_one_le_card_filter_pos {n : ℕ} (x : Fin n → ℝ) :
    #{k | x k = 1} ≤ #{k | 0 < x k} :=
  Finset.card_le_card <| monotone_filter_right _ fun _ _ hk ↦ hk ▸ one_pos

/-! ### The vertices of the simplex -/

/-- The vertex `i` of the simplex `orderPolytope (Fin n)`: its coordinate `k` is `1` if
`n ≤ i + k` and `0` otherwise, so its first `n - i` coordinates are `0` and the others are `1`. -/
def simplexVertex (n : ℕ) (i : Fin (n + 1)) : Fin n → ℝ :=
  fun k ↦ if n ≤ (i : ℕ) + k then 1 else 0

theorem simplexVertex_apply (n : ℕ) (i : Fin (n + 1)) (k : Fin n) :
    simplexVertex n i k = if n ≤ (i : ℕ) + k then 1 else 0 :=
  (rfl)

@[simp]
theorem simplexVertex_mem (n : ℕ) (i : Fin (n + 1)) :
    simplexVertex n i ∈ orderPolytope (Fin n) := by
  refine mem_orderPolytope.2 ⟨fun k ↦ ⟨?_, ?_⟩, fun k l hkl ↦ ?_⟩ <;>
    simp only [simplexVertex_apply]
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · have : (k : ℕ) ≤ l := hkl
    split_ifs <;> first | omega | norm_num

/-- The vertex `0` of the simplex is the origin. -/
@[simp]
theorem simplexVertex_zero (n : ℕ) : simplexVertex n 0 = 0 := by
  ext k
  simp [simplexVertex_apply, k.isLt]

/-- The vertex `n` of the simplex is the point with all coordinates `1`. -/
@[simp]
theorem simplexVertex_last (n : ℕ) : simplexVertex n (Fin.last n) = 1 := by
  ext k
  simp [simplexVertex_apply]

theorem simplexVertex_injective (n : ℕ) : Function.Injective (simplexVertex n) := by
  intro i j h
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this h.symm (Ne.symm hij) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij))
  have : (i : ℕ) < j := hlt
  have hk : n - j < n := by omega
  have := congrFun h ⟨n - j, hk⟩
  simp only [simplexVertex_apply] at this
  split_ifs at this <;> first | omega | norm_num at this

/-- The vertices of the simplex `orderPolytope (Fin n)` are its points whose coordinates are all
`0` or `1`. -/
theorem exists_simplexVertex_eq_iff {n : ℕ} {x : Fin n → ℝ} :
    (∃ i, simplexVertex n i = x) ↔ x ∈ orderPolytope (Fin n) ∧ ∀ k, x k = 0 ∨ x k = 1 := by
  refine ⟨?_, fun ⟨hx, h01⟩ ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    refine ⟨simplexVertex_mem n i, fun k ↦ ?_⟩
    rw [simplexVertex_apply]
    split_ifs <;> simp
  refine ⟨⟨#{l | x l = 1}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩,
    funext fun k ↦ ?_⟩
  have hk := apply_eq_one_iff_le_card_add hx k
  rw [simplexVertex_apply]
  split_ifs with h
  · exact (hk.2 h).symm
  · exact ((h01 k).resolve_right fun h1 ↦ h (hk.1 h1)).symm

/-- The vertex `simplexVertex n i` has exactly `i` coordinates equal to `1`. -/
theorem card_filter_simplexVertex_eq_one (n : ℕ) (i : Fin (n + 1)) :
    #{k | simplexVertex n i k = 1} = i := by
  have : (univ.filter fun k ↦ simplexVertex n i k = 1) =
      univ.filter fun k : Fin n ↦ ¬ (k : ℕ) < n - i := by
    ext k
    simp only [mem_filter, simplexVertex_apply]
    split_ifs <;> simp <;> omega
  rw [this, filter_not, card_univ_sdiff, Fin.card_filter_val_lt, Fintype.card_fin]
  omega

/-- A point of the simplex is a vertex exactly when as many of its coordinates are positive as
are equal to `1`. -/
theorem card_filter_eq_one_eq_card_filter_pos_iff {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderPolytope (Fin n)) :
    #{k | x k = 1} = #{k | 0 < x k} ↔ ∃ i, simplexVertex n i = x := by
  rw [exists_simplexVertex_eq_iff]
  refine ⟨fun h ↦ ⟨hx, fun k ↦ ?_⟩, fun ⟨_, h01⟩ ↦ ?_⟩
  · refine ((apply_mem_Icc_of_mem_orderPolytope hx k).1.eq_or_lt).imp Eq.symm fun hk ↦ ?_
    rw [apply_eq_one_iff_le_card_add hx, h]
    exact (apply_pos_iff_le_card_add hx k).1 hk
  · refine le_antisymm (card_filter_eq_one_le_card_filter_pos x) (card_le_card fun k hk ↦ ?_)
    rw [mem_filter] at hk ⊢
    exact ⟨hk.1, (h01 k).resolve_left hk.2.ne'⟩

/-! ### Barycentric coordinates -/

/-- The barycentric coordinates of a point of `Fin n → ℝ` with respect to the vertices
`simplexVertex n i`: the coordinate `i` of `simplexCoordsToBary n x` is the gap
`tupleSpacings 0 1 x (Fin.rev i)`, that is `x (n - i) - x (n - i - 1)`, where `x n` is read as `1`
and `x (-1)` as `0`. -/
noncomputable def simplexCoordsToBary (n : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x i := tupleSpacings 0 1 x i.rev
  linear :=
    { toFun v i := tupleSpacings 0 0 v i.rev
      map_add' v w := by
        ext i
        simpa using congrFun (tupleSpacings_add 0 0 0 0 v w) i.rev
      map_smul' c v := by
        ext i
        simpa using congrFun (tupleSpacings_smul c 0 0 v) i.rev }
  map_vadd' x v := by
    ext i
    simpa using congrFun (tupleSpacings_add 0 0 0 1 v x) i.rev

theorem simplexCoordsToBary_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin (n + 1)) :
    simplexCoordsToBary n x i = tupleSpacings 0 1 x i.rev :=
  (rfl)

/-- The linear part of `simplexCoordsToBary n` sends `v` to its gaps between the endpoints `0`
and `0`, read in the reverse order. -/
theorem simplexCoordsToBary_linear_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin (n + 1)) :
    (simplexCoordsToBary n).linear v i = tupleSpacings 0 0 v i.rev :=
  (rfl)

/-- The point of `Fin n → ℝ` with barycentric coordinates `y`: its coordinate `k` is the sum of
the `y i` with `n ≤ i + k`. It is linear, also off the hyperplane of sum one. -/
noncomputable def baryToSimplexCoords (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y k := ∑ i : Fin (n + 1) with n ≤ i.val + k.val, y i
  map_add' y z := by
    ext k
    simp [sum_add_distrib]
  map_smul' c y := by
    ext k
    simp [mul_sum]

theorem baryToSimplexCoords_apply (n : ℕ) (y : Fin (n + 1) → ℝ) (k : Fin n) :
    baryToSimplexCoords n y k = ∑ i : Fin (n + 1) with n ≤ i.val + k.val, y i :=
  (rfl)

@[simp]
theorem sum_simplexCoordsToBary (n : ℕ) (x : Fin n → ℝ) : ∑ i, simplexCoordsToBary n x i = 1 := by
  simp only [simplexCoordsToBary_apply]
  simpa only [Fin.revPerm_apply, sum_tupleSpacings, sub_zero] using
    Equiv.sum_comp Fin.revPerm (tupleSpacings 0 1 x)

/-- The coordinate `k` of `baryToSimplexCoords n y` is the sum of the first `k + 1` barycentric
coordinates of `y`, taken in the reverse order. -/
theorem baryToSimplexCoords_apply_eq_sum_Iic (n : ℕ) (y : Fin (n + 1) → ℝ) (k : Fin n) :
    baryToSimplexCoords n y k = ∑ l ∈ Iic k.castSucc, y l.rev := by
  have h : ({i : Fin (n + 1) | n ≤ i.val + k.val} : Finset _) = Finset.Ici k.castSucc.rev := by
    ext i
    simp [Fin.le_def]
  simp only [baryToSimplexCoords_apply, h, ← Fin.map_revPerm_Iic, sum_map, Equiv.coe_toEmbedding,
    Fin.revPerm_apply]

/-- On the hyperplane of sum one, `simplexCoordsToBary n` undoes `baryToSimplexCoords n`. -/
theorem simplexCoordsToBary_baryToSimplexCoords {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy : ∑ i, y i = 1) : simplexCoordsToBary n (baryToSimplexCoords n y) = y := by
  suffices h : (fun l : Fin (n + 1) ↦ simplexCoordsToBary n (baryToSimplexCoords n y) l.rev) =
      fun l ↦ y l.rev by
    ext i
    simpa using congrFun h i.rev
  refine (partialSumsLinearEquiv ℝ (n + 1)).injective (funext fun j ↦ ?_)
  simp only [partialSumsLinearEquiv_apply_eq_sum_Iic, simplexCoordsToBary_apply, Fin.rev_rev,
    sum_Iic_tupleSpacings, sub_zero]
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, ← hy, Finset.eq_univ_of_forall fun l ↦ Finset.mem_Iic.2 (Fin.le_last l)]
    simpa only [Fin.revPerm_apply] using (Equiv.sum_comp Fin.revPerm y).symm
  | cast k => rw [Fin.snoc_castSucc, baryToSimplexCoords_apply_eq_sum_Iic]

@[simp]
theorem baryToSimplexCoords_simplexCoordsToBary (n : ℕ) (x : Fin n → ℝ) :
    baryToSimplexCoords n (simplexCoordsToBary n x) = x := by
  ext k
  simp only [baryToSimplexCoords_apply_eq_sum_Iic, simplexCoordsToBary_apply, Fin.rev_rev,
    sum_Iic_tupleSpacings, Fin.snoc_castSucc, sub_zero]

@[simp]
theorem baryToSimplexCoords_single (n : ℕ) (i : Fin (n + 1)) :
    baryToSimplexCoords n (Pi.single i 1) = simplexVertex n i := by
  ext k
  rw [baryToSimplexCoords_apply, simplexVertex_apply, sum_filter, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

@[simp]
theorem simplexCoordsToBary_simplexVertex (n : ℕ) (i : Fin (n + 1)) :
    simplexCoordsToBary n (simplexVertex n i) = Pi.single i 1 := by
  rw [← baryToSimplexCoords_single, simplexCoordsToBary_baryToSimplexCoords (by simp)]

/-- The barycentric coordinates of a point of the simplex `orderPolytope (Fin n)` are
nonnegative; their sum is `1` by `sum_simplexCoordsToBary`. -/
theorem simplexCoordsToBary_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i : Fin (n + 1)) : 0 ≤ simplexCoordsToBary n x i := by
  exact (tupleSpacings_nonneg_iff 0 1 x).2 ⟨monotone_of_mem_orderPolytope hx,
    fun k ↦ (apply_mem_Icc_of_mem_orderPolytope hx k).1,
    fun k ↦ (apply_mem_Icc_of_mem_orderPolytope hx k).2, zero_le_one⟩ i.rev

/-- The barycentric coordinate of a point `x` of the simplex at the vertex `i` that counts its
positive coordinates, `i = #{k | 0 < x k}`, is positive. This coordinate is the gap between the
coordinates `n - i` and `n - i - 1` of `x`, read as `1` and `0` where they fall outside; the first
is positive and the second is `0` by `apply_pos_iff_le_card_add`. -/
theorem simplexCoordsToBary_pos_of_val_eq_card {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderPolytope (Fin n)) {i : Fin (n + 1)} (hi : (i : ℕ) = #{k | 0 < x k}) :
    0 < simplexCoordsToBary n x i := by
  have hrev : (i.rev : ℕ) + #{k | 0 < x k} = n := by
    rw [Fin.val_rev, ← hi]
    have := i.isLt
    omega
  rw [simplexCoordsToBary_apply, tupleSpacings_apply, Fin.cons_succ]
  generalize i.rev = j at hrev
  have hlo : (Fin.cons 0 (Fin.snoc x 1) : Fin (n + 2) → ℝ) j.castSucc = 0 := by
    induction j using Fin.cases with
    | zero => rw [Fin.castSucc_zero, Fin.cons_zero]
    | succ k =>
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
      refine le_antisymm (not_lt.1 fun hk ↦ ?_) (apply_mem_Icc_of_mem_orderPolytope hx k).1
      have := (apply_pos_iff_le_card_add hx k).1 hk
      rw [Fin.val_succ] at hrev
      omega
  rw [hlo, sub_zero]
  induction j using Fin.lastCases with
  | last => simp
  | cast k =>
    rw [Fin.snoc_castSucc]
    exact (apply_pos_iff_le_card_add hx k).2 (by rw [Fin.val_castSucc] at hrev; omega)

/-- Nonnegative weights of sum at most one give a point of the simplex `orderPolytope (Fin n)`. -/
theorem baryToSimplexCoords_mem_orderPolytope_of_sum_le {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy₀ : ∀ i, 0 ≤ y i) (hy₁ : ∑ i, y i ≤ 1) :
    baryToSimplexCoords n y ∈ orderPolytope (Fin n) := by
  refine mem_orderPolytope.2 ⟨fun k ↦ ⟨?_, ?_⟩, fun k l hkl ↦ ?_⟩
  · rw [baryToSimplexCoords_apply]
    exact sum_nonneg fun i _ ↦ hy₀ i
  · rw [baryToSimplexCoords_apply]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ hy₀ i).trans hy₁
  · have : (k : ℕ) ≤ l := hkl
    simp only [baryToSimplexCoords_apply]
    exact sum_le_sum_of_subset_of_nonneg
      (monotone_filter_right _ fun i _ h ↦ by omega)
      fun i _ _ ↦ hy₀ i

/-- Nonnegative barycentric coordinates of sum one give a point of the simplex
`orderPolytope (Fin n)`. -/
theorem baryToSimplexCoords_mem_orderPolytope {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy₀ : ∀ i, 0 ≤ y i) (hy₁ : ∑ i, y i = 1) :
    baryToSimplexCoords n y ∈ orderPolytope (Fin n) :=
  baryToSimplexCoords_mem_orderPolytope_of_sum_le hy₀ hy₁.le

/-- The point with barycentric coordinates `(1 - ∑ c) • λ + c`, where `λ` are the barycentric
coordinates of `x`. It lies in the simplex when `x` does and `c` is nonnegative with sum at most
`1` (`moveOffPoint_mem_orderPolytope`). -/
noncomputable def moveOffPoint {n : ℕ} (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  baryToSimplexCoords n ((1 - ∑ i, c i) • simplexCoordsToBary n x + c)

theorem moveOffPoint_def {n : ℕ} (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ) :
    moveOffPoint x c = baryToSimplexCoords n ((1 - ∑ i, c i) • simplexCoordsToBary n x + c) :=
  (rfl)

/-- In the coordinates of the simplex, `moveOffPoint x c` is `(1 - ∑ c) • x` plus the point with
barycentric coordinates `c` in the linear extension `baryToSimplexCoords`. -/
theorem moveOffPoint_eq {n : ℕ} (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ) :
    moveOffPoint x c = (1 - ∑ i, c i) • x + baryToSimplexCoords n c := by
  rw [moveOffPoint_def, map_add, map_smul, baryToSimplexCoords_simplexCoordsToBary]

@[simp]
theorem moveOffPoint_zero {n : ℕ} (x : Fin n → ℝ) : moveOffPoint x 0 = x := by
  simp [moveOffPoint_eq]

/-- The barycentric coordinates of `moveOffPoint x c` are `(1 - ∑ c) • λ + c`. -/
theorem simplexCoordsToBary_moveOffPoint {n : ℕ} (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ) :
    simplexCoordsToBary n (moveOffPoint x c) = (1 - ∑ i, c i) • simplexCoordsToBary n x + c := by
  rw [moveOffPoint_def, simplexCoordsToBary_baryToSimplexCoords]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_simplexCoordsToBary]

/-- A point of the simplex moved by nonnegative barycentric coordinates `c` with sum at most `1`
stays in the simplex. -/
theorem moveOffPoint_mem_orderPolytope {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    {c : Fin (n + 1) → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i ≤ 1) :
    moveOffPoint x c ∈ orderPolytope (Fin n) := by
  refine baryToSimplexCoords_mem_orderPolytope (fun i ↦ ?_) ?_
  · have := simplexCoordsToBary_nonneg hx i
    have := hc₀ i
    have : 0 ≤ 1 - ∑ i, c i := sub_nonneg.2 hc₁
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_simplexCoordsToBary]

theorem simplexCoordsToBary_injective (n : ℕ) : Function.Injective (simplexCoordsToBary n) :=
  Function.LeftInverse.injective (baryToSimplexCoords_simplexCoordsToBary n)

/-! ### The affine maps of maps of vertices -/

/-- The affine map `(Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)` of a map of vertices
`f : Fin (m + 1) → Fin (n + 1)`: in barycentric coordinates it is `FunOnFinite.linearMap ℝ ℝ f`,
so it sends the vertex `i` to the vertex `f i` (`simplexCoordsMap_vertex`). For a morphism
`f : ⦋m⦌ ⟶ ⦋n⦌` of `SimplexCategory`, take `simplexCoordsMap f.toOrderHom`. -/
noncomputable def simplexCoordsMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  (baryToSimplexCoords n).toAffineMap.comp
    ((FunOnFinite.linearMap ℝ ℝ f).toAffineMap.comp (simplexCoordsToBary m))

theorem simplexCoordsMap_apply {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (x : Fin m → ℝ) :
    simplexCoordsMap f x =
      baryToSimplexCoords n (FunOnFinite.linearMap ℝ ℝ f (simplexCoordsToBary m x)) :=
  (rfl)

/-- The barycentric coordinates of `simplexCoordsMap f x` are those of `x` summed over the
fibres of `f`. -/
@[simp]
theorem simplexCoordsToBary_simplexCoordsMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : Fin m → ℝ) : simplexCoordsToBary n (simplexCoordsMap f x) =
      FunOnFinite.linearMap ℝ ℝ f (simplexCoordsToBary m x) := by
  rw [simplexCoordsMap_apply, simplexCoordsToBary_baryToSimplexCoords (by simp)]

@[simp]
theorem simplexCoordsMap_vertex {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    simplexCoordsMap f (simplexVertex m i) = simplexVertex n (f i) := by
  rw [simplexCoordsMap_apply, simplexCoordsToBary_simplexVertex, FunOnFinite.linearMap_piSingle,
    baryToSimplexCoords_single]

/-- A vertex `v` of the `(n + 1)`-simplex that is not `i` is a vertex of the face opposite to
`i`: the image under `simplexCoordsMap i.succAbove` of a vertex of the `n`-simplex. -/
theorem exists_simplexCoordsMap_succAbove_vertex {n : ℕ} {i v : Fin (n + 2)} (h : v ≠ i) :
    ∃ w, simplexCoordsMap i.succAbove (simplexVertex n w) = simplexVertex (n + 1) v := by
  obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq h
  exact ⟨w, simplexCoordsMap_vertex _ w⟩

theorem mapsTo_simplexCoordsMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    MapsTo (simplexCoordsMap f) (orderPolytope (Fin m)) (orderPolytope (Fin n)) := fun x hx ↦ by
  rw [simplexCoordsMap_apply]
  exact baryToSimplexCoords_mem_orderPolytope (fun i ↦ by
    classical
    rw [FunOnFinite.linearMap_apply_apply]
    exact sum_nonneg fun j _ ↦ simplexCoordsToBary_nonneg hx j)
    (by simp)

@[simp]
theorem simplexCoordsMap_id (n : ℕ) :
    simplexCoordsMap (id : Fin (n + 1) → Fin (n + 1)) = AffineMap.id ℝ (Fin n → ℝ) := by
  ext x : 1
  rw [simplexCoordsMap_apply, FunOnFinite.linearMap_id, LinearMap.id_apply,
    baryToSimplexCoords_simplexCoordsToBary, AffineMap.id_apply]

theorem simplexCoordsMap_comp {m n p : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (n + 1) → Fin (p + 1)) :
    simplexCoordsMap (g ∘ f) = (simplexCoordsMap g).comp (simplexCoordsMap f) := by
  ext x : 1
  rw [AffineMap.comp_apply, simplexCoordsMap_apply g, simplexCoordsToBary_simplexCoordsMap,
    simplexCoordsMap_apply, FunOnFinite.linearMap_comp, LinearMap.comp_apply]

theorem continuous_simplexCoordsMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    Continuous (simplexCoordsMap f) :=
  (simplexCoordsMap f).continuous_of_finiteDimensional

theorem contDiff_simplexCoordsMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    {k : WithTop ℕ∞} : ContDiff ℝ k (simplexCoordsMap f) :=
  (simplexCoordsMap f).contDiff_of_finiteDimensional

/-- The union of the faces of the `(n + 1)`-simplex lies in the simplex. -/
theorem iUnion_image_simplexCoordsMap_succAbove_subset (n : ℕ) :
    ⋃ i : Fin (n + 2), simplexCoordsMap i.succAbove '' orderPolytope (Fin n) ⊆
      orderPolytope (Fin (n + 1)) :=
  iUnion_subset fun _ ↦ (mapsTo_simplexCoordsMap _).image_subset

/-- The union of the faces of the `(n + 1)`-simplex is compact. -/
theorem isCompact_iUnion_image_simplexCoordsMap_succAbove (n : ℕ) :
    IsCompact (⋃ i : Fin (n + 2), simplexCoordsMap i.succAbove '' orderPolytope (Fin n)) :=
  isCompact_iUnion fun _ ↦ isCompact_orderPolytope.image (continuous_simplexCoordsMap _)

/-- The vertex `i` of `orderPolytope (Fin n)`, as a point of the subtype. -/
abbrev simplexVertexPt (n : ℕ) (i : Fin (n + 1)) : orderPolytope (Fin n) :=
  ⟨simplexVertex n i, simplexVertex_mem n i⟩

section Restrict

variable {m n p : ℕ}

/-- The map `orderPolytope (Fin m) → orderPolytope (Fin n)` that `simplexCoordsMap f` restricts
to. -/
noncomputable def simplexCoordsRestrict (f : Fin (m + 1) → Fin (n + 1)) :
    orderPolytope (Fin m) → orderPolytope (Fin n) :=
  (mapsTo_simplexCoordsMap f).restrict _ _ _

@[simp]
theorem coe_simplexCoordsRestrict (f : Fin (m + 1) → Fin (n + 1)) (x : orderPolytope (Fin m)) :
    (simplexCoordsRestrict f x : Fin n → ℝ) = simplexCoordsMap f x :=
  (rfl)

theorem continuous_simplexCoordsRestrict (f : Fin (m + 1) → Fin (n + 1)) :
    Continuous (simplexCoordsRestrict f) :=
  (continuous_simplexCoordsMap f).restrict (mapsTo_simplexCoordsMap f)

@[simp]
theorem simplexCoordsRestrict_vertex (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    simplexCoordsRestrict f (simplexVertexPt m i) = simplexVertexPt n (f i) :=
  Subtype.ext (simplexCoordsMap_vertex f i)

/-- A vertex `v` of the `(n + 1)`-simplex that is not `i` is a vertex of the face opposite to
`i`: the image under `simplexCoordsRestrict i.succAbove` of a vertex of the `n`-simplex. -/
theorem exists_simplexCoordsRestrict_succAbove_vertex {i v : Fin (n + 2)} (h : v ≠ i) :
    ∃ w, simplexCoordsRestrict i.succAbove (simplexVertexPt n w) = simplexVertexPt (n + 1) v :=
  (exists_simplexCoordsMap_succAbove_vertex h).imp fun _ hw ↦
    Subtype.ext (by rw [coe_simplexCoordsRestrict, hw])

/-- Near the vertex `i` of the `m`-simplex, `simplexCoordsRestrict f` tends to the vertex `f i`
of the `n`-simplex. -/
theorem tendsto_simplexCoordsRestrict_vertex (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    Filter.Tendsto (simplexCoordsRestrict f) (nhds (simplexVertexPt m i))
      (nhds (simplexVertexPt n (f i))) :=
  (continuous_simplexCoordsRestrict f).tendsto' _ _ (simplexCoordsRestrict_vertex f i)

@[simp]
theorem simplexCoordsRestrict_id (x : orderPolytope (Fin n)) :
    simplexCoordsRestrict (id : Fin (n + 1) → Fin (n + 1)) x = x :=
  Subtype.ext (by rw [coe_simplexCoordsRestrict, simplexCoordsMap_id, AffineMap.id_apply])

theorem simplexCoordsRestrict_comp (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (n + 1) → Fin (p + 1)) (x : orderPolytope (Fin m)) :
    simplexCoordsRestrict (g ∘ f) x = simplexCoordsRestrict g (simplexCoordsRestrict f x) :=
  Subtype.ext (by rw [coe_simplexCoordsRestrict, simplexCoordsMap_comp, AffineMap.comp_apply,
    coe_simplexCoordsRestrict, coe_simplexCoordsRestrict])

end Restrict

/-! ### The standard simplex -/

/-- A point is the combination of the vertices with its barycentric coordinates as weights. -/
theorem baryToSimplexCoords_eq_sum (n : ℕ) (y : Fin (n + 1) → ℝ) :
    baryToSimplexCoords n y = ∑ i, y i • simplexVertex n i := by
  conv_lhs => rw [← univ_sum_single y]
  rw [map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← baryToSimplexCoords_single, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

/-- The simplex `orderPolytope (Fin n)` is the convex hull of its vertices. -/
theorem convexHull_range_simplexVertex (n : ℕ) :
    convexHull ℝ (range (simplexVertex n)) = orderPolytope (Fin n) := by
  refine Subset.antisymm (convexHull_min (range_subset_iff.2 (simplexVertex_mem n))
    convex_orderPolytope) fun x hx ↦ ?_
  rw [← baryToSimplexCoords_simplexCoordsToBary n x, baryToSimplexCoords_eq_sum]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ simplexCoordsToBary_nonneg hx i)
    (sum_simplexCoordsToBary n x) fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i)

/-- The homeomorphism between the simplex `orderPolytope (Fin n)` and Mathlib's standard simplex
`StdSimplex ℝ (Fin (n + 1))` given by the barycentric coordinates `simplexCoordsToBary n`, with
inverse `baryToSimplexCoords n`. -/
noncomputable def orderPolytopeHomeomorphStdSimplex (n : ℕ) :
    orderPolytope (Fin n) ≃ₜ StdSimplex ℝ (Fin (n + 1)) where
  toFun x :=
    { weights := Finsupp.equivFunOnFinite.symm (simplexCoordsToBary n x)
      nonneg := fun i ↦ by simpa using simplexCoordsToBary_nonneg x.property i
      total := by simp [Finsupp.sum_fintype] }
  invFun w := ⟨baryToSimplexCoords n w.weights,
    baryToSimplexCoords_mem_orderPolytope (fun i ↦ w.weights_nonneg i) w.total_of_fintype⟩
  left_inv x := Subtype.ext (by simp)
  right_inv w := by
    ext i
    simp [simplexCoordsToBary_baryToSimplexCoords w.total_of_fintype]
  continuous_toFun := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.2 <| by
    simpa [Function.comp_def] using
      (simplexCoordsToBary n).continuous_of_finiteDimensional.comp continuous_subtypeVal
  continuous_invFun := Continuous.subtype_mk
    ((baryToSimplexCoords n).continuous_of_finiteDimensional.comp
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous) _

@[simp]
theorem orderPolytopeHomeomorphStdSimplex_weights (n : ℕ) (x : orderPolytope (Fin n))
    (i : Fin (n + 1)) : (orderPolytopeHomeomorphStdSimplex n x).weights i =
      simplexCoordsToBary n x i :=
  (rfl)

@[simp]
theorem coe_orderPolytopeHomeomorphStdSimplex_symm (n : ℕ) (w : StdSimplex ℝ (Fin (n + 1))) :
    ((orderPolytopeHomeomorphStdSimplex n).symm w : Fin n → ℝ) =
      baryToSimplexCoords n w.weights :=
  (rfl)

/-- The vertex `i` of `orderPolytope (Fin n)` corresponds to the point mass at `i`. -/
@[simp]
theorem orderPolytopeHomeomorphStdSimplex_simplexVertexPt (n : ℕ) (i : Fin (n + 1)) :
    orderPolytopeHomeomorphStdSimplex n (simplexVertexPt n i) = StdSimplex.single i := by
  ext j
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- The point mass at `i` corresponds to the vertex `i` of `orderPolytope (Fin n)`. -/
@[simp]
theorem orderPolytopeHomeomorphStdSimplex_symm_single (n : ℕ) (i : Fin (n + 1)) :
    (orderPolytopeHomeomorphStdSimplex n).symm (StdSimplex.single i) = simplexVertexPt n i := by
  simp [Homeomorph.symm_apply_eq]

/-- The homeomorphism `orderPolytopeHomeomorphStdSimplex` intertwines `simplexCoordsRestrict f`
with Mathlib's `StdSimplex.map f`. -/
theorem orderPolytopeHomeomorphStdSimplex_simplexCoordsRestrict {m n : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (x : orderPolytope (Fin m)) :
    orderPolytopeHomeomorphStdSimplex n (simplexCoordsRestrict f x) =
      (orderPolytopeHomeomorphStdSimplex m x).map f := by
  classical
  ext j
  rw [StdSimplex.weights_map_apply]
  simp only [orderPolytopeHomeomorphStdSimplex_weights, coe_simplexCoordsRestrict,
    simplexCoordsToBary_simplexCoordsMap, FunOnFinite.linearMap_apply_apply]

/-! ### Corner coordinates -/

/-- The affine map from ordered coordinates to Tau Ceti's corner coordinates on
`EuclideanSpace ℝ (Fin n)`, those of `TauCeti.fullSimplex n`: its coordinate `k` is the
barycentric coordinate `simplexCoordsToBary n x k.succ`. -/
noncomputable def simplexCoordsToCorner (n : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ ℝ Fin.succ).toAffineMap.comp (simplexCoordsToBary n)

theorem simplexCoordsToCorner_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    simplexCoordsToCorner n x k = simplexCoordsToBary n x k.succ :=
  (rfl)

/-- `simplexCoordsToCorner n` sends the vertex `i` of `orderPolytope (Fin n)` to the vertex `i`
of `TauCeti.fullSimplex n`, the image of the point mass at `i` under
`(TauCeti.fullSimplexEquivStdSimplex n).symm`. -/
theorem simplexCoordsToCorner_simplexVertex (n : ℕ) (i : Fin (n + 1)) :
    simplexCoordsToCorner n (simplexVertex n i) =
      ((fullSimplexEquivStdSimplex n).symm (StdSimplex.single i)).val := by
  ext k
  simp [simplexCoordsToCorner_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]

@[simp]
theorem simplexCoordsToCorner_zero (n : ℕ) : simplexCoordsToCorner n 0 = 0 := by
  rw [← simplexVertex_zero]
  ext k
  simp [simplexCoordsToCorner_apply, Fin.succ_ne_zero, -simplexVertex_zero]

@[simp]
theorem simplexCoordsToCorner_simplexVertex_succ (n : ℕ) (i : Fin n) :
    simplexCoordsToCorner n (simplexVertex n i.succ) = EuclideanSpace.single i 1 := by
  ext k
  simp [simplexCoordsToCorner_apply, Pi.single_apply, eq_comm]

/-- On `orderPolytope (Fin n)`, `simplexCoordsToCorner n` is `orderPolytopeHomeomorphStdSimplex n`
followed by `(TauCeti.fullSimplexEquivStdSimplex n).symm`. -/
theorem simplexCoordsToCorner_eq_fullSimplexEquivStdSimplex_symm (n : ℕ)
    (x : orderPolytope (Fin n)) :
    simplexCoordsToCorner n x =
      ((fullSimplexEquivStdSimplex n).symm (orderPolytopeHomeomorphStdSimplex n x)).val := by
  ext k
  simp [simplexCoordsToCorner_apply]

/-- `simplexCoordsToCorner n` maps `orderPolytope (Fin n)` into `TauCeti.fullSimplex n`. -/
theorem mapsTo_simplexCoordsToCorner (n : ℕ) :
    MapsTo (simplexCoordsToCorner n) (orderPolytope (Fin n)) (fullSimplex n) := fun x hx ↦
  simplexCoordsToCorner_eq_fullSimplexEquivStdSimplex_symm n ⟨x, hx⟩ ▸ Subtype.property _

/-- `simplexCoordsToCorner` conjugates `simplexCoordsMap f` to Tau Ceti's
`TauCeti.simplexMapAmbient f`, for the same map of vertices `f`. -/
theorem simplexCoordsToCorner_simplexCoordsMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : Fin m → ℝ) :
    simplexCoordsToCorner n (simplexCoordsMap f x) =
      simplexMapAmbient f (simplexCoordsToCorner m x) := by
  classical
  ext j
  rw [simplexCoordsToCorner_apply, simplexCoordsToBary_simplexCoordsMap,
    FunOnFinite.linearMap_apply_apply, simplexMapAmbient_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  cases i using Fin.cases with
  | zero =>
    have h := sum_simplexCoordsToBary m x
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero, simplexCoordsToCorner_apply]
    linarith
  | succ i => simp [simplexCoordsToCorner_apply]

/-! ### Retraction onto a face -/

section FaceRetract

variable {m n : ℕ}

/-- The affine map `(Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` that keeps the barycentric coordinates of `x`
at the vertices `e l` for `l ≠ 0`, forgets the others, and puts at vertex `0` what remains of
the total one. Its barycentric coordinates are thus those of `x` at the vertices `e l` when
these sum to one (`simplexCoordsToBary_simplexFaceRetract`). For an injective `e` it is a
left inverse of `simplexCoordsMap e` (`simplexFaceRetract_simplexCoordsMap`), it maps
the `n`-simplex into the `m`-simplex
(`mapsTo_simplexFaceRetract`), and it inverts `simplexCoordsMap e` on the points whose
barycentric coordinates vanish off the range of `e`
(`simplexCoordsMap_simplexFaceRetract`), such as the face `simplexCoordsMap e '' orderPolytope
(Fin m)` (`invOn_simplexFaceRetract_simplexCoordsMap`). -/
noncomputable def simplexFaceRetract (e : Fin (m + 1) → Fin (n + 1)) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ) :=
  (baryToSimplexCoords m).toAffineMap.comp
    ((LinearMap.funLeft ℝ ℝ e).toAffineMap.comp (simplexCoordsToBary n))

theorem simplexFaceRetract_apply (e : Fin (m + 1) → Fin (n + 1)) (x : Fin n → ℝ) :
    simplexFaceRetract e x = baryToSimplexCoords m (fun l ↦ simplexCoordsToBary n x (e l)) :=
  (rfl)

theorem continuous_simplexFaceRetract (e : Fin (m + 1) → Fin (n + 1)) :
    Continuous (simplexFaceRetract e) :=
  (simplexFaceRetract e).continuous_of_finiteDimensional

theorem contDiff_simplexFaceRetract (e : Fin (m + 1) → Fin (n + 1)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (simplexFaceRetract e) :=
  (simplexFaceRetract e).contDiff_of_finiteDimensional

/-- For an injective `e`, `simplexFaceRetract e` maps the `n`-simplex into the `m`-simplex: the
barycentric coordinates that it keeps are nonnegative, of sum at most one. -/
theorem mapsTo_simplexFaceRetract {e : Fin (m + 1) → Fin (n + 1)} (he : Function.Injective e) :
    MapsTo (simplexFaceRetract e) (orderPolytope (Fin n)) (orderPolytope (Fin m)) :=
  fun x hx ↦ by
    rw [simplexFaceRetract_apply]
    refine baryToSimplexCoords_mem_orderPolytope_of_sum_le
      (fun l ↦ simplexCoordsToBary_nonneg hx _) ?_
    rw [← sum_simplexCoordsToBary n x]
    exact (sum_map univ ⟨e, he⟩ _).symm.trans_le
      (sum_le_univ_sum_of_nonneg (simplexCoordsToBary_nonneg hx))

/-- If the barycentric coordinates of `x` at the vertices `e l` sum to one, they are the
barycentric coordinates of `simplexFaceRetract e x`. -/
theorem simplexCoordsToBary_simplexFaceRetract {e : Fin (m + 1) → Fin (n + 1)} {x : Fin n → ℝ}
    (hx : ∑ l, simplexCoordsToBary n x (e l) = 1) (l : Fin (m + 1)) :
    simplexCoordsToBary m (simplexFaceRetract e x) l = simplexCoordsToBary n x (e l) := by
  rw [simplexFaceRetract_apply, simplexCoordsToBary_baryToSimplexCoords hx]

/-- A point whose barycentric coordinates vanish off the range of an injective `e` is the image
under `simplexCoordsMap e` of its retraction `simplexFaceRetract e x`. -/
theorem simplexCoordsMap_simplexFaceRetract {e : Fin (m + 1) → Fin (n + 1)}
    (he : Function.Injective e) {x : Fin n → ℝ}
    (hx : ∀ i ∉ Set.range e, simplexCoordsToBary n x i = 0) :
    simplexCoordsMap e (simplexFaceRetract e x) = x := by
  have h := Fintype.sum_of_injective e he _ _ hx fun _ ↦ rfl
  rw [sum_simplexCoordsToBary] at h
  refine simplexCoordsToBary_injective _ (funext fun i ↦ ?_)
  rw [simplexCoordsToBary_simplexCoordsMap]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨l, rfl⟩ := hi
    rw [FunOnFinite.linearMap_apply_of_injective he,
      simplexCoordsToBary_simplexFaceRetract h]
  · rw [hx i hi]
    exact FunOnFinite.linearMap_apply_eq_zero fun l hl ↦ absurd ⟨l, hl⟩ hi

/-- For an injective `e`, `simplexFaceRetract e` is a left inverse of `simplexCoordsMap e`, on
all of `Fin m → ℝ`. -/
theorem simplexFaceRetract_simplexCoordsMap {e : Fin (m + 1) → Fin (n + 1)}
    (he : Function.Injective e) (y : Fin m → ℝ) :
    simplexFaceRetract e (simplexCoordsMap e y) = y := by
  rw [simplexFaceRetract_apply]
  simp_rw [simplexCoordsToBary_simplexCoordsMap, FunOnFinite.linearMap_apply_of_injective he]
  exact baryToSimplexCoords_simplexCoordsToBary m y

/-- For an injective `e`, `simplexFaceRetract e` maps the face `simplexCoordsMap e '' orderPolytope
(Fin m)` of the `n`-simplex back to the `m`-simplex. -/
theorem mapsTo_simplexFaceRetract_image {e : Fin (m + 1) → Fin (n + 1)}
    (he : Function.Injective e) :
    MapsTo (simplexFaceRetract e) (simplexCoordsMap e '' orderPolytope (Fin m))
      (orderPolytope (Fin m)) := by
  rintro _ ⟨y, hy, rfl⟩
  rwa [simplexFaceRetract_simplexCoordsMap he]

/-- For an injective `e`, `simplexFaceRetract e` and `simplexCoordsMap e` are inverse to each other
between the face `simplexCoordsMap e '' orderPolytope (Fin m)` of the `n`-simplex and the
`m`-simplex. -/
theorem invOn_simplexFaceRetract_simplexCoordsMap {e : Fin (m + 1) → Fin (n + 1)}
    (he : Function.Injective e) :
    InvOn (simplexFaceRetract e) (simplexCoordsMap e) (orderPolytope (Fin m))
      (simplexCoordsMap e '' orderPolytope (Fin m)) :=
  have h := Function.LeftInverse.leftInvOn
    (simplexFaceRetract_simplexCoordsMap he :
      Function.LeftInverse (simplexFaceRetract e) (simplexCoordsMap e)) (orderPolytope (Fin m))
  ⟨h, h.rightInvOn_image⟩

/-- For an injective `e`, reading `simplexCoordsRestrict e y` through `simplexFaceRetract e`
gives back `y`. -/
theorem simplexFaceRetract_simplexCoordsRestrict {e : Fin (m + 1) → Fin (n + 1)}
    (he : Function.Injective e) (y : orderPolytope (Fin m)) :
    simplexFaceRetract e (simplexCoordsRestrict e y) = y := by
  rw [coe_simplexCoordsRestrict, simplexFaceRetract_simplexCoordsMap he]

end FaceRetract

/-! ### Extension from the boundary of the simplex -/

section Extension

variable {n : ℕ}

/-- The barycentric coordinate `i` of a point of the face `simplexCoordsMap i.succAbove`
vanishes. -/
theorem simplexCoordsToBary_simplexCoordsMap_succAbove_self (i : Fin (n + 2)) (y : Fin n → ℝ) :
    simplexCoordsToBary (n + 1) (simplexCoordsMap i.succAbove y) i = 0 := by
  rw [simplexCoordsToBary_simplexCoordsMap]
  exact FunOnFinite.linearMap_apply_eq_zero fun l hl ↦ absurd hl (Fin.succAbove_ne i l)

theorem simplexCoordsToBary_simplexCoordsMap_succAbove_succAbove (i : Fin (n + 2))
    (y : Fin n → ℝ) (l : Fin (n + 1)) :
    simplexCoordsToBary (n + 1) (simplexCoordsMap i.succAbove y) (i.succAbove l) =
      simplexCoordsToBary n y l := by
  rw [simplexCoordsToBary_simplexCoordsMap]
  exact FunOnFinite.linearMap_apply_of_injective (Fin.succAbove_right_injective (p := i)) _ l

/-- A point whose barycentric coordinate `k` vanishes lies on the face
`simplexCoordsMap k.succAbove`: the codimension-one case of
`simplexCoordsMap_simplexFaceRetract`. -/
theorem simplexCoordsMap_succAbove_simplexFaceRetract {k : Fin (n + 2)} {x : Fin (n + 1) → ℝ}
    (hx : simplexCoordsToBary (n + 1) x k = 0) :
    simplexCoordsMap k.succAbove (simplexFaceRetract k.succAbove x) = x :=
  simplexCoordsMap_simplexFaceRetract Fin.succAbove_right_injective fun i hi ↦ by
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨l, rfl⟩
    · exact hx
    · exact absurd ⟨l, rfl⟩ hi

/-- The codimension-one case of `simplexFaceRetract_simplexCoordsMap`. -/
@[simp]
theorem simplexFaceRetract_simplexCoordsMap_succAbove (k : Fin (n + 2))
    (y : Fin n → ℝ) : simplexFaceRetract k.succAbove (simplexCoordsMap k.succAbove y) = y :=
  simplexFaceRetract_simplexCoordsMap Fin.succAbove_right_injective y

/-- Near a vertex of the `(n + 1)`-simplex, data on its faces take the value at that vertex, if
they do so near every vertex of each face. Let `G` be a function on the `(n + 1)`-simplex whose
restriction to the face `i` is `g i`, and let each `g i` be constant near every vertex of the
`n`-simplex. Then near the vertex `v`, in `Fin (n + 1) → ℝ`, every point `y` of a face `i` takes
the value `g i y = G (simplexVertexPt (n + 1) v)`. -/
theorem eventually_forall_simplexCoordsMap_succAbove_eq_imp {X : Type*}
    {G : orderPolytope (Fin (n + 1)) → X} {g : Fin (n + 2) → orderPolytope (Fin n) → X}
    (hG : ∀ i y, G (simplexCoordsRestrict i.succAbove y) = g i y)
    (hg : ∀ i w, ∀ᶠ y in 𝓝 (simplexVertexPt n w), g i y = g i (simplexVertexPt n w))
    (v : Fin (n + 2)) :
    ∀ᶠ x in 𝓝 (simplexVertex (n + 1) v), ∀ i (y : orderPolytope (Fin n)),
      simplexCoordsMap i.succAbove (y : Fin n → ℝ) = x → g i y = G (simplexVertexPt (n + 1) v) := by
  refine Filter.eventually_all.2 fun i ↦ ?_
  rcases Fin.eq_self_or_eq_succAbove i v with h | ⟨w, rfl⟩
  · subst h
    have hc : Continuous fun x ↦ simplexCoordsToBary (n + 1) x v :=
      (continuous_apply v).comp (simplexCoordsToBary (n + 1)).continuous_of_finiteDimensional
    have h1 : simplexCoordsToBary (n + 1) (simplexVertex (n + 1) v) v ≠ 0 := by simp
    filter_upwards [hc.continuousAt.eventually_ne h1] with x hx y hy
    exact absurd (hy ▸ simplexCoordsToBary_simplexCoordsMap_succAbove_self v y) hx
  · have hr : Filter.Tendsto (simplexFaceRetract i.succAbove)
        (𝓝 (simplexVertex (n + 1) (i.succAbove w))) (𝓝 (simplexVertex n w)) := by
      have := (continuous_simplexFaceRetract i.succAbove).tendsto
        (simplexCoordsMap i.succAbove (simplexVertex n w))
      rwa [simplexFaceRetract_simplexCoordsMap_succAbove, simplexCoordsMap_vertex] at this
    have hgw := hg i w
    rw [nhds_subtype, Filter.eventually_comap] at hgw
    filter_upwards [hr.eventually hgw] with x hx y hy
    rw [hx y (by rw [← hy, simplexFaceRetract_simplexCoordsMap_succAbove]), ← hG,
      simplexCoordsRestrict_vertex]

/-! The map `simplexCoordsMap (S.piecewise (fun _ ↦ v) id)` of the `n`-simplex to itself moves
the barycentric coordinates of the vertices in `S` to the vertex `v`, so it maps the simplex onto
its face spanned by `v` and the vertices outside `S`. -/

/-- The barycentric coordinates of `simplexCoordsMap (S.piecewise (fun _ ↦ v) id) x` at the
vertices of `S` vanish, if `v` is not in `S`. -/
theorem simplexCoordsToBary_simplexCoordsMap_piecewise_of_mem {v : Fin (n + 1)}
    {S : Finset (Fin (n + 1))} (hv : v ∉ S) {l : Fin (n + 1)} (hl : l ∈ S) (x : Fin n → ℝ) :
    simplexCoordsToBary n (simplexCoordsMap (S.piecewise (fun _ ↦ v) id) x) l = 0 := by
  rw [simplexCoordsToBary_simplexCoordsMap]
  refine FunOnFinite.linearMap_apply_eq_zero fun m hm ↦ ?_
  by_cases hmS : m ∈ S
  · rw [Finset.piecewise_eq_of_mem _ _ _ hmS] at hm
    exact absurd (hm ▸ hl) hv
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hmS, id] at hm
    exact absurd (hm ▸ hl) hmS

/-- `simplexCoordsMap (S.piecewise (fun _ ↦ v) id)` keeps the barycentric coordinates at the
vertices other than `v` and outside `S`. -/
theorem simplexCoordsToBary_simplexCoordsMap_piecewise_of_notMem {v : Fin (n + 1)}
    {S : Finset (Fin (n + 1))} {l : Fin (n + 1)} (hlS : l ∉ S) (hlv : l ≠ v) (x : Fin n → ℝ) :
    simplexCoordsToBary n (simplexCoordsMap (S.piecewise (fun _ ↦ v) id) x) l =
      simplexCoordsToBary n x l := by
  classical
  rw [simplexCoordsToBary_simplexCoordsMap, FunOnFinite.linearMap_apply_apply,
    sum_eq_single_of_mem l (by simp [Finset.piecewise_eq_of_notMem _ _ _ hlS])]
  intro m hm hml
  rw [mem_filter] at hm
  by_cases hmS : m ∈ S
  · rw [Finset.piecewise_eq_of_mem _ _ _ hmS] at hm
    exact absurd hm.2.symm hlv
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hmS] at hm
    exact absurd hm.2 hml

/-- Adding to `S` a vertex at which the barycentric coordinate of `x` vanishes does not change
`simplexCoordsMap (S.piecewise (fun _ ↦ v) id) x`. -/
theorem simplexCoordsMap_piecewise_insert_apply {v i : Fin (n + 1)} (S : Finset (Fin (n + 1)))
    {x : Fin n → ℝ} (hx : simplexCoordsToBary n x i = 0) :
    simplexCoordsMap ((insert i S).piecewise (fun _ ↦ v) id) x =
      simplexCoordsMap (S.piecewise (fun _ ↦ v) id) x := by
  rw [simplexCoordsMap_apply, simplexCoordsMap_apply,
    FunOnFinite.linearMap_congr_of_ne_zero fun m hm ↦ ?_]
  exact Finset.piecewise_insert_of_ne _ _ _ (fun h : m = i ↦ hm (h ▸ hx))

/-- The index set of the extension operator `simplexBoundaryExtension`: pairs of a vertex `v` and a
set `S` of vertices of the `(n + 1)`-simplex. -/
abbrev SimplexExtIndex (n : ℕ) : Type := Fin (n + 2) × Finset (Fin (n + 2))

/-- The coefficient of the term `j = (v, S)` of the extension operator: `(-1) ^ (#S + 1)` times the
barycentric coordinate `v`, if `S` is nonempty and does not contain `v`, and `0` otherwise. -/
noncomputable def simplexExtCoeff (j : SimplexExtIndex n) (x : Fin (n + 1) → ℝ) : ℝ :=
  if j.1 ∉ j.2 ∧ j.2.Nonempty then (-1) ^ (j.2.card + 1) * simplexCoordsToBary (n + 1) x j.1
  else 0

theorem simplexExtCoeff_def (j : SimplexExtIndex n) (x : Fin (n + 1) → ℝ) :
    simplexExtCoeff j x = if j.1 ∉ j.2 ∧ j.2.Nonempty then
      (-1) ^ (j.2.card + 1) * simplexCoordsToBary (n + 1) x j.1 else 0 :=
  (rfl)

/-- The face that the term `j = (v, S)` of the extension operator evaluates: the least element
of `S` (and `0` if `S` is empty). -/
noncomputable def simplexExtFace (j : SimplexExtIndex n) : Fin (n + 2) :=
  if h : j.2.Nonempty then j.2.min' h else 0

theorem simplexExtFace_of_nonempty {j : SimplexExtIndex n} (h : j.2.Nonempty) :
    simplexExtFace j = j.2.min' h :=
  by simp [simplexExtFace, h]

/-- The affine map at which the term `j = (v, S)` of the extension operator evaluates its face:
merge the vertices of `S` into `v`, then read the point on the face `simplexExtFace j`. -/
noncomputable def simplexExtMap (j : SimplexExtIndex n) : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  (simplexFaceRetract (simplexExtFace j).succAbove).comp
    (simplexCoordsMap (j.2.piecewise (fun _ ↦ j.1) id))

theorem simplexExtMap_apply (j : SimplexExtIndex n) (x : Fin (n + 1) → ℝ) :
    simplexExtMap j x =
      simplexFaceRetract (simplexExtFace j).succAbove
        (simplexCoordsMap (j.2.piecewise (fun _ ↦ j.1) id) x) :=
  (rfl)

theorem contDiff_simplexExtCoeff (j : SimplexExtIndex n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (simplexExtCoeff j) := by
  have hbary : ContDiff ℝ k (simplexCoordsToBary (n + 1)) :=
    (simplexCoordsToBary (n + 1)).contDiff_of_finiteDimensional
  rw [show simplexExtCoeff j = fun x ↦ _ from funext (simplexExtCoeff_def j)]
  split_ifs
  · exact contDiff_const.mul (contDiff_pi.1 hbary j.1)
  · exact contDiff_const

theorem contDiff_simplexExtMap (j : SimplexExtIndex n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (simplexExtMap j) :=
  (simplexExtMap j).contDiff_of_finiteDimensional

theorem mapsTo_simplexExtMap (j : SimplexExtIndex n) :
    MapsTo (simplexExtMap j) (orderPolytope (Fin (n + 1))) (orderPolytope (Fin n)) :=
  (mapsTo_simplexFaceRetract Fin.succAbove_right_injective).comp (mapsTo_simplexCoordsMap _)

/-- **The simplex is a smooth image of a compact set in an open set.** There are an open set `U`
of `Fin (n + 1) → ℝ`, a compact set `C ⊆ U` and a map `φ`, smooth on `U`, that maps `U` into the
simplex `orderPolytope (Fin n)` and `C` onto it. The map is
`z ↦ baryToSimplexCoords n (z_i ^ 2 / ∑ⱼ z_j ^ 2)` on the nonzero `z`, and `C` is the set of
square roots of the barycentric coordinates of the points of the simplex. -/
theorem exists_contDiffOn_mapsTo_surjOn_orderPolytope (n : ℕ) :
    ∃ (U C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → Fin n → ℝ), IsOpen U ∧ C ⊆ U ∧
      IsCompact C ∧ ContDiffOn ℝ (⊤ : ℕ∞) φ U ∧ MapsTo φ U (orderPolytope (Fin n)) ∧
      SurjOn φ C (orderPolytope (Fin n)) := by
  set U : Set (Fin (n + 1) → ℝ) := {z | ∑ j, z j ^ 2 ≠ 0}
  set r : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun b i ↦ √(simplexCoordsToBary n b i)
  set φ : (Fin (n + 1) → ℝ) → Fin n → ℝ :=
    fun z ↦ baryToSimplexCoords n fun i ↦ z i ^ 2 / ∑ j, z j ^ 2
  have hr (b : Fin n → ℝ) (hb : b ∈ orderPolytope (Fin n)) :
      (fun i ↦ r b i ^ 2) = simplexCoordsToBary n b :=
    funext fun i ↦ Real.sq_sqrt (simplexCoordsToBary_nonneg hb i)
  have hrsum (b : Fin n → ℝ) (hb : b ∈ orderPolytope (Fin n)) : ∑ j, r b j ^ 2 = 1 := by
    rw [show ∑ j, r b j ^ 2 = ∑ j, simplexCoordsToBary n b j from
      sum_congr rfl fun j _ ↦ congrFun (hr b hb) j, sum_simplexCoordsToBary]
  refine ⟨U, r '' orderPolytope (Fin n), φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · rintro _ ⟨b, hb, rfl⟩
    simp only [U, mem_ofPred_eq, hrsum b hb]
    exact one_ne_zero
  · exact isCompact_orderPolytope.image (continuous_pi fun i ↦
      ((continuous_apply i).comp (simplexCoordsToBary n).continuous_of_finiteDimensional).sqrt)
  · refine (LinearMap.toContinuousLinearMap (baryToSimplexCoords n)).contDiff.comp_contDiffOn ?_
    refine contDiffOn_pi.2 fun i ↦ ?_
    exact ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz ↦ hz
  · intro z hz
    refine baryToSimplexCoords_mem_orderPolytope (fun i ↦ by positivity) ?_
    rw [← sum_div]
    exact div_self hz
  · rintro b hb
    refine ⟨r b, mem_image_of_mem r hb, ?_⟩
    simp only [φ, hrsum b hb, div_one]
    rw [hr b hb, baryToSimplexCoords_simplexCoordsToBary]

/-- **A smooth parametrization of the simplex, as a map to the simplex.** There are an open set
`U` of `Fin (n + 1) → ℝ`, a compact set `C ⊆ U` and a map `φ` to the simplex
`orderPolytope (Fin n)` that is smooth on `U`, as a map to `Fin n → ℝ`, and sends `C` onto the
simplex. It is the map of `exists_contDiffOn_mapsTo_surjOn_orderPolytope` on `U`, and a vertex of
the simplex off `U`. -/
theorem exists_contDiffOn_forall_exists_eq_orderPolytope (n : ℕ) :
    ∃ (U C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)),
      IsOpen U ∧ C ⊆ U ∧ IsCompact C ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ (φ r : Fin n → ℝ)) U ∧
      ∀ b : orderPolytope (Fin n), ∃ r ∈ C, φ r = b := by
  classical
  obtain ⟨U, C, φ₀, hU, hCU, hC, hφ₀, hφ₀U, hφ₀C⟩ := exists_contDiffOn_mapsTo_surjOn_orderPolytope n
  set φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n) :=
    fun r ↦ if h : r ∈ U then ⟨φ₀ r, hφ₀U h⟩ else simplexVertexPt n 0 with hφ_def
  have hφU (r : Fin (n + 1) → ℝ) (hr : r ∈ U) : (φ r : Fin n → ℝ) = φ₀ r := by
    simp [hφ_def, hr]
  refine ⟨U, C, φ, hU, hCU, hC, hφ₀.congr hφU, fun b ↦ ?_⟩
  obtain ⟨r, hr, hrb⟩ := hφ₀C b.property
  exact ⟨r, hr, Subtype.ext ((hφU r (hCU hr)).trans hrb)⟩

/-- **Convergent parameters of sequences in the simplex.** There are an open set `U`, a compact
set `C ⊆ U` and a map `φ` to the simplex `orderPolytope (Fin n)`, smooth on `U` as a map to
`Fin n → ℝ`, such that every sequence `b_k` of points of the simplex has parameters `p_k ∈ C`
with `φ p_k = b_k`, and a point `p₀ ∈ C` and a strictly monotone `ψ` such that `p_{ψ k}` tends to
`p₀` and `b_{ψ k}` to `φ p₀`. The map `φ` is the same for every sequence.

The map is that of `exists_contDiffOn_forall_exists_eq_orderPolytope`, and the subsequence comes
from the compactness of `C`. -/
theorem exists_isCompact_forall_exists_tendsto_subseq_orderPolytope (n : ℕ) :
    ∃ (U C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)),
      IsOpen U ∧ C ⊆ U ∧ IsCompact C ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ (φ r : Fin n → ℝ)) U ∧
      ∀ b : ℕ → orderPolytope (Fin n), ∃ (p : ℕ → Fin (n + 1) → ℝ) (p₀ : Fin (n + 1) → ℝ)
        (ψ : ℕ → ℕ), (∀ k, p k ∈ C) ∧ (∀ k, φ (p k) = b k) ∧ p₀ ∈ C ∧ StrictMono ψ ∧
        Filter.Tendsto (p ∘ ψ) Filter.atTop (𝓝 p₀) ∧
        Filter.Tendsto (b ∘ ψ) Filter.atTop (𝓝 (φ p₀)) := by
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  refine ⟨U, C, φ, hU, hCU, hC, hφ, fun b ↦ ?_⟩
  choose p hpC hφp using fun k ↦ hφC (b k)
  obtain ⟨p₀, hp₀C, ψ, hψ, hp₀⟩ := hC.tendsto_subseq hpC
  refine ⟨p, p₀, ψ, hpC, hφp, hp₀C, hψ, hp₀, ?_⟩
  have hb : b ∘ ψ = φ ∘ (p ∘ ψ) := funext fun k ↦ (hφp (ψ k)).symm
  rw [hb]
  exact tendsto_subtype_rng.2
    ((hφ.continuousOn.continuousAt (hU.mem_nhds (hCU hp₀C))).tendsto.comp hp₀)

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The extension of a family `g i : orderPolytope (Fin n) → F`, `i : Fin (n + 2)`, of functions
on the faces of the `(n + 1)`-simplex to the whole simplex: the sum over `j` of
`simplexExtCoeff j x • g (simplexExtFace j) (simplexExtMap j x)`. It is linear in `g`, and if
the `g i` agree where the faces meet, it restricts to `g i` on the face `i`
(`simplexBoundaryExtension_simplexCoordsRestrict_succAbove`).

Explicitly, with `t` the barycentric coordinates and `P v S` the map
`simplexCoordsMap (S.piecewise (fun _ ↦ v) id)`, it is
`∑ v, t v • ∑ S, (-1) ^ (#S + 1) • G (P v S x)` over the nonempty `S` that do not contain `v`,
where `G` is the function on the boundary that the `g i` define. -/
noncomputable def simplexBoundaryExtension (g : Fin (n + 2) → orderPolytope (Fin n) → F)
    (x : orderPolytope (Fin (n + 1))) : F :=
  ∑ j, simplexExtCoeff j x •
    g (simplexExtFace j) ⟨simplexExtMap j x, mapsTo_simplexExtMap j x.property⟩

theorem simplexBoundaryExtension_def (g : Fin (n + 2) → orderPolytope (Fin n) → F)
    (x : orderPolytope (Fin (n + 1))) : simplexBoundaryExtension g x =
      ∑ j, simplexExtCoeff j x •
        g (simplexExtFace j) ⟨simplexExtMap j x, mapsTo_simplexExtMap j x.property⟩ :=
  (rfl)

/-- On the face where the barycentric coordinate `i` vanishes, if the functions `g a` agree where
the faces meet, the term `j = (v, S)` of `simplexBoundaryExtension g` reads its value on the
face `i`: it is `simplexExtCoeff (v, S) x` times the value of `g i` at the point
`simplexCoordsMap (S.piecewise (fun _ ↦ v) id) x`, read through `simplexFaceRetract i.succAbove`. -/
theorem simplexExtCoeff_smul_eq_smul_apply_simplexFaceRetract
    {g : Fin (n + 2) → orderPolytope (Fin n) → F}
    (hg : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → g a y = g b z)
    {i : Fin (n + 2)} {x : orderPolytope (Fin (n + 1))}
    (hxi : simplexCoordsToBary (n + 1) x i = 0) (v : Fin (n + 2)) (S : Finset (Fin (n + 2))) :
    simplexExtCoeff (v, S) x •
        g (simplexExtFace (v, S)) ⟨simplexExtMap (v, S) x, mapsTo_simplexExtMap _ x.property⟩ =
      simplexExtCoeff (v, S) x •
        g i ⟨simplexFaceRetract i.succAbove (simplexCoordsMap (S.piecewise (fun _ ↦ v) id) x),
          mapsTo_simplexFaceRetract Fin.succAbove_right_injective
            (mapsTo_simplexCoordsMap _ x.property)⟩ := by
  rw [simplexExtCoeff_def]
  split_ifs with h
  · by_cases hvi : v = i
    · subst hvi
      simp [hxi]
    congr 1
    refine hg _ _ _ _ ?_
    -- reduce the coercions of the anonymous constructors to their values
    dsimp only
    have hk : simplexExtFace (v, S) ∈ S := simplexExtFace_of_nonempty h.2 ▸ min'_mem _ _
    rw [simplexExtMap_apply, simplexCoordsMap_succAbove_simplexFaceRetract
      (simplexCoordsToBary_simplexCoordsMap_piecewise_of_mem h.1 hk _),
      simplexCoordsMap_succAbove_simplexFaceRetract]
    by_cases hiS : i ∈ S
    · exact simplexCoordsToBary_simplexCoordsMap_piecewise_of_mem h.1 hiS _
    · rw [simplexCoordsToBary_simplexCoordsMap_piecewise_of_notMem hiS (Ne.symm hvi)]
      exact hxi
  · simp

/-- Inclusion–exclusion at the vertex `v`: if the barycentric coordinate `i` of `x` vanishes and
`c S` does not change when `i` is added to `S`, then the terms `simplexExtCoeff (v, S) x • c S`
sum to `c ∅` times the barycentric coordinate `v` of `x`. -/
theorem sum_simplexExtCoeff_smul {i v : Fin (n + 2)} {x : Fin (n + 1) → ℝ}
    (hxi : simplexCoordsToBary (n + 1) x i = 0) (c : Finset (Fin (n + 2)) → F)
    (hc : ∀ S, c (insert i S) = c S) :
    ∑ S, simplexExtCoeff (v, S) x • c S = simplexCoordsToBary (n + 1) x v • c ∅ := by
  by_cases hvi : v = i
  · subst hvi
    simp [simplexExtCoeff_def, hxi]
  have hset : ({S | v ∉ S ∧ S.Nonempty} : Finset (Finset (Fin (n + 2)))) =
      (univ.erase v).powerset.erase ∅ := by
    ext S
    simp [subset_erase, Finset.ne_empty_iff_nonempty, and_comm]
  have hzero : ∑ S ∈ (univ.erase v).powerset,
      ((-1 : ℝ) ^ (S.card + 1) * simplexCoordsToBary (n + 1) x v) • c S = 0 := by
    simp_rw [pow_succ, mul_assoc, mul_smul]
    exact sum_powerset_neg_one_pow_card_smul_eq_zero (mem_erase.2 ⟨Ne.symm hvi, mem_univ i⟩)
      _ fun S _ ↦ by rw [hc]
  simp_rw [simplexExtCoeff_def, ite_smul, zero_smul]
  rw [← sum_filter, hset, sum_erase_eq_sub (empty_mem_powerset _), hzero]
  simp

/-- If the functions `g i` on the faces of the `(n + 1)`-simplex agree where the faces meet, then
`simplexBoundaryExtension g` restricts to `g i` on the face `i`. -/
theorem simplexBoundaryExtension_simplexCoordsRestrict_succAbove
    {g : Fin (n + 2) → orderPolytope (Fin n) → F}
    (hg : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → g a y = g b z)
    (i : Fin (n + 2)) (y : orderPolytope (Fin n)) :
    simplexBoundaryExtension g (simplexCoordsRestrict i.succAbove y) = g i y := by
  set x := simplexCoordsRestrict i.succAbove y with hx
  have hxi : simplexCoordsToBary (n + 1) x i = 0 := by
    rw [hx, coe_simplexCoordsRestrict, simplexCoordsToBary_simplexCoordsMap_succAbove_self]
  have hinner : ∀ v, ∑ S, simplexExtCoeff (v, S) x •
      g i ⟨simplexFaceRetract i.succAbove (simplexCoordsMap (S.piecewise (fun _ ↦ v) id) x),
        mapsTo_simplexFaceRetract Fin.succAbove_right_injective
          (mapsTo_simplexCoordsMap _ x.property)⟩ =
      simplexCoordsToBary (n + 1) x v • g i y := fun v ↦ by
    rw [sum_simplexExtCoeff_smul hxi _ fun S ↦ by
      simp only [simplexCoordsMap_piecewise_insert_apply S hxi]]
    simp only [Finset.piecewise_empty, simplexCoordsMap_id, AffineMap.id_apply, hx,
      coe_simplexCoordsRestrict, simplexFaceRetract_simplexCoordsMap_succAbove]
  rw [simplexBoundaryExtension_def, Fintype.sum_prod_type]
  simp_rw [simplexExtCoeff_smul_eq_smul_apply_simplexFaceRetract hg hxi, hinner, ← sum_smul]
  rw [sum_simplexCoordsToBary, one_smul]

/-- The faces of the `1`-simplex meet nowhere: two points on the faces `a` and `b` are equal
only if `a = b`. -/
theorem eq_of_simplexCoordsMap_succAbove_eq_simplexCoordsMap_succAbove {a b : Fin 2}
    {y z : Fin 0 → ℝ} (h : simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z) :
    a = b := by
  by_contra hab
  have hs := sum_simplexCoordsToBary 1 (simplexCoordsMap a.succAbove y)
  have ha := simplexCoordsToBary_simplexCoordsMap_succAbove_self a y
  have hb := simplexCoordsToBary_simplexCoordsMap_succAbove_self b z
  rw [← h] at hb
  rw [Fin.sum_univ_two] at hs
  generalize simplexCoordsToBary 1 (simplexCoordsMap a.succAbove y) = c at hs ha hb
  fin_cases a <;> fin_cases b <;> simp_all

/- The case `n = m + 1` of `apply_eq_apply_of_simplexCoordsMap_succAbove_eq`. -/
private theorem apply_eq_apply_of_simplexCoordsMap_succAbove_eq_succ {m : ℕ} {X : Type*}
    {g : Fin (m + 3) → orderPolytope (Fin (m + 1)) → X}
    (hg : ∀ (a b : Fin (m + 3)) (hab : a < b) (w : orderPolytope (Fin m)),
      g a (simplexCoordsRestrict (b.pred (Fin.ne_zero_of_lt hab)).succAbove w) =
        g b (simplexCoordsRestrict (a.castPred (Fin.ne_last_of_lt hab)).succAbove w))
    {a b : Fin (m + 3)} {y z : orderPolytope (Fin (m + 1))}
    (h : simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z) :
    g a y = g b z := by
  suffices H : ∀ a b (y z : orderPolytope (Fin (m + 1))), a < b →
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → g a y = g b z by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact H a b y z hab h
    · exact congrArg (g a)
        (Subtype.ext (by simpa using congrArg (simplexFaceRetract a.succAbove) h))
    · exact (H b a z y hab h.symm).symm
  intro a b y z hab h
  set a' := a.castPred (Fin.ne_last_of_lt hab)
  set b' := b.pred (Fin.ne_zero_of_lt hab)
  have hy : simplexCoordsToBary (m + 1) y b' = 0 := by
    rw [← simplexCoordsToBary_simplexCoordsMap_succAbove_succAbove a,
      Fin.succAbove_pred_of_lt _ _ hab, h, simplexCoordsToBary_simplexCoordsMap_succAbove_self]
  let w : orderPolytope (Fin m) :=
    ⟨simplexFaceRetract b'.succAbove y,
      mapsTo_simplexFaceRetract Fin.succAbove_right_injective y.property⟩
  have hyw : simplexCoordsRestrict b'.succAbove w = y :=
    Subtype.ext (simplexCoordsMap_succAbove_simplexFaceRetract hy)
  have hzw : simplexCoordsRestrict a'.succAbove w = z := by
    -- the simplicial identity `δ a' ≫ δ b = δ b' ≫ δ a`
    have hδ : b.succAbove ∘ a'.succAbove = a.succAbove ∘ b'.succAbove := by
      have hab' : a ≤ b'.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
        have : (a : ℕ) < b := hab
        omega
      funext k
      rw [Function.comp_apply, Function.comp_apply,
        ← Fin.succAbove_succAbove_succAbove_predAbove a b', Fin.succAbove_pred_of_lt _ _ hab,
        Fin.predAbove_of_le_castSucc _ _ hab']
    have hb : simplexCoordsMap b.succAbove (simplexCoordsMap a'.succAbove w) =
        simplexCoordsMap b.succAbove z := by
      rw [← h, ← AffineMap.comp_apply, ← simplexCoordsMap_comp, hδ, simplexCoordsMap_comp,
        AffineMap.comp_apply, ← coe_simplexCoordsRestrict, hyw]
    exact Subtype.ext (by simpa using congrArg (simplexFaceRetract b.succAbove) hb)
  rw [← hyw, ← hzw]
  exact hg a b hab w

/-- Functions `g i` on the faces of the `(n + 1)`-simplex that satisfy the simplicial identities
`g a ∘ δ (b - 1) = g b ∘ δ a` for `a < b`, as Tau Ceti's `SSet.boundary.IsCompatible` states them
for the faces of a map `∂Δ[n + 1] ⟶ X`, agree wherever two faces meet. Here the face map
`SimplexCategory.δ k` acts on the simplex through `simplexCoordsRestrict k.succAbove`. As in
`SSet.boundary.IsCompatible`, the hypothesis is `True` for `n = 0`, where two distinct faces do
not meet. This gives the hypothesis of `simplexBoundaryExtension_simplexCoordsRestrict_succAbove`.
-/
theorem apply_eq_apply_of_simplexCoordsMap_succAbove_eq {X : Type*}
    {g : Fin (n + 2) → orderPolytope (Fin n) → X}
    (hg : match n, g with
      | 0, _ => True
      | m + 1, g => ∀ (a b : Fin (m + 3)) (hab : a < b) (w : orderPolytope (Fin m)),
          g a (simplexCoordsRestrict (b.pred (Fin.ne_zero_of_lt hab)).succAbove w) =
            g b (simplexCoordsRestrict (a.castPred (Fin.ne_last_of_lt hab)).succAbove w))
    {a b : Fin (n + 2)} {y z : orderPolytope (Fin n)}
    (h : simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z) :
    g a y = g b z := by
  obtain _ | m := n
  · obtain rfl := eq_of_simplexCoordsMap_succAbove_eq_simplexCoordsMap_succAbove h
    exact congrArg (g a) (Subsingleton.elim y z)
  · exact apply_eq_apply_of_simplexCoordsMap_succAbove_eq_succ hg h

/-! #### Families with a parameter -/

open scoped Manifold

section Family

variable {X F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The formula of `simplexBoundaryExtension`, applied to functions `G i` that are defined on all
of `Fin n → ℝ` and depend on a parameter `p : X`: the function on `Fin (n + 1) → ℝ` given by the
sum over `j` of `simplexExtCoeff j x • G (simplexExtFace j) (simplexExtMap j x) p`. On the
simplex it is `simplexBoundaryExtension` of the restrictions of the `G i`
(`simplexBoundaryExtensionFamily_coe`), and it is smooth on the simplex when the `G i` are
smooth on the face simplex (`contDiffOn_simplexBoundaryExtensionFamily`,
`contMDiffOn_simplexBoundaryExtensionFamily`). -/
noncomputable def simplexBoundaryExtensionFamily (G : Fin (n + 2) → (Fin n → ℝ) → X → F)
    (x : Fin (n + 1) → ℝ) (p : X) : F :=
  ∑ j, simplexExtCoeff j x • G (simplexExtFace j) (simplexExtMap j x) p

theorem simplexBoundaryExtensionFamily_def (G : Fin (n + 2) → (Fin n → ℝ) → X → F)
    (x : Fin (n + 1) → ℝ) (p : X) : simplexBoundaryExtensionFamily G x p =
      ∑ j, simplexExtCoeff j x • G (simplexExtFace j) (simplexExtMap j x) p :=
  (rfl)

/-- On the simplex, `simplexBoundaryExtensionFamily G` at the parameter `p` is the extension
`simplexBoundaryExtension` of the restrictions of the `G i · p` to the face simplex. -/
theorem simplexBoundaryExtensionFamily_coe (G : Fin (n + 2) → (Fin n → ℝ) → X → F)
    (x : orderPolytope (Fin (n + 1))) (p : X) :
    simplexBoundaryExtensionFamily G x p =
      simplexBoundaryExtension (fun i (y : orderPolytope (Fin n)) ↦ G i y p) x := by
  rw [simplexBoundaryExtensionFamily_def, simplexBoundaryExtension_def]

end Family

/-- If each `G i` is `C^k` on the face simplex times `T`, as a function of both variables, then
so is `simplexBoundaryExtensionFamily G` on the simplex times `T`. -/
theorem contDiffOn_simplexBoundaryExtensionFamily {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set E} {k : WithTop ℕ∞}
    {G : Fin (n + 2) → (Fin n → ℝ) → E → F}
    (hG : ∀ i, ContDiffOn ℝ k (fun q : (Fin n → ℝ) × E ↦ G i q.1 q.2)
      (orderPolytope (Fin n) ×ˢ T)) :
    ContDiffOn ℝ k (fun q : (Fin (n + 1) → ℝ) × E ↦ simplexBoundaryExtensionFamily G q.1 q.2)
      (orderPolytope (Fin (n + 1)) ×ˢ T) := by
  simp_rw [simplexBoundaryExtensionFamily_def]
  refine ContDiffOn.sum fun j _ ↦ ?_
  refine ((contDiff_simplexExtCoeff j).comp contDiff_fst).contDiffOn.smul ?_
  exact (hG (simplexExtFace j)).comp
    ((contDiff_simplexExtMap j).prodMap contDiff_id).contDiffOn
    fun q hq ↦ ⟨mapsTo_simplexExtMap j hq.1, hq.2⟩

/-- If each `G i` is `C^k` on the face simplex times `T ⊆ N`, as a function of both variables,
for a manifold `N`, then so is `simplexBoundaryExtensionFamily G` on the simplex times `T`. -/
theorem contMDiffOn_simplexBoundaryExtensionFamily {F H N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {T : Set N}
    {k : WithTop ℕ∞} {G : Fin (n + 2) → (Fin n → ℝ) → N → F}
    (hG : ∀ i, ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ, F) k
      (fun q : (Fin n → ℝ) × N ↦ G i q.1 q.2) (orderPolytope (Fin n) ×ˢ T)) :
    ContMDiffOn (𝓘(ℝ, Fin (n + 1) → ℝ).prod I) 𝓘(ℝ, F) k
      (fun q : (Fin (n + 1) → ℝ) × N ↦ simplexBoundaryExtensionFamily G q.1 q.2)
      (orderPolytope (Fin (n + 1)) ×ˢ T) := by
  simp_rw [simplexBoundaryExtensionFamily_def]
  refine contMDiffOn_finsetSum fun j _ ↦ ?_
  have hc : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod I) 𝓘(ℝ) k
      (fun q : (Fin (n + 1) → ℝ) × N ↦ simplexExtCoeff j q.1) :=
    (contDiff_simplexExtCoeff j).contMDiff.comp contMDiff_fst
  have hm : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod I) (𝓘(ℝ, Fin n → ℝ).prod I) k
      (fun q : (Fin (n + 1) → ℝ) × N ↦ (simplexExtMap j q.1, q.2)) :=
    (contDiff_simplexExtMap j).contMDiff.prodMap contMDiff_id
  exact ContMDiffOn.smul hc.contMDiffOn ((hG (simplexExtFace j)).comp hm.contMDiffOn
    fun q hq ↦ ⟨mapsTo_simplexExtMap j hq.1, hq.2⟩)

end Extension

end SymplecticGeometry

end
