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
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Data.Fin.Tuple.Spacing
import SymplecticGeometry.LinearAlgebra.Finsupp.Pi
public import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.LinearAlgebra.Fin.PartialSums
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Ordered coordinates on the simplex

This file describes the vertices of the `n`-simplex in ordered coordinates and the affine maps
between simplices given by maps of vertices. In these coordinates the simplex is Tau Ceti's order
polytope `TauCeti.orderPolytope (Fin n)`, the set of `x : Fin n → ℝ` with
`0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`; it is convex and compact with nonempty interior
(`TauCeti.convex_orderPolytope`, `TauCeti.isCompact_orderPolytope` and
`TauCeti.interior_orderPolytope_nonempty`, in `SymplecticGeometry.Analysis.Convex.OrderPolytope`).
Its vertex `simplexVertex n i`, for `i : Fin (n + 1)`, has its first `n - i` coordinates equal
to `0` and the others equal to `1`. So vertex `0` is the origin and vertex `n` is the point with
all coordinates `1`, and the vertices are the points of the simplex whose coordinates are all `0`
or `1` (`exists_simplexVertex_eq_iff`).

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
`sum_simplexCoordsToBary`, `baryToSimplexCoords_mem_orderPolytope`).

So the simplex is the convex hull of its vertices (`convexHull_range_simplexVertex`), and the
barycentric coordinates give a homeomorphism `orderPolytopeHomeomorphStdSimplex n` with Mathlib's
standard simplex `Convexity.StdSimplex ℝ (Fin (n + 1))`, which sends vertex `i` to the point mass
at `i` and intertwines `simplexCoordsRestrict f` with `Convexity.StdSimplex.map f`. Finally, the
affine map `simplexCoordsToCorner n` keeps the barycentric coordinates of the vertices other
than `0`, and so passes to Tau Ceti's corner coordinates: it sends vertex `i` to vertex `i` of
`TauCeti.fullSimplex n` (`simplexCoordsToCorner_simplexVertex`) and conjugates
`simplexCoordsMap f` to `TauCeti.simplexMapAmbient f`, for the same `f`
(`simplexCoordsToCorner_simplexCoordsMap`).

The ordered coordinates are those in which families of data over simplices are written in Floer
theory, for instance the families of Floer data that index the thickened moduli spaces of Floer
trajectories.

## Main definitions

* `simplexVertex n i`;
* `simplexCoordsToBary n`, `baryToSimplexCoords n`;
* `simplexCoordsMap f`, and its restriction `simplexCoordsRestrict f` to the simplices;
* `orderPolytopeHomeomorphStdSimplex n`;
* `simplexCoordsToCorner n`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
-/

public section

open Convexity Finset Set TauCeti

namespace SymplecticGeometry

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
  classical
  refine ⟨?_, fun ⟨hx, h01⟩ ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    refine ⟨simplexVertex_mem n i, fun k ↦ ?_⟩
    rw [simplexVertex_apply]
    split_ifs <;> simp
  rw [mem_orderPolytope] at hx
  set S : Finset (Fin n) := {k | x k = 1} with hS
  have hup {k l : Fin n} (hk : x k = 1) (hkl : k ≤ l) : x l = 1 :=
    le_antisymm (hx.1 l).2 (hk ▸ hx.2 hkl)
  refine ⟨⟨#S, Nat.lt_succ_of_le ((card_le_univ S).trans (by simp))⟩, funext fun k ↦ ?_⟩
  rw [simplexVertex_apply]
  rcases h01 k with hk | hk
  · -- every coordinate equal to `1` comes after `k`, so `#S + k < n`
    have hsub : S ⊆ Finset.Ioi k := fun l hl ↦ by
      rw [hS, mem_filter] at hl
      rw [Finset.mem_Ioi]
      by_contra! hlk
      have := hup hl.2 hlk
      rw [hk] at this
      norm_num at this
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Ioi k)
    rw [hk]
    split_ifs with h
    · simp only at h
      omega
    · rfl
  · -- every coordinate from `k` on is `1`, so `n ≤ #S + k`
    have hsub : Finset.Ici k ⊆ S := fun l hl ↦ by
      rw [hS, mem_filter]
      exact ⟨mem_univ _, hup hk (Finset.mem_Ici.1 hl)⟩
    have := (Fin.card_Ici k).symm.trans_le (Finset.card_le_card hsub)
    rw [hk]
    split_ifs with h
    · rfl
    · simp only at h
      omega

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
  rw [mem_orderPolytope] at hx
  exact tupleSpacings_nonneg hx.2 (fun k ↦ (hx.1 k).1) (fun k ↦ (hx.1 k).2) zero_le_one i.rev

/-- Nonnegative barycentric coordinates of sum one give a point of the simplex
`orderPolytope (Fin n)`. -/
theorem baryToSimplexCoords_mem_orderPolytope {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy₀ : ∀ i, 0 ≤ y i) (hy₁ : ∑ i, y i = 1) :
    baryToSimplexCoords n y ∈ orderPolytope (Fin n) := by
  refine mem_orderPolytope.2 ⟨fun k ↦ ⟨?_, ?_⟩, fun k l hkl ↦ ?_⟩
  · rw [baryToSimplexCoords_apply]
    exact sum_nonneg fun i _ ↦ hy₀ i
  · rw [baryToSimplexCoords_apply, ← hy₁]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ hy₀ i
  · have : (k : ℕ) ≤ l := hkl
    simp only [baryToSimplexCoords_apply]
    exact sum_le_sum_of_subset_of_nonneg
      (monotone_filter_right _ fun i _ h ↦ by omega)
      fun i _ _ ↦ hy₀ i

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
  (⟨simplexCoordsMap f, continuous_simplexCoordsMap f⟩ :
    (Fin m → ℝ) →ᴬ[ℝ] (Fin n → ℝ)).contDiff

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
theorem simplexCoordsToCorner_simplexVertex_zero (n : ℕ) :
    simplexCoordsToCorner n (simplexVertex n 0) = 0 := by
  ext k
  simp [simplexCoordsToCorner_apply, Fin.succ_ne_zero]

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

end SymplecticGeometry

end
