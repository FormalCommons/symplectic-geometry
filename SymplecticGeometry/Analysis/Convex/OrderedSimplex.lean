/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import TauCeti.Combinatorics.PosetPolytope.Basic
public import TauCeti.Data.Fin.Tuple.Spacing
import SymplecticGeometry.Algebra.BigOperators.Powerset
import SymplecticGeometry.Analysis.Calculus.AddTorsor.AffineMap
import SymplecticGeometry.Data.Fin.Tuple.Spacing
import SymplecticGeometry.LinearAlgebra.Finsupp.Pi
import TauCeti.LinearAlgebra.Fin.PartialSums
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Ordered coordinates on the simplex

This file describes the vertices of the `n`-simplex in ordered coordinates and the action of
`SimplexCategory` on it by affine maps. In these coordinates the simplex is Tau Ceti's order
polytope `TauCeti.orderPolytope (Fin n)`, the set of `x : Fin n → ℝ` with
`0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`; it is convex and compact with nonempty interior
(`TauCeti.convex_orderPolytope`, `TauCeti.isCompact_orderPolytope` and
`TauCeti.interior_orderPolytope_nonempty`, in `SymplecticGeometry.Analysis.Convex.OrderPolytope`).
Its vertex `simplexVertex n i`, for `i : Fin (n + 1)`, has its first `n - i` coordinates equal
to `0` and the others equal to `1`. So vertex `0` is the origin and vertex `n` is the point with
all coordinates `1`.

A morphism `f : ⦋m⦌ ⟶ ⦋n⦌` of `SimplexCategory` gives the affine map
`simplexCoordsMap f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)` that sends vertex `i` to vertex `f i`.
It is defined on the whole space, so that it is smooth, and it maps `orderPolytope (Fin m)` into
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

The last section extends functions from the boundary of the `(n + 1)`-simplex to the whole
simplex. Given functions `g i : orderPolytope (Fin n) → F`, one for each face `i : Fin (n + 2)`,
that agree where the faces meet, `simplexBoundaryExtension g` is a function on
`orderPolytope (Fin (n + 1))` that restricts to `g i` on the face `i`
(`simplexBoundaryExtension_simplexCoordsRestrict_δ`). It is a finite sum
`∑ j, simplexExtCoeff j x • g (simplexExtFace j) (simplexExtMap j x)` with smooth coefficients
and affine maps `simplexExtMap j` that send the simplex into the face simplex, all independent
of `g` and `F`, so that it applies to families with parameters. The construction, with `t` the
barycentric coordinates: for a vertex `v`, moving the weights of a set `S` of other vertices to `v`
(`simplexMergeMap v S`) maps the simplex onto a face; near `v` the simplex is an orthant, and the
alternating sum over the nonempty `S` of the values at these points is the usual
inclusion–exclusion extension from the coordinate hyperplanes of an orthant, correct on every
face that contains `v`. Weighting it by `t v`, which vanishes on the face opposite `v`, and
summing over `v` gives an extension correct on every face. The alternating sum cancels by
`Finset.sum_powerset_neg_one_pow_card_smul_eq_zero`.
`apply_eq_apply_of_simplexCoordsMap_δ_eq` derives the agreement of the `g i` from the simplicial
identities, in the form of Tau Ceti's `SSet.boundary.IsCompatible` for the faces of a map out
of the boundary `∂Δ[n + 1]`.

The ordered coordinates are those in which families of data over simplices are written in Floer
theory, for instance the families of Floer data that index the thickened moduli spaces of Floer
trajectories.

## Main definitions

* `simplexVertex n i`;
* `simplexCoordsToBary n`, `baryToSimplexCoords n`;
* `simplexCoordsMap f`, and its restriction `simplexCoordsRestrict f` to the simplices;
* `simplexFaceRetract k`, which inverts `simplexCoordsMap (SimplexCategory.δ k)` on its image,
  and `simplexMergeMap v S`;
* `simplexBoundaryExtension g`, with `simplexExtCoeff`, `simplexExtFace` and `simplexExtMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
-/

public section

open CategoryTheory Finset Set TauCeti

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

theorem simplexCoordsToBary_injective (n : ℕ) : Function.Injective (simplexCoordsToBary n) :=
  Function.LeftInverse.injective (baryToSimplexCoords_simplexCoordsToBary n)

/-! ### The affine maps of morphisms of `SimplexCategory` -/

/-- The affine map `(Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)` of a morphism `f : ⦋m⦌ ⟶ ⦋n⦌` of
`SimplexCategory`: in barycentric coordinates it is `FunOnFinite.linearMap ℝ ℝ f`, so it sends
the vertex `i` to the vertex `f i` (`simplexCoordsMap_vertex`). -/
noncomputable def simplexCoordsMap {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  (baryToSimplexCoords n).toAffineMap.comp
    ((FunOnFinite.linearMap ℝ ℝ f.toOrderHom).toAffineMap.comp (simplexCoordsToBary m))

theorem simplexCoordsMap_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (x : Fin m → ℝ) : simplexCoordsMap f x =
      baryToSimplexCoords n (FunOnFinite.linearMap ℝ ℝ f.toOrderHom (simplexCoordsToBary m x)) :=
  (rfl)

@[simp]
theorem simplexCoordsMap_vertex {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (i : Fin (m + 1)) : simplexCoordsMap f (simplexVertex m i) = simplexVertex n (f.toOrderHom i) :=
  by rw [simplexCoordsMap_apply, simplexCoordsToBary_simplexVertex, FunOnFinite.linearMap_piSingle,
    baryToSimplexCoords_single]

/-- Pushing the barycentric coordinates of a point of the `m`-simplex forward along any map
`σ : Fin (m + 1) → Fin (n + 1)` gives the barycentric coordinates of a point of the `n`-simplex. -/
theorem baryToSimplexCoords_linearMap_mem_orderPolytope {m n : ℕ}
    (σ : Fin (m + 1) → Fin (n + 1)) {x : Fin m → ℝ} (hx : x ∈ orderPolytope (Fin m)) :
    baryToSimplexCoords n (FunOnFinite.linearMap ℝ ℝ σ (simplexCoordsToBary m x)) ∈
      orderPolytope (Fin n) :=
  baryToSimplexCoords_mem_orderPolytope (fun i ↦ by
    classical
    rw [FunOnFinite.linearMap_apply_apply]
    exact sum_nonneg fun j _ ↦ simplexCoordsToBary_nonneg hx j)
    (by simp)

theorem mapsTo_simplexCoordsMap {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    MapsTo (simplexCoordsMap f) (orderPolytope (Fin m)) (orderPolytope (Fin n)) := fun _ hx ↦
  baryToSimplexCoords_linearMap_mem_orderPolytope _ hx

@[simp]
theorem simplexCoordsMap_id (n : ℕ) :
    simplexCoordsMap (𝟙 (SimplexCategory.mk n)) = AffineMap.id ℝ (Fin n → ℝ) := by
  ext x : 1
  rw [simplexCoordsMap_apply, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
    FunOnFinite.linearMap_id, LinearMap.id_apply, baryToSimplexCoords_simplexCoordsToBary,
    AffineMap.id_apply]

theorem simplexCoordsMap_comp {m n p : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (g : SimplexCategory.mk n ⟶ SimplexCategory.mk p) :
    simplexCoordsMap (f ≫ g) = (simplexCoordsMap g).comp (simplexCoordsMap f) := by
  ext x : 1
  have hsum : ∑ i, FunOnFinite.linearMap ℝ ℝ f.toOrderHom (simplexCoordsToBary m x) i = 1 := by
    simp
  rw [AffineMap.comp_apply, simplexCoordsMap_apply f, simplexCoordsMap_apply g,
    simplexCoordsToBary_baryToSimplexCoords hsum, simplexCoordsMap_apply,
    SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, FunOnFinite.linearMap_comp,
    LinearMap.comp_apply]

theorem continuous_simplexCoordsMap {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) : Continuous (simplexCoordsMap f) :=
  (simplexCoordsMap f).continuous_of_finiteDimensional

theorem contDiff_simplexCoordsMap {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {k : WithTop ℕ∞} : ContDiff ℝ k (simplexCoordsMap f) :=
  (simplexCoordsMap f).contDiff_of_finiteDimensional

/-- The vertex `i` of `orderPolytope (Fin n)`, as a point of the subtype. -/
abbrev simplexVertexPt (n : ℕ) (i : Fin (n + 1)) : orderPolytope (Fin n) :=
  ⟨simplexVertex n i, simplexVertex_mem n i⟩

section Restrict

variable {m n p : ℕ}

/-- The map `orderPolytope (Fin m) → orderPolytope (Fin n)` that `simplexCoordsMap f` restricts
to. -/
noncomputable def simplexCoordsRestrict (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    orderPolytope (Fin m) → orderPolytope (Fin n) :=
  (mapsTo_simplexCoordsMap f).restrict _ _ _

@[simp]
theorem coe_simplexCoordsRestrict (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (x : orderPolytope (Fin m)) :
    (simplexCoordsRestrict f x : Fin n → ℝ) = simplexCoordsMap f x :=
  (rfl)

theorem continuous_simplexCoordsRestrict (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    Continuous (simplexCoordsRestrict f) :=
  (continuous_simplexCoordsMap f).restrict (mapsTo_simplexCoordsMap f)

@[simp]
theorem simplexCoordsRestrict_vertex (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (i : Fin (m + 1)) :
    simplexCoordsRestrict f (simplexVertexPt m i) = simplexVertexPt n (f.toOrderHom i) :=
  Subtype.ext (simplexCoordsMap_vertex f i)

/-- Near the vertex `i` of the `m`-simplex, `simplexCoordsRestrict f` tends to the vertex `f i`
of the `n`-simplex. -/
theorem tendsto_simplexCoordsRestrict_vertex (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (i : Fin (m + 1)) :
    Filter.Tendsto (simplexCoordsRestrict f) (nhds (simplexVertexPt m i))
      (nhds (simplexVertexPt n (f.toOrderHom i))) :=
  (continuous_simplexCoordsRestrict f).tendsto' _ _ (simplexCoordsRestrict_vertex f i)

@[simp]
theorem simplexCoordsRestrict_id (x : orderPolytope (Fin n)) :
    simplexCoordsRestrict (𝟙 (SimplexCategory.mk n)) x = x :=
  Subtype.ext (by rw [coe_simplexCoordsRestrict, simplexCoordsMap_id, AffineMap.id_apply])

theorem simplexCoordsRestrict_comp (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (g : SimplexCategory.mk n ⟶ SimplexCategory.mk p) (x : orderPolytope (Fin m)) :
    simplexCoordsRestrict (f ≫ g) x = simplexCoordsRestrict g (simplexCoordsRestrict f x) :=
  Subtype.ext (by rw [coe_simplexCoordsRestrict, simplexCoordsMap_comp, AffineMap.comp_apply,
    coe_simplexCoordsRestrict, coe_simplexCoordsRestrict])

end Restrict

/-! ### Extension from the boundary of the simplex -/

section Extension

variable {n : ℕ}

theorem simplexCoordsToBary_simplexCoordsMap {m : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (x : Fin m → ℝ) :
    simplexCoordsToBary n (simplexCoordsMap f x) =
      FunOnFinite.linearMap ℝ ℝ f.toOrderHom (simplexCoordsToBary m x) := by
  rw [simplexCoordsMap_apply, simplexCoordsToBary_baryToSimplexCoords (by simp)]

/-- The barycentric coordinate `i` of a point of the face `simplexCoordsMap (SimplexCategory.δ i)`
vanishes. -/
theorem simplexCoordsToBary_simplexCoordsMap_δ_self (i : Fin (n + 2)) (y : Fin n → ℝ) :
    simplexCoordsToBary (n + 1) (simplexCoordsMap (SimplexCategory.δ i) y) i = 0 := by
  rw [simplexCoordsToBary_simplexCoordsMap]
  exact FunOnFinite.linearMap_apply_eq_zero fun l hl ↦ absurd hl (Fin.succAbove_ne i l)

theorem simplexCoordsToBary_simplexCoordsMap_δ_succAbove (i : Fin (n + 2)) (y : Fin n → ℝ)
    (l : Fin (n + 1)) :
    simplexCoordsToBary (n + 1) (simplexCoordsMap (SimplexCategory.δ i) y) (i.succAbove l) =
      simplexCoordsToBary n y l := by
  rw [simplexCoordsToBary_simplexCoordsMap]
  exact FunOnFinite.linearMap_apply_of_injective (Fin.succAbove_right_injective (p := i)) _ l

/-- The affine map `(Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin n → ℝ)` that forgets the barycentric
coordinate `k`. On the face of the `(n + 1)`-simplex where that coordinate vanishes it inverts
`simplexCoordsMap (SimplexCategory.δ k)` (`simplexCoordsMap_δ_simplexFaceRetract`,
`simplexFaceRetract_simplexCoordsMap_δ`). -/
noncomputable def simplexFaceRetract (k : Fin (n + 2)) : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  (baryToSimplexCoords n).toAffineMap.comp
    ((LinearMap.funLeft ℝ ℝ k.succAbove).toAffineMap.comp (simplexCoordsToBary (n + 1)))

theorem simplexFaceRetract_apply (k : Fin (n + 2)) (x : Fin (n + 1) → ℝ) :
    simplexFaceRetract k x =
      baryToSimplexCoords n (fun l ↦ simplexCoordsToBary (n + 1) x (k.succAbove l)) :=
  (rfl)

theorem mapsTo_simplexFaceRetract (k : Fin (n + 2)) :
    MapsTo (simplexFaceRetract k) (orderPolytope (Fin (n + 1))) (orderPolytope (Fin n)) :=
  fun x hx ↦ by
    rw [simplexFaceRetract_apply]
    refine baryToSimplexCoords_mem_orderPolytope_of_sum_le
      (fun l ↦ simplexCoordsToBary_nonneg hx _) ?_
    have h := Fin.sum_univ_succAbove (simplexCoordsToBary (n + 1) x) k
    rw [sum_simplexCoordsToBary] at h
    linarith [simplexCoordsToBary_nonneg hx k]

theorem simplexCoordsToBary_simplexFaceRetract {k : Fin (n + 2)} {x : Fin (n + 1) → ℝ}
    (hx : simplexCoordsToBary (n + 1) x k = 0) (l : Fin (n + 1)) :
    simplexCoordsToBary n (simplexFaceRetract k x) l =
      simplexCoordsToBary (n + 1) x (k.succAbove l) := by
  have h := Fin.sum_univ_succAbove (simplexCoordsToBary (n + 1) x) k
  rw [sum_simplexCoordsToBary, hx, zero_add] at h
  rw [simplexFaceRetract_apply, simplexCoordsToBary_baryToSimplexCoords h.symm]

/-- A point whose barycentric coordinate `k` vanishes lies on the face
`simplexCoordsMap (SimplexCategory.δ k)`. -/
theorem simplexCoordsMap_δ_simplexFaceRetract {k : Fin (n + 2)} {x : Fin (n + 1) → ℝ}
    (hx : simplexCoordsToBary (n + 1) x k = 0) :
    simplexCoordsMap (SimplexCategory.δ k) (simplexFaceRetract k x) = x := by
  refine simplexCoordsToBary_injective _ (funext fun l ↦ ?_)
  rcases Fin.eq_self_or_eq_succAbove k l with rfl | ⟨l, rfl⟩
  · rw [simplexCoordsToBary_simplexCoordsMap_δ_self, hx]
  · rw [simplexCoordsToBary_simplexCoordsMap_δ_succAbove,
      simplexCoordsToBary_simplexFaceRetract hx]

@[simp]
theorem simplexFaceRetract_simplexCoordsMap_δ (k : Fin (n + 2)) (y : Fin n → ℝ) :
    simplexFaceRetract k (simplexCoordsMap (SimplexCategory.δ k) y) = y := by
  rw [simplexFaceRetract_apply]
  simp_rw [simplexCoordsToBary_simplexCoordsMap_δ_succAbove]
  exact baryToSimplexCoords_simplexCoordsToBary n y

/-- The affine map of the `n`-simplex to itself that moves the barycentric coordinates of the
vertices in `S` to the vertex `v`. It maps the simplex to its face spanned by `v` and the
vertices outside `S`. -/
noncomputable def simplexMergeMap (v : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  (baryToSimplexCoords n).toAffineMap.comp
    ((FunOnFinite.linearMap ℝ ℝ (S.piecewise (fun _ ↦ v) id)).toAffineMap.comp
      (simplexCoordsToBary n))

theorem simplexMergeMap_apply (v : Fin (n + 1)) (S : Finset (Fin (n + 1))) (x : Fin n → ℝ) :
    simplexMergeMap v S x = baryToSimplexCoords n
      (FunOnFinite.linearMap ℝ ℝ (S.piecewise (fun _ ↦ v) id) (simplexCoordsToBary n x)) :=
  (rfl)

theorem simplexCoordsToBary_simplexMergeMap (v : Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (x : Fin n → ℝ) : simplexCoordsToBary n (simplexMergeMap v S x) =
      FunOnFinite.linearMap ℝ ℝ (S.piecewise (fun _ ↦ v) id) (simplexCoordsToBary n x) := by
  rw [simplexMergeMap_apply, simplexCoordsToBary_baryToSimplexCoords (by simp)]

theorem mapsTo_simplexMergeMap (v : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    MapsTo (simplexMergeMap v S) (orderPolytope (Fin n)) (orderPolytope (Fin n)) := fun _ hx ↦
  baryToSimplexCoords_linearMap_mem_orderPolytope _ hx

/-- The barycentric coordinates of `simplexMergeMap v S x` at the vertices of `S` vanish, if `v`
is not in `S`. -/
theorem simplexCoordsToBary_simplexMergeMap_of_mem {v : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hv : v ∉ S) {l : Fin (n + 1)} (hl : l ∈ S) (x : Fin n → ℝ) :
    simplexCoordsToBary n (simplexMergeMap v S x) l = 0 := by
  rw [simplexCoordsToBary_simplexMergeMap]
  refine FunOnFinite.linearMap_apply_eq_zero fun m hm ↦ ?_
  by_cases hmS : m ∈ S
  · rw [Finset.piecewise_eq_of_mem _ _ _ hmS] at hm
    exact absurd (hm ▸ hl) hv
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hmS, id] at hm
    exact absurd (hm ▸ hl) hmS

/-- `simplexMergeMap v S` keeps the barycentric coordinates at the vertices other than `v` and
outside `S`. -/
theorem simplexCoordsToBary_simplexMergeMap_of_notMem {v : Fin (n + 1)}
    {S : Finset (Fin (n + 1))} {l : Fin (n + 1)} (hlS : l ∉ S) (hlv : l ≠ v) (x : Fin n → ℝ) :
    simplexCoordsToBary n (simplexMergeMap v S x) l = simplexCoordsToBary n x l := by
  classical
  rw [simplexCoordsToBary_simplexMergeMap, FunOnFinite.linearMap_apply_apply,
    sum_eq_single_of_mem l (by simp [Finset.piecewise_eq_of_notMem _ _ _ hlS])]
  intro m hm hml
  rw [mem_filter] at hm
  by_cases hmS : m ∈ S
  · rw [Finset.piecewise_eq_of_mem _ _ _ hmS] at hm
    exact absurd hm.2.symm hlv
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hmS] at hm
    exact absurd hm.2 hml

/-- Adding to `S` a vertex at which the barycentric coordinate of `x` vanishes does not change
`simplexMergeMap v S x`. -/
theorem simplexMergeMap_insert_apply {v i : Fin (n + 1)} (S : Finset (Fin (n + 1)))
    {x : Fin n → ℝ} (hx : simplexCoordsToBary n x i = 0) :
    simplexMergeMap v (insert i S) x = simplexMergeMap v S x := by
  rw [simplexMergeMap_apply, simplexMergeMap_apply,
    FunOnFinite.linearMap_congr_of_ne_zero fun m hm ↦ ?_]
  exact Finset.piecewise_insert_of_ne _ _ _ (fun h : m = i ↦ hm (h ▸ hx))

@[simp]
theorem simplexMergeMap_empty (v : Fin (n + 1)) :
    simplexMergeMap v ∅ = AffineMap.id ℝ (Fin n → ℝ) := by
  ext x : 1
  rw [simplexMergeMap_apply, Finset.piecewise_empty, FunOnFinite.linearMap_id, LinearMap.id_apply,
    baryToSimplexCoords_simplexCoordsToBary, AffineMap.id_apply]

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
  (simplexFaceRetract (simplexExtFace j)).comp (simplexMergeMap j.1 j.2)

theorem simplexExtMap_apply (j : SimplexExtIndex n) (x : Fin (n + 1) → ℝ) :
    simplexExtMap j x = simplexFaceRetract (simplexExtFace j) (simplexMergeMap j.1 j.2 x) :=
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
  (mapsTo_simplexFaceRetract _).comp (mapsTo_simplexMergeMap _ _)

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The extension of a family `g i : orderPolytope (Fin n) → F`, `i : Fin (n + 2)`, of functions
on the faces of the `(n + 1)`-simplex to the whole simplex: the sum over `j` of
`simplexExtCoeff j x • g (simplexExtFace j) (simplexExtMap j x)`. It is linear in `g`, and if
the `g i` agree where the faces meet, it restricts to `g i` on the face `i`
(`simplexBoundaryExtension_simplexCoordsRestrict_δ`).

Explicitly, with `t` the barycentric coordinates and `P v S` the map `simplexMergeMap v S`, it is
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
`simplexMergeMap v S x`, read through `simplexFaceRetract i`. -/
theorem simplexExtCoeff_smul_eq_smul_apply_simplexFaceRetract
    {g : Fin (n + 2) → orderPolytope (Fin n) → F}
    (hg : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap (SimplexCategory.δ a) y = simplexCoordsMap (SimplexCategory.δ b) z →
        g a y = g b z)
    {i : Fin (n + 2)} {x : orderPolytope (Fin (n + 1))}
    (hxi : simplexCoordsToBary (n + 1) x i = 0) (v : Fin (n + 2)) (S : Finset (Fin (n + 2))) :
    simplexExtCoeff (v, S) x •
        g (simplexExtFace (v, S)) ⟨simplexExtMap (v, S) x, mapsTo_simplexExtMap _ x.property⟩ =
      simplexExtCoeff (v, S) x • g i ⟨simplexFaceRetract i (simplexMergeMap v S x),
        mapsTo_simplexFaceRetract i (mapsTo_simplexMergeMap v S x.property)⟩ := by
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
    rw [simplexExtMap_apply, simplexCoordsMap_δ_simplexFaceRetract
      (simplexCoordsToBary_simplexMergeMap_of_mem h.1 hk _),
      simplexCoordsMap_δ_simplexFaceRetract]
    by_cases hiS : i ∈ S
    · exact simplexCoordsToBary_simplexMergeMap_of_mem h.1 hiS _
    · rw [simplexCoordsToBary_simplexMergeMap_of_notMem hiS (Ne.symm hvi)]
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
theorem simplexBoundaryExtension_simplexCoordsRestrict_δ
    {g : Fin (n + 2) → orderPolytope (Fin n) → F}
    (hg : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap (SimplexCategory.δ a) y = simplexCoordsMap (SimplexCategory.δ b) z →
        g a y = g b z)
    (i : Fin (n + 2)) (y : orderPolytope (Fin n)) :
    simplexBoundaryExtension g (simplexCoordsRestrict (SimplexCategory.δ i) y) = g i y := by
  set x := simplexCoordsRestrict (SimplexCategory.δ i) y with hx
  have hxi : simplexCoordsToBary (n + 1) x i = 0 := by
    rw [hx, coe_simplexCoordsRestrict, simplexCoordsToBary_simplexCoordsMap_δ_self]
  have hinner : ∀ v, ∑ S, simplexExtCoeff (v, S) x •
      g i ⟨simplexFaceRetract i (simplexMergeMap v S x),
        mapsTo_simplexFaceRetract i (mapsTo_simplexMergeMap v S x.property)⟩ =
      simplexCoordsToBary (n + 1) x v • g i y := fun v ↦ by
    rw [sum_simplexExtCoeff_smul hxi _ fun S ↦ by simp only [simplexMergeMap_insert_apply S hxi]]
    simp only [simplexMergeMap_empty, AffineMap.id_apply, hx, coe_simplexCoordsRestrict,
      simplexFaceRetract_simplexCoordsMap_δ]
  rw [simplexBoundaryExtension_def, Fintype.sum_prod_type]
  simp_rw [simplexExtCoeff_smul_eq_smul_apply_simplexFaceRetract hg hxi, hinner, ← sum_smul]
  rw [sum_simplexCoordsToBary, one_smul]

/-- The faces of the `1`-simplex meet nowhere: two points on the faces `a` and `b` are equal
only if `a = b`. -/
theorem eq_of_simplexCoordsMap_δ_eq_simplexCoordsMap_δ {a b : Fin 2} {y z : Fin 0 → ℝ}
    (h : simplexCoordsMap (SimplexCategory.δ a) y = simplexCoordsMap (SimplexCategory.δ b) z) :
    a = b := by
  by_contra hab
  have hs := sum_simplexCoordsToBary 1 (simplexCoordsMap (SimplexCategory.δ a) y)
  have ha := simplexCoordsToBary_simplexCoordsMap_δ_self a y
  have hb := simplexCoordsToBary_simplexCoordsMap_δ_self b z
  rw [← h] at hb
  rw [Fin.sum_univ_two] at hs
  fin_cases a <;> fin_cases b <;> simp_all

/- The case `n = m + 1` of `apply_eq_apply_of_simplexCoordsMap_δ_eq`. -/
private theorem apply_eq_apply_of_simplexCoordsMap_δ_eq_succ {m : ℕ} {X : Type*}
    {g : Fin (m + 3) → orderPolytope (Fin (m + 1)) → X}
    (hg : ∀ (a b : Fin (m + 3)) (hab : a < b) (w : orderPolytope (Fin m)),
      g a (simplexCoordsRestrict (SimplexCategory.δ (b.pred (Fin.ne_zero_of_lt hab))) w) =
        g b (simplexCoordsRestrict (SimplexCategory.δ (a.castPred (Fin.ne_last_of_lt hab))) w))
    {a b : Fin (m + 3)} {y z : orderPolytope (Fin (m + 1))}
    (h : simplexCoordsMap (SimplexCategory.δ a) y = simplexCoordsMap (SimplexCategory.δ b) z) :
    g a y = g b z := by
  suffices H : ∀ a b (y z : orderPolytope (Fin (m + 1))), a < b →
      simplexCoordsMap (SimplexCategory.δ a) y = simplexCoordsMap (SimplexCategory.δ b) z →
        g a y = g b z by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact H a b y z hab h
    · exact congrArg (g a) (Subtype.ext (by simpa using congrArg (simplexFaceRetract a) h))
    · exact (H b a z y hab h.symm).symm
  intro a b y z hab h
  set a' := a.castPred (Fin.ne_last_of_lt hab)
  set b' := b.pred (Fin.ne_zero_of_lt hab)
  have hy : simplexCoordsToBary (m + 1) y b' = 0 := by
    rw [← simplexCoordsToBary_simplexCoordsMap_δ_succAbove a, Fin.succAbove_pred_of_lt _ _ hab, h,
      simplexCoordsToBary_simplexCoordsMap_δ_self]
  let w : orderPolytope (Fin m) :=
    ⟨simplexFaceRetract b' y, mapsTo_simplexFaceRetract b' y.property⟩
  have hyw : simplexCoordsRestrict (SimplexCategory.δ b') w = y :=
    Subtype.ext (simplexCoordsMap_δ_simplexFaceRetract hy)
  have hzw : simplexCoordsRestrict (SimplexCategory.δ a') w = z := by
    have hab' : a' ≤ b' := by
      rw [Fin.le_def, Fin.coe_castPred, Fin.val_pred]
      have : (a : ℕ) < b := hab
      omega
    have hδ : SimplexCategory.δ a' ≫ SimplexCategory.δ b =
        SimplexCategory.δ b' ≫ SimplexCategory.δ a := by
      simpa [a', b'] using SimplexCategory.δ_comp_δ hab'
    have hb : simplexCoordsMap (SimplexCategory.δ b) (simplexCoordsMap (SimplexCategory.δ a') w) =
        simplexCoordsMap (SimplexCategory.δ b) z := by
      rw [← h, ← AffineMap.comp_apply, ← simplexCoordsMap_comp, hδ, simplexCoordsMap_comp,
        AffineMap.comp_apply, ← coe_simplexCoordsRestrict, hyw]
    exact Subtype.ext (by simpa using congrArg (simplexFaceRetract b) hb)
  rw [← hyw, ← hzw]
  exact hg a b hab w

/-- Functions `g i` on the faces of the `(n + 1)`-simplex that satisfy the simplicial identities
`g a ∘ δ (b - 1) = g b ∘ δ a` for `a < b`, as Tau Ceti's `SSet.boundary.IsCompatible` states them
for the faces of a map `∂Δ[n + 1] ⟶ X`, agree wherever two faces meet. As there, the hypothesis
is `True` for `n = 0`, where two distinct faces do not meet. This gives the hypothesis of
`simplexBoundaryExtension_simplexCoordsRestrict_δ`. -/
theorem apply_eq_apply_of_simplexCoordsMap_δ_eq {X : Type*}
    {g : Fin (n + 2) → orderPolytope (Fin n) → X}
    (hg : match n, g with
      | 0, _ => True
      | m + 1, g => ∀ (a b : Fin (m + 3)) (hab : a < b) (w : orderPolytope (Fin m)),
          g a (simplexCoordsRestrict (SimplexCategory.δ (b.pred (Fin.ne_zero_of_lt hab))) w) =
            g b (simplexCoordsRestrict (SimplexCategory.δ (a.castPred (Fin.ne_last_of_lt hab))) w))
    {a b : Fin (n + 2)} {y z : orderPolytope (Fin n)}
    (h : simplexCoordsMap (SimplexCategory.δ a) y = simplexCoordsMap (SimplexCategory.δ b) z) :
    g a y = g b z := by
  obtain _ | m := n
  · obtain rfl := eq_of_simplexCoordsMap_δ_eq_simplexCoordsMap_δ h
    exact congrArg (g a) (Subsingleton.elim y z)
  · exact apply_eq_apply_of_simplexCoordsMap_δ_eq_succ hg h

end Extension

end SymplecticGeometry

end
