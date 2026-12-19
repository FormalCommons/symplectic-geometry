/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Data.Fin.Tuple.Spacing
import SymplecticGeometry.Data.Fin.Tuple.Spacing
import SymplecticGeometry.LinearAlgebra.Finsupp.Pi
import TauCeti.LinearAlgebra.Fin.PartialSums
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Ordered coordinates on the simplex

This file describes the `n`-simplex in ordered coordinates and the action of `SimplexCategory` on
it by affine maps. `simplexCoords n` is the set of `x : Fin n → ℝ` with
`0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`, a convex compact set with nonempty interior, and its vertex
`simplexVertex n i`, for `i : Fin (n + 1)`, has its first `n - i` coordinates
equal to `0` and the others equal to `1`. So vertex `0` is the origin and vertex `n` is the point
with all coordinates `1`.

A morphism `f : ⦋m⦌ ⟶ ⦋n⦌` of `SimplexCategory` gives the affine map
`simplexCoordsMap f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)` that sends vertex `i` to vertex `f i`.
It is defined on the whole space, so that it is smooth, and it maps `simplexCoords m` into
`simplexCoords n` (`mapsTo_simplexCoordsMap`). These maps are functorial
(`simplexCoordsMap_id`, `simplexCoordsMap_comp`).

The map is built through barycentric coordinates: `simplexCoordsToBary n` sends a point to
its barycentric coordinates on `Fin (n + 1) → ℝ`, with respect to the vertices above, and
`baryToSimplexCoords n` goes back. In between acts Mathlib's `FunOnFinite.linearMap ℝ ℝ f`,
which sums weights over the fibres of `f`. The barycentric coordinates are Tau Ceti's gaps
`TauCeti.tupleSpacings 0 1 x`, read in the reverse order, so their sum is one by
`TauCeti.sum_tupleSpacings`; the two passages are inverse to each other on the hyperplane of sum
one (`simplexCoordsToBary_baryToSimplexCoords`,
`baryToSimplexCoords_simplexCoordsToBary`), by `TauCeti.sum_Iic_tupleSpacings` and the
injectivity of `TauCeti.partialSumsLinearEquiv`. They exchange `simplexCoords n` and the
nonnegative weights of sum one (`simplexCoordsToBary_nonneg`,
`sum_simplexCoordsToBary`, `baryToSimplexCoords_mem_simplexCoords`).

Tau Ceti's `TauCeti.fullSimplex` and `TauCeti.simplexMapAmbient` give the same simplex and maps
in corner coordinates on `EuclideanSpace ℝ (Fin n)`, with vertex `0` at the origin and the other
vertices at the basis vectors. The ordered coordinates are those in which families of data over
simplices are written in Floer theory, for instance the families of Floer data that index the
thickened moduli spaces of Floer trajectories.

## Main definitions

* `simplexCoords n`, `simplexVertex n i`;
* `simplexCoordsToBary n`, `baryToSimplexCoords n`;
* `simplexCoordsMap f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
-/

public section

open CategoryTheory Finset Set TauCeti

namespace SymplecticGeometry

/-! ### The simplex and its vertices -/

/-- The `n`-simplex in ordered coordinates: the points `x : Fin n → ℝ` with
`0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`. For `n = 0` it is the single point of `Fin 0 → ℝ`. -/
def simplexCoords (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1}

theorem mem_simplexCoords {n : ℕ} {x : Fin n → ℝ} :
    x ∈ simplexCoords n ↔ Monotone x ∧ (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1 :=
  Iff.rfl

/-- The vertex `i` of `simplexCoords n`: its coordinate `k` is `1` if `n ≤ i + k` and `0`
otherwise, so its first `n - i` coordinates are `0` and the others are `1`. -/
def simplexVertex (n : ℕ) (i : Fin (n + 1)) : Fin n → ℝ :=
  fun k ↦ if n ≤ (i : ℕ) + k then 1 else 0

theorem simplexVertex_apply (n : ℕ) (i : Fin (n + 1)) (k : Fin n) :
    simplexVertex n i k = if n ≤ (i : ℕ) + k then 1 else 0 :=
  (rfl)

@[simp]
theorem simplexVertex_mem (n : ℕ) (i : Fin (n + 1)) : simplexVertex n i ∈ simplexCoords n := by
  refine ⟨fun k l hkl ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [simplexVertex_apply]
  · have : (k : ℕ) ≤ l := hkl
    split_ifs <;> first | omega | norm_num
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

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

theorem convex_simplexCoords (n : ℕ) : Convex ℝ (simplexCoords n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.1 hij) hb)
  · exact add_nonneg (mul_nonneg ha (hx.2.1 i)) (mul_nonneg hb (hy.2.1 i))
  · calc a * x i + b * y i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 i) ha)
            (mul_le_mul_of_nonneg_left (hy.2.2 i) hb)
      _ = 1 := by rw [mul_one, mul_one, hab]

theorem isClosed_simplexCoords (n : ℕ) : IsClosed (simplexCoords n) := by
  have : simplexCoords n =
      {x | Monotone x} ∩ ((⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩ ⋂ i, {x | x i ≤ 1}) := by
    ext x
    simp [mem_simplexCoords]
  rw [this]
  exact isClosed_monotone.inter ((isClosed_iInter fun i ↦ isClosed_le continuous_const
    (continuous_apply i)).inter (isClosed_iInter fun i ↦ isClosed_le (continuous_apply i)
    continuous_const))

theorem simplexCoords_subset_pi_Icc (n : ℕ) :
    simplexCoords n ⊆ Set.pi univ fun _ ↦ Icc (0 : ℝ) 1 :=
  fun _ hx i _ ↦ ⟨hx.2.1 i, hx.2.2 i⟩

theorem isCompact_simplexCoords (n : ℕ) : IsCompact (simplexCoords n) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_simplexCoords n)
    (simplexCoords_subset_pi_Icc n)

theorem interior_simplexCoords_nonempty (n : ℕ) : (interior (simplexCoords n)).Nonempty := by
  let O : Set (Fin n → ℝ) := (⋂ i, ⋂ j, ⋂ (_ : i < j), {x | x i < x j}) ∩
    ((⋂ i, {x | 0 < x i}) ∩ ⋂ i, {x | x i < 1})
  have hO : IsOpen O :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j)).inter
    ((isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const))
  have hsub : O ⊆ simplexCoords n := by
    intro x hx
    simp only [O, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hx
    exact ⟨fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hx.1 i j h).le,
      fun i ↦ (hx.2.1 i).le, fun i ↦ (hx.2.2 i).le⟩
  refine ⟨fun k ↦ ((k : ℕ) + 1 : ℝ) / (n + 1), interior_maximal hsub hO ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  simp only [O, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by positivity, fun i ↦ ?_⟩
  · have : (i : ℝ) < j := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) hn
  · rw [div_lt_one hn]
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    linarith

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

/-- The barycentric coordinates of a point of `simplexCoords n` are nonnegative; their sum is `1`
by `sum_simplexCoordsToBary`. -/
theorem simplexCoordsToBary_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplexCoords n)
    (i : Fin (n + 1)) : 0 ≤ simplexCoordsToBary n x i :=
  tupleSpacings_nonneg hx.1 hx.2.1 hx.2.2 zero_le_one i.rev

/-- Nonnegative barycentric coordinates of sum one give a point of `simplexCoords n`. -/
theorem baryToSimplexCoords_mem_simplexCoords {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy₀ : ∀ i, 0 ≤ y i) (hy₁ : ∑ i, y i = 1) : baryToSimplexCoords n y ∈ simplexCoords n := by
  refine ⟨fun k l hkl ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have : (k : ℕ) ≤ l := hkl
    simp only [baryToSimplexCoords_apply]
    exact sum_le_sum_of_subset_of_nonneg
      (monotone_filter_right _ fun i _ h ↦ by omega)
      fun i _ _ ↦ hy₀ i
  · rw [baryToSimplexCoords_apply]
    exact sum_nonneg fun i _ ↦ hy₀ i
  · rw [baryToSimplexCoords_apply, ← hy₁]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ hy₀ i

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

theorem mapsTo_simplexCoordsMap {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    MapsTo (simplexCoordsMap f) (simplexCoords m) (simplexCoords n) := fun x hx ↦ by
  rw [simplexCoordsMap_apply]
  exact baryToSimplexCoords_mem_simplexCoords (fun i ↦ by
    classical
    rw [FunOnFinite.linearMap_apply_apply]
    exact sum_nonneg fun j _ ↦ simplexCoordsToBary_nonneg hx j)
    (by simp)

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

end SymplecticGeometry

end
