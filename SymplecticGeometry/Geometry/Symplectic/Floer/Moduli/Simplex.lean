/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.OrderClosed

/-!
# Ordered coordinates on the simplex

The thickened moduli spaces of Floer trajectories are indexed by families of Floer data over
simplices. This file gives the coordinates on the `n`-simplex in which those families are written:
`Floer.simplexCoords n` is the set of `x : Fin n → ℝ` with `0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`, and
its vertex `Floer.simplexVertex n i`, for `i : Fin (n + 1)`, has its first `n - i` coordinates
equal to `0` and the others equal to `1`. So vertex `0` is the origin and vertex `n` is the point
with all coordinates `1`.

A morphism `f : ⦋m⦌ ⟶ ⦋n⦌` of `SimplexCategory` gives the affine map
`Floer.simplexCoordsMap f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)` that sends vertex `i` to vertex `f i`.
It is defined on the whole space, so that it is smooth, and it maps `simplexCoords m` into
`simplexCoords n` (`Floer.mapsTo_simplexCoordsMap`). These maps are functorial
(`Floer.simplexCoordsMap_id`, `Floer.simplexCoordsMap_comp`).

The map is built through barycentric coordinates: `Floer.simplexCoordsToBary n` sends a point to
its barycentric coordinates on `Fin (n + 1) → ℝ`, with respect to the vertices above, and
`Floer.baryToSimplexCoords n` goes back. In between acts Mathlib's
`FunOnFinite.linearMap ℝ ℝ f`, the map that `StdSimplex.map` uses on `stdSimplex ℝ (Fin (m + 1))`.
The two passages are inverse to each other on the hyperplane of sum one
(`Floer.simplexCoordsToBary_baryToSimplexCoords`,
`Floer.baryToSimplexCoords_simplexCoordsToBary`), and they map `simplexCoords n` and
`stdSimplex ℝ (Fin (n + 1))` onto each other.

## Main definitions

* `Floer.simplexCoords n`, `Floer.simplexVertex n i`;
* `Floer.simplexCoordsToBary n`, `Floer.baryToSimplexCoords n`;
* `Floer.simplexCoordsMap f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
-/

public section

open CategoryTheory Finset Set

/-- The linear map `(X → M) →ₗ[R] (Y → M)` induced by a map `X → Y` preserves the sum of all
values. -/
theorem FunOnFinite.sum_linearMap_apply {R M X Y : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Fintype X] [Fintype Y] (f : X → Y) (s : X → M) :
    ∑ y, FunOnFinite.linearMap R M f s y = ∑ x, s x := by
  classical
  simp only [FunOnFinite.linearMap_apply_apply]
  exact sum_fiberwise univ f s

namespace SymplecticGeometry

namespace Floer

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

/-- The coordinate `n - i` of `x : Fin n → ℝ`, extended by `1` at `i = 0` and by `0` for
`n < i`. The barycentric coordinate `i` of `x` is `simplexCoordsExt n i x - simplexCoordsExt n
(i + 1) x`. -/
noncomputable def simplexCoordsExt (n i : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  if h0 : i = 0 then AffineMap.const ℝ _ 1
  else if h : i ≤ n then (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
    (⟨n - i, by omega⟩ : Fin n)).toAffineMap
  else AffineMap.const ℝ _ 0

@[simp]
theorem simplexCoordsExt_zero (n : ℕ) (x : Fin n → ℝ) : simplexCoordsExt n 0 x = 1 := by
  simp [simplexCoordsExt]

theorem simplexCoordsExt_of_lt (n i : ℕ) (hi : n < i) (x : Fin n → ℝ) :
    simplexCoordsExt n i x = 0 := by
  simp [simplexCoordsExt, show i ≠ 0 by omega, show ¬i ≤ n by omega]

theorem simplexCoordsExt_of_le (n i : ℕ) (h0 : i ≠ 0) (hi : i ≤ n) (x : Fin n → ℝ) :
    simplexCoordsExt n i x = x ⟨n - i, by omega⟩ := by
  simp [simplexCoordsExt, h0, hi]

/-- On `simplexCoords n` the extended coordinates decrease in `i`. -/
theorem simplexCoordsExt_succ_le {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplexCoords n)
    (i : ℕ) : simplexCoordsExt n (i + 1) x ≤ simplexCoordsExt n i x := by
  rcases lt_or_ge n (i + 1) with h | h
  · rw [simplexCoordsExt_of_lt n (i + 1) h]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [simplexCoordsExt_zero]; norm_num
    rcases lt_or_ge n i with h' | h'
    · rw [simplexCoordsExt_of_lt n i h']
    · rw [simplexCoordsExt_of_le n i hi.ne' h']; exact hx.2.1 _
  · rw [simplexCoordsExt_of_le n (i + 1) (by omega) h]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [simplexCoordsExt_zero]; exact hx.2.2 _
    · rw [simplexCoordsExt_of_le n i hi.ne' (by omega)]
      exact hx.1 (show (n - (i + 1) : ℕ) ≤ n - i by omega)

/-- The barycentric coordinates of a point of `Fin n → ℝ` with respect to the vertices
`simplexVertex n i`: the coordinate `i` of `simplexCoordsToBary n x` is `x (n - i) - x (n - i - 1)`,
where `x n` is read as `1` and `x (-1)` as `0`. -/
noncomputable def simplexCoordsToBary (n : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
  AffineMap.pi fun i : Fin (n + 1) ↦ simplexCoordsExt n i - simplexCoordsExt n (i + 1)

theorem simplexCoordsToBary_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin (n + 1)) :
    simplexCoordsToBary n x i = simplexCoordsExt n i x - simplexCoordsExt n (i + 1) x :=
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

theorem sum_simplexCoordsToBary (n : ℕ) (x : Fin n → ℝ) : ∑ i, simplexCoordsToBary n x i = 1 := by
  simp only [simplexCoordsToBary_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ simplexCoordsExt n i x - simplexCoordsExt n (i + 1) x),
    sum_range_sub', simplexCoordsExt_zero, simplexCoordsExt_of_lt n (n + 1) (by omega), sub_zero]

private theorem simplexCoordsExt_baryToSimplexCoords {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy : ∑ i, y i = 1) (i : ℕ) :
    simplexCoordsExt n i (baryToSimplexCoords n y) = ∑ j : Fin (n + 1) with i ≤ j.val, y j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [simplexCoordsExt_zero, hy]
  rcases lt_or_ge n i with h | h
  · rw [simplexCoordsExt_of_lt n i h, eq_comm]
    exact sum_eq_zero fun j hj ↦ by
      have := j.isLt
      simp only [mem_filter] at hj
      omega
  · rw [simplexCoordsExt_of_le n i hi.ne' h, baryToSimplexCoords_apply]
    exact sum_congr (filter_congr fun j _ ↦ by simp only; omega) fun _ _ ↦ rfl

/-- On the hyperplane of sum one, `simplexCoordsToBary n` undoes `baryToSimplexCoords n`. -/
theorem simplexCoordsToBary_baryToSimplexCoords {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy : ∑ i, y i = 1) : simplexCoordsToBary n (baryToSimplexCoords n y) = y := by
  ext i
  rw [simplexCoordsToBary_apply, simplexCoordsExt_baryToSimplexCoords hy,
    simplexCoordsExt_baryToSimplexCoords hy]
  have hIci : ({j | i.val ≤ j.val} : Finset (Fin (n + 1))) = Finset.Ici i := by
    ext j
    simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    rw [Fin.le_def]
  have hIoi : ({j | i.val + 1 ≤ j.val} : Finset (Fin (n + 1))) = Finset.Ioi i := by
    ext j
    simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    rw [Fin.lt_def]
    omega
  rw [hIci, hIoi, ← sum_Ioi_add_eq_sum_Ici, add_sub_cancel_left]

@[simp]
theorem baryToSimplexCoords_simplexCoordsToBary (n : ℕ) (x : Fin n → ℝ) :
    baryToSimplexCoords n (simplexCoordsToBary n x) = x := by
  ext k
  have hk := k.isLt
  set g : ℕ → ℝ := fun j ↦ simplexCoordsExt n j x
  rw [baryToSimplexCoords_apply, sum_filter]
  simp only [simplexCoordsToBary_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if n ≤ j + k.val then g j - g (j + 1) else 0),
    ← sum_range_add_sum_Ico _ (show n - k ≤ n + 1 by omega),
    sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [show ¬n ≤ j + k.val by omega], zero_add,
    sum_congr rfl (g := fun j ↦ g j - g (j + 1)) fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; simp [show n ≤ j + k.val by omega]]
  have htel : ∀ a b : ℕ, a ≤ b → ∑ j ∈ Ico a b, (g j - g (j + 1)) = g a - g b := fun a b h ↦ by
    rw [← neg_sub (g b), ← sum_Ico_sub (f := g) h, ← sum_neg_distrib]
    simp only [neg_sub]
  rw [htel _ _ (by omega)]
  simp only [g]
  rw [simplexCoordsExt_of_lt n (n + 1) (by omega), sub_zero,
    simplexCoordsExt_of_le n (n - k) (by omega) (by omega)]
  congr 1
  ext
  simp only
  omega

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
  sub_nonneg.2 (simplexCoordsExt_succ_le hx i)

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
    (by rw [FunOnFinite.sum_linearMap_apply, sum_simplexCoordsToBary])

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
    rw [FunOnFinite.sum_linearMap_apply, sum_simplexCoordsToBary]
  rw [AffineMap.comp_apply, simplexCoordsMap_apply f, simplexCoordsMap_apply g,
    simplexCoordsToBary_baryToSimplexCoords hsum, simplexCoordsMap_apply,
    SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, FunOnFinite.linearMap_comp,
    LinearMap.comp_apply]

end Floer

end SymplecticGeometry

end
