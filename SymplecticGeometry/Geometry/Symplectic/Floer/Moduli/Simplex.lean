/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Data.Fin.Tuple.Spacing
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Data.Fin.Tuple.Spacing
import SymplecticGeometry.LinearAlgebra.Finsupp.Pi
import TauCeti.LinearAlgebra.Fin.PartialSums
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Ordered coordinates on the simplex and the simplicial set of Floer data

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
`Floer.baryToSimplexCoords n` goes back. In between acts Mathlib's `FunOnFinite.linearMap ℝ ℝ f`,
which sums weights over the fibres of `f`. The barycentric coordinates are Tau Ceti's gaps
`TauCeti.tupleSpacings 0 1 x`, read in the reverse order, so their sum is one by
`TauCeti.sum_tupleSpacings`; the two passages are inverse to each other on the hyperplane of sum
one (`Floer.simplexCoordsToBary_baryToSimplexCoords`,
`Floer.baryToSimplexCoords_simplexCoordsToBary`), by `TauCeti.sum_Iic_tupleSpacings` and the
injectivity of `TauCeti.partialSumsLinearEquiv`. They exchange `simplexCoords n` and the
nonnegative weights of sum one (`Floer.simplexCoordsToBary_nonneg`,
`Floer.sum_simplexCoordsToBary`, `Floer.baryToSimplexCoords_mem_simplexCoords`).

A family of Floer data over the `n`-simplex, `Floer.JHSimplex ω n`, consists of a family `J` of
smooth almost complex structures tamed by `ω` and a family `H` of `1`-periodic time-dependent
Hamiltonians, both indexed by the points of `simplexCoords n`, jointly smooth and constant near
the vertices, with `J` compatible with `ω` and `H` nondegenerate at each vertex: every
`1`-periodic orbit there, contractible or not, is nondegenerate, in the form of the hypothesis of
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.finite_periodicSolutions_hamiltonianVectorField`.
Joint smoothness of `J` is written in the charts of `M` through Tau Ceti's
`TauCeti.Floer.almostComplexInChartAt`, in the form in which Tau Ceti's Floer theory on manifolds
asks for it, so that the data can be handed to Tau Ceti's theorems. Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructureFamily` is not used, since it is a family over a whole
manifold of parameters. Since the families are indexed by
the simplex alone, two families are equal exactly when their data are (`Floer.JHSimplex.ext`);
smoothness is asked of an extension to `Fin n → ℝ`, which `ContDiffOn` sees only on the simplex.
A family pulls back along `Floer.simplexCoordsMap f` (`Floer.JHSimplex.pullback`), functorially,
and the families form the simplicial set `Floer.jh ω`. The number `Floer.JHSimplex.variation σ`
is the sum over the coordinates of the suprema of the partial derivatives of `H` along the
simplex.

## Main definitions

* `Floer.simplexCoords n`, `Floer.simplexVertex n i`;
* `Floer.simplexCoordsToBary n`, `Floer.baryToSimplexCoords n`;
* `Floer.simplexCoordsMap f`, and its restriction `Floer.simplexCoordsRestrict f` to the simplices;
* `Floer.JHSimplex ω n`, its data at the vertices `Floer.JHSimplex.vertexJ`,
  `Floer.JHSimplex.vertexH`, and its pullback `Floer.JHSimplex.pullback f`;
* `Floer.JHSimplex.variation σ`;
* `Floer.jh ω`, the simplicial set of families of Floer data, and the equivalence
  `Floer.jhObjEquiv ω n` of its `n`-simplices with `Floer.JHSimplex ω n`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
-/

public section

open CategoryTheory Finset Set TauCeti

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

theorem continuous_simplexCoordsMap {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) : Continuous (simplexCoordsMap f) :=
  (simplexCoordsMap f).continuous_of_finiteDimensional

theorem contDiff_simplexCoordsMap {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {k : WithTop ℕ∞} : ContDiff ℝ k (simplexCoordsMap f) :=
  (⟨simplexCoordsMap f, continuous_simplexCoordsMap f⟩ :
    (Fin m → ℝ) →ᴬ[ℝ] (Fin n → ℝ)).contDiff

/-- The vertex `i` of `simplexCoords n`, as a point of the subtype. -/
abbrev simplexVertexPt (n : ℕ) (i : Fin (n + 1)) : simplexCoords n :=
  ⟨simplexVertex n i, simplexVertex_mem n i⟩

section Restrict

variable {m n p : ℕ}

/-- The map `simplexCoords m → simplexCoords n` that `simplexCoordsMap f` restricts to. -/
noncomputable def simplexCoordsRestrict (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    simplexCoords m → simplexCoords n :=
  (mapsTo_simplexCoordsMap f).restrict _ _ _

@[simp]
theorem coe_simplexCoordsRestrict (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (x : simplexCoords m) :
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
theorem simplexCoordsRestrict_id (x : simplexCoords n) :
    simplexCoordsRestrict (𝟙 (SimplexCategory.mk n)) x = x :=
  Subtype.ext (by rw [coe_simplexCoordsRestrict, simplexCoordsMap_id, AffineMap.id_apply])

theorem simplexCoordsRestrict_comp (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (g : SimplexCategory.mk n ⟶ SimplexCategory.mk p) (x : simplexCoords m) :
    simplexCoordsRestrict (f ≫ g) x = simplexCoordsRestrict g (simplexCoordsRestrict f x) :=
  Subtype.ext (by rw [coe_simplexCoordsRestrict, simplexCoordsMap_comp, AffineMap.comp_apply,
    coe_simplexCoordsRestrict, coe_simplexCoordsRestrict])

end Restrict

/-! ### Families of Floer data over a simplex -/

section JHSimplex

open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- A **family of Floer data over the `n`-simplex**, for a two-form `ω` on `M`: a family `J` of
smooth almost complex structures on `M` tamed by `ω` and a family `H` of time-dependent
Hamiltonians on `M`, `1`-periodic in time, both indexed by the points of `simplexCoords n`, such
that

* both are smooth jointly in the point of the simplex and the point of `M` (and the time, for
  `H`). Smoothness of `J` is read in the charts of `M` through Tau Ceti's
  `TauCeti.Floer.almostComplexInChartAt`, as in Tau Ceti's Floer theory on manifolds; since
  `ContDiffOn` only sees values on the set, it is stated for an extension of the family to the
  whole of `Fin n → ℝ`, and likewise for `H`;
* both are constant near each vertex;
* `J` is compatible with `ω` at each vertex;
* at each vertex, every `1`-periodic orbit of `X_{H_t}`, contractible or not, is nondegenerate:
  its starting point is a nondegenerate fixed point of the time-one map. The field
  `X_{H_t}` is Tau Ceti's `ω.hamiltonianVectorField (-H_t)`, so that `ι(X_{H_t}) ω = -dH_t`, the
  sign convention of the capped orbits `SymplecticGeometry.Floer.DiscCappedOrbit`. -/
@[ext]
structure JHSimplex (ω : SmoothTwoForm I M) (n : ℕ) where
  /-- The almost complex structures, indexed by the points of the simplex. -/
  J : simplexCoords n → SmoothAlmostComplexStructure I M
  /-- The time-dependent Hamiltonians, indexed by the points of the simplex. -/
  H : simplexCoords n → ℝ → M → ℝ
  tames : ∀ x, ω.Tames (J x)
  periodic : ∀ x t, H x (t + 1) = H x t
  exists_contDiffOn_J : ∃ J' : (Fin n → ℝ) → SmoothAlmostComplexStructure I M,
    (∀ x : simplexCoords n, J' x = J x) ∧
    ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
      (simplexCoords n ×ˢ (extChartAt I α).target)
  exists_contMDiffOn_H : ∃ H' : (Fin n → ℝ) → ℝ → M → ℝ,
    (∀ x : simplexCoords n, H' x = H x) ∧
    ContMDiffOn (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun p : ((Fin n → ℝ) × ℝ) × M ↦ H' p.1.1 p.1.2 p.2) ((simplexCoords n ×ˢ univ) ×ˢ univ)
  eventually_J_eq : ∀ i, ∀ᶠ x in 𝓝 (simplexVertexPt n i), J x = J (simplexVertexPt n i)
  eventually_H_eq : ∀ i, ∀ᶠ x in 𝓝 (simplexVertexPt n i), H x = H (simplexVertexPt n i)
  compatible : ∀ i, ω.Compatible (J (simplexVertexPt n i))
  nondegenerate : ∀ i, ∀ γ ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (-H (simplexVertexPt n i) t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-H (simplexVertexPt n i) t)) 0 1)
      (γ 0)

namespace JHSimplex

variable {ω : SmoothTwoForm I M} {m n p : ℕ}

/-- The almost complex structure of a family at the vertex `i`. -/
def vertexJ (σ : JHSimplex ω n) (i : Fin (n + 1)) : SmoothAlmostComplexStructure I M :=
  σ.J (simplexVertexPt n i)

/-- The Hamiltonian of a family at the vertex `i`. -/
def vertexH (σ : JHSimplex ω n) (i : Fin (n + 1)) : ℝ → M → ℝ :=
  σ.H (simplexVertexPt n i)

theorem vertexJ_def (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    σ.vertexJ i = σ.J (simplexVertexPt n i) :=
  (rfl)

theorem vertexH_def (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    σ.vertexH i = σ.H (simplexVertexPt n i) :=
  (rfl)

theorem compatible_vertexJ (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    ω.Compatible (σ.vertexJ i) :=
  σ.compatible i

/-- The **pullback** of a family of Floer data over the `n`-simplex along the affine map
`simplexCoordsMap f` of a morphism `f : ⦋m⦌ ⟶ ⦋n⦌` of `SimplexCategory`: the family over the
`m`-simplex whose data at `x` are those of `σ` at `simplexCoordsMap f x`. Its vertex `i` carries
the data of `σ` at the vertex `f i` (`vertexJ_pullback`, `vertexH_pullback`). -/
noncomputable def pullback (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n) :
    JHSimplex ω m where
  J x := σ.J (simplexCoordsRestrict f x)
  H x := σ.H (simplexCoordsRestrict f x)
  tames x := σ.tames _
  periodic x := σ.periodic _
  exists_contDiffOn_J := by
    obtain ⟨J', hJ', hJ⟩ := σ.exists_contDiffOn_J
    refine ⟨fun z ↦ J' (simplexCoordsMap f z), fun x ↦ hJ' (simplexCoordsRestrict f x), fun α ↦ ?_⟩
    exact Floer.contDiffOn_almostComplexInChartAt_comp
      (J := fun z ↦ (J' z).almostComplexStructureAt) (hJ α) (contDiff_simplexCoordsMap f)
      fun q hq ↦ ⟨mapsTo_simplexCoordsMap f hq.1, hq.2⟩
  exists_contMDiffOn_H := by
    obtain ⟨H', hH', hH⟩ := σ.exists_contMDiffOn_H
    refine ⟨fun z ↦ H' (simplexCoordsMap f z), fun x ↦ hH' (simplexCoordsRestrict f x), ?_⟩
    have hg : ContMDiff (𝓘(ℝ, (Fin m → ℝ) × ℝ).prod I) (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I)
        (⊤ : ℕ∞)
        (fun q : ((Fin m → ℝ) × ℝ) × M ↦ ((simplexCoordsMap f q.1.1, q.1.2), q.2)) :=
      ((contDiff_simplexCoordsMap f).prodMap contDiff_id).contMDiff.prodMap contMDiff_id
    exact hH.comp hg.contMDiffOn fun q hq ↦
      ⟨⟨mapsTo_simplexCoordsMap f hq.1.1, mem_univ _⟩, mem_univ _⟩
  eventually_J_eq i := by
    simpa only [simplexCoordsRestrict_vertex] using
      (tendsto_simplexCoordsRestrict_vertex f i).eventually (σ.eventually_J_eq _)
  eventually_H_eq i := by
    simpa only [simplexCoordsRestrict_vertex] using
      (tendsto_simplexCoordsRestrict_vertex f i).eventually (σ.eventually_H_eq _)
  compatible i := by
    simpa only [simplexCoordsRestrict_vertex] using σ.compatible (f.toOrderHom i)
  nondegenerate i := by
    simpa only [simplexCoordsRestrict_vertex] using σ.nondegenerate (f.toOrderHom i)

@[simp]
theorem pullback_J (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n)
    (x : simplexCoords m) : (σ.pullback f).J x = σ.J (simplexCoordsRestrict f x) :=
  (rfl)

@[simp]
theorem pullback_H (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n)
    (x : simplexCoords m) : (σ.pullback f).H x = σ.H (simplexCoordsRestrict f x) :=
  (rfl)

@[simp]
theorem vertexJ_pullback (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n)
    (i : Fin (m + 1)) : (σ.pullback f).vertexJ i = σ.vertexJ (f.toOrderHom i) := by
  rw [vertexJ_def, pullback_J, simplexCoordsRestrict_vertex, vertexJ_def]

@[simp]
theorem vertexH_pullback (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n)
    (i : Fin (m + 1)) : (σ.pullback f).vertexH i = σ.vertexH (f.toOrderHom i) := by
  rw [vertexH_def, pullback_H, simplexCoordsRestrict_vertex, vertexH_def]

@[simp]
theorem pullback_id (σ : JHSimplex ω n) : σ.pullback (𝟙 (SimplexCategory.mk n)) = σ := by
  ext : 1 <;> funext x <;> simp

theorem pullback_comp (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (g : SimplexCategory.mk n ⟶ SimplexCategory.mk p) (σ : JHSimplex ω p) :
    σ.pullback (f ≫ g) = (σ.pullback g).pullback f := by
  ext : 1 <;> funext x <;> simp [simplexCoordsRestrict_comp]

/-- The **variation** `c(σ)` of a family of Floer data: the sum over the coordinates `j` of the
supremum, over the points `x` of the simplex, the times `t` and the points `y` of `M`, of the
absolute value of the partial derivative `∂H/∂x_j (x, t, y)`, taken within `simplexCoords n`.
When `M` is compact the suprema are maxima; where a supremum is not finite, it is read as `0`. -/
noncomputable def variation (σ : JHSimplex ω n) : ℝ :=
  ∑ j : Fin n, ⨆ (x : simplexCoords n) (t : ℝ) (y : M),
    |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0) (simplexCoords n) x
      (Pi.single j 1)|

theorem variation_def (σ : JHSimplex ω n) :
    σ.variation = ∑ j : Fin n, ⨆ (x : simplexCoords n) (t : ℝ) (y : M),
      |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0) (simplexCoords n) x
        (Pi.single j 1)| :=
  (rfl)

theorem variation_nonneg (σ : JHSimplex ω n) : 0 ≤ σ.variation :=
  sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun _ ↦ abs_nonneg _

end JHSimplex

end JHSimplex

/-! ### The simplicial set of Floer data -/

section jh

open Opposite

universe uE uH uM

variable {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The **simplicial set of Floer data** of a two-form `ω`: its `n`-simplices are the families
`JHSimplex ω n` of Floer data over the `n`-simplex, and a morphism `f` of `SimplexCategory` acts
by `JHSimplex.pullback f`. -/
@[expose] noncomputable def jh (ω : SmoothTwoForm I M) : SSet.{max uE uM} where
  obj x := JHSimplex ω x.unop.len
  map {x _} f := TypeCat.ofHom fun σ : JHSimplex ω x.unop.len ↦ σ.pullback f.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun σ ↦ JHSimplex.pullback_id σ
  map_comp f g := ConcreteCategory.hom_ext _ _ fun σ ↦ JHSimplex.pullback_comp g.unop f.unop σ

variable (ω : SmoothTwoForm I M)

/-- The `n`-simplices of `jh ω` are the families `JHSimplex ω n`. The equivalence is the
identity; `simp` states the action of `jh ω` through it (`jhObjEquiv_map_apply`), at the type
`JHSimplex ω n`, as Mathlib does for the singular simplicial set with `TopCat.toSSetObjEquiv`. -/
noncomputable def jhObjEquiv (n : ℕ) : (jh ω).obj (op (SimplexCategory.mk n)) ≃ JHSimplex ω n :=
  Equiv.refl _

/-- A morphism `f` of `SimplexCategory` acts on the simplices of `jh ω` by
`JHSimplex.pullback f`. -/
@[simp]
theorem jhObjEquiv_map_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (σ : (jh ω).obj (op (SimplexCategory.mk n))) :
    jhObjEquiv ω m ((jh ω).map f.op σ) = (jhObjEquiv ω n σ).pullback f :=
  (rfl)

end jh

end Floer

end SymplecticGeometry

end
