/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Closeds
public import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
import SymplecticGeometry.Topology.Sets.VietorisTopology
import TauCeti.Topology.ContinuousOn.ClosedGraph

/-!
# The curve of a point of the cube in the simplex

On a flow line of `Floer.simplexFlowField n` in the simplex `orderPolytope (Fin n)`, consecutive
coordinates satisfy `tan (π y_j / 2) = r_j * tan (π y_(j+1) / 2)`, where `r_j` is the ratio
`Floer.SimplexFlowLine.ratio` of the line. Clearing the denominators gives an equation that
still makes sense where a coordinate equals `1`. For `x : Fin (n - 1) → ℝ`, the set
`Floer.cubeCurve x` consists of the points `y` of the simplex with

`sin (π y_j / 2) * cos (π y_(j+1) / 2) = x j * cos (π y_j / 2) * sin (π y_(j+1) / 2)`

for every `j : Fin (n - 1)`, where `j` and `j + 1` are read in `Fin n`.

This file gives its membership lemma (`Floer.mem_cubeCurve_iff`), shows that it is closed and
compact for every `x` (`Floer.isClosed_cubeCurve`, `Floer.isCompact_cubeCurve`), that it contains
the vertices `0` and `n` of the simplex (`Floer.simplexVertex_zero_mem_cubeCurve`,
`Floer.simplexVertex_last_mem_cubeCurve`), and treats the cases `n ≤ 1`, where there are no
equations and the curve is the whole simplex (`Floer.cubeCurve_of_le_one`), a single point when
`n = 0` (`Floer.cubeCurve_zero`). The set of pairs `(x, y)` with `y` on the curve of `x` is
closed (`Floer.isClosed_setOfPred_mem_cubeCurve`).

For `x ≥ 0`, any two points of the curve are comparable coordinatewise
(`Floer.le_total_of_mem_cubeCurve`): moving along the curve, all coordinates move in the same
direction. Where `x j = 0` the equation says `y_j = 0` or `y_(j+1) = 1`, and comparability still
holds. Hence a point of the curve is determined by the sum of its coordinates
(`Floer.injOn_sum_cubeCurve`). For `x` in the cube `[0, 1]^(n - 1)` and `0 ≤ c ≤ n` a point
with coordinate sum `c` exists (`Floer.exists_mem_cubeCurve_sum_eq`): when all `x j` are
positive, the path `t ↦ (2 / π) * θ_k(t)`, `t ∈ [0, π / 2]`, with
`tan θ_k(t) = (∏_{i ≥ k} x i) tan t` runs on the curve from `0` to `1`, and the intermediate
value theorem applies; in general, `x` is the limit of `max x ε`, and the
curve's equation is closed in `(x, y)`. The point is `Floer.cubeCurvePoint x c`
(`Floer.existsUnique_mem_cubeCurve_sum_eq`, `Floer.cubeCurvePoint_mem`,
`Floer.sum_cubeCurvePoint`, `Floer.eq_cubeCurvePoint`); for `n = 1` it is the point `c`
(`Floer.cubeCurvePoint_one`).

The point `Floer.cubeCurvePoint x c` is jointly continuous in `(x, c)` on the cube times
`[0, n]` (`Floer.continuousOn_cubeCurvePoint`): its values lie in the compact simplex, and its
graph is cut out by the closed conditions of lying on the curve and having coordinate sum `c`,
so Tau Ceti's closed graph theorem on a set, `TauCeti.continuousOn_of_closure_graphOn_inter_subset`,
applies.

For `x` in the cube, the curve is therefore the image of `[0, n]` under `Floer.cubeCurvePoint x`
(`Floer.cubeCurve_eq_image`). As a nonempty compact set, `Floer.cubeCurveNonemptyCompacts x`, it
depends continuously on `x` in the cube (`Floer.continuousOn_cubeCurveNonemptyCompacts`), for the
Vietoris topology, which is that of the Hausdorff distance: the point is jointly continuous in `x`
and the sum, and images of the fixed compact set `[0, n]` under a jointly continuous family of
maps vary continuously (`TopologicalSpace.NonemptyCompacts.continuousOn_of_coe_eq_image`, from
Mathlib's `Continuous.nonemptyCompacts_map'`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10
-/

public section

open Set Real TauCeti

namespace SymplecticGeometry

namespace Floer

variable {n : ℕ}

/-- The **curve of `x`** in the simplex `orderPolytope (Fin n)`, for `x : Fin (n - 1) → ℝ`: the
points `y` of the simplex with
`sin (π y_j / 2) * cos (π y_(j+1) / 2) = x j * cos (π y_j / 2) * sin (π y_(j+1) / 2)` for every
`j : Fin (n - 1)`, where `j` and `j + 1` are read in `Fin n`. -/
noncomputable def cubeCurve (x : Fin (n - 1) → ℝ) : Set (Fin n → ℝ) :=
  {y | y ∈ orderPolytope (Fin n) ∧ ∀ j : Fin (n - 1),
    sin (π * y ⟨j, by omega⟩ / 2) * cos (π * y ⟨j + 1, by omega⟩ / 2) =
      x j * cos (π * y ⟨j, by omega⟩ / 2) * sin (π * y ⟨j + 1, by omega⟩ / 2)}

theorem mem_cubeCurve_iff {x : Fin (n - 1) → ℝ} {y : Fin n → ℝ} :
    y ∈ cubeCurve x ↔ y ∈ orderPolytope (Fin n) ∧ ∀ j : Fin (n - 1),
      sin (π * y ⟨j, by omega⟩ / 2) * cos (π * y ⟨j + 1, by omega⟩ / 2) =
        x j * cos (π * y ⟨j, by omega⟩ / 2) * sin (π * y ⟨j + 1, by omega⟩ / 2) :=
  Iff.rfl

theorem cubeCurve_subset_orderPolytope (x : Fin (n - 1) → ℝ) :
    cubeCurve x ⊆ orderPolytope (Fin n) :=
  fun _ hy ↦ hy.1

/-- The set of pairs `(x, y)` with `y` on the curve of `x` is closed. -/
theorem isClosed_setOfPred_mem_cubeCurve :
    IsClosed {p : (Fin (n - 1) → ℝ) × (Fin n → ℝ) | p.2 ∈ cubeCurve p.1} := by
  simp only [mem_cubeCurve_iff, ofPred_and, ofPred_forall]
  exact (isCompact_orderPolytope.isClosed.preimage continuous_snd).inter
    (isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop))

theorem isClosed_cubeCurve (x : Fin (n - 1) → ℝ) : IsClosed (cubeCurve x) :=
  isClosed_setOfPred_mem_cubeCurve.preimage (Continuous.prodMk_right x)

theorem isCompact_cubeCurve (x : Fin (n - 1) → ℝ) : IsCompact (cubeCurve x) :=
  isCompact_orderPolytope.of_isClosed_subset (isClosed_cubeCurve x)
    (cubeCurve_subset_orderPolytope x)

/-- The vertex `0` of the simplex, the origin, lies on every curve `cubeCurve x`. -/
theorem simplexVertex_zero_mem_cubeCurve (x : Fin (n - 1) → ℝ) :
    simplexVertex n 0 ∈ cubeCurve x := by
  refine ⟨simplexVertex_mem n 0, fun j ↦ ?_⟩
  simp

/-- The vertex `n` of the simplex, the point with all coordinates `1`, lies on every curve
`cubeCurve x`. -/
theorem simplexVertex_last_mem_cubeCurve (x : Fin (n - 1) → ℝ) :
    simplexVertex n (Fin.last n) ∈ cubeCurve x := by
  refine ⟨simplexVertex_mem n _, fun j ↦ ?_⟩
  simp

theorem cubeCurve_nonempty (x : Fin (n - 1) → ℝ) : (cubeCurve x).Nonempty :=
  ⟨_, simplexVertex_zero_mem_cubeCurve x⟩

/-- For `n ≤ 1` there are no equations, so the curve is the whole simplex. -/
theorem cubeCurve_of_le_one (hn : n ≤ 1) (x : Fin (n - 1) → ℝ) :
    cubeCurve x = orderPolytope (Fin n) := by
  have : IsEmpty (Fin (n - 1)) := by rw [show n - 1 = 0 by omega]; infer_instance
  ext y
  simp [mem_cubeCurve_iff]

/-- For `n = 0` the curve is the single point of the simplex. -/
theorem cubeCurve_zero (x : Fin (0 - 1) → ℝ) :
    cubeCurve x = {simplexVertex 0 0} :=
  eq_singleton_iff_unique_mem.2
    ⟨simplexVertex_zero_mem_cubeCurve x, fun _ _ ↦ Subsingleton.elim _ _⟩

/-! ### Comparability of the points of a curve -/

/-- If `(α, β)` and `(α', β')` in `[0, π/2]²` solve `sin α cos β = a cos α sin β` for the same
`a ≥ 0` and `α < α'`, then `β < β'` unless `β' = π / 2`. -/
private lemma lt_or_eq_pi_div_two_of_lt {a α β α' β' : ℝ} (ha : 0 ≤ a)
    (hα : α ∈ Icc 0 (π / 2)) (hβ : β ∈ Icc 0 (π / 2)) (hα' : α' ∈ Icc 0 (π / 2))
    (hβ' : β' ∈ Icc 0 (π / 2)) (h : sin α * cos β = a * cos α * sin β)
    (h' : sin α' * cos β' = a * cos α' * sin β') (hαα : α < α') : β < β' ∨ β' = π / 2 := by
  by_contra! hc
  have := pi_pos
  have hsα := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hα.1]) hα'.2 hαα
  have hcα := cos_le_cos_of_nonneg_of_le_pi hα.1 (by linarith [hα'.2]) hαα.le
  have hsβ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hβ'.1]) hβ.2 hc.1
  have hcβ := cos_le_cos_of_nonneg_of_le_pi hβ'.1 (by linarith [hβ.2]) hc.1
  have hcβ' : 0 < cos β' := cos_pos_of_mem_Ioo ⟨by linarith [hβ'.1], lt_of_le_of_ne hβ'.2 hc.2⟩
  have hsα0 := sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2])
  have hsβ'0 := sin_nonneg_of_nonneg_of_le_pi hβ'.1 (by linarith [hβ'.2])
  have hcα0 := cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], hα.2⟩
  -- The left side increases strictly from `(α, β)` to `(α', β')`, the right side decreases.
  have h3 : a * cos α' * sin β' ≤ a * cos α * sin β :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcα ha) hsβ hsβ'0 (mul_nonneg ha hcα0)
  nlinarith [mul_lt_mul_of_pos_right hsα hcβ', mul_le_mul_of_nonneg_left hcβ hsα0]

/-- If `(α, β)` and `(α', β')` in `[0, π/2]²` solve `sin α cos β = a cos α sin β` for the same
`a ≥ 0` and `β < β'`, then `α < α'` unless `α = 0`. -/
private lemma lt_or_eq_zero_of_lt {a α β α' β' : ℝ} (ha : 0 ≤ a)
    (hα : α ∈ Icc 0 (π / 2)) (hβ : β ∈ Icc 0 (π / 2)) (hα' : α' ∈ Icc 0 (π / 2))
    (hβ' : β' ∈ Icc 0 (π / 2)) (h : sin α * cos β = a * cos α * sin β)
    (h' : sin α' * cos β' = a * cos α' * sin β') (hββ : β < β') : α < α' ∨ α = 0 := by
  by_contra! hc
  have := pi_pos
  have hsα := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hα'.1]) hα.2 hc.1
  have hcα := cos_le_cos_of_nonneg_of_le_pi hα'.1 (by linarith [hα.2]) hc.1
  have hsβ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hβ.1]) hβ'.2 hββ.le
  have hcβ := cos_lt_cos_of_nonneg_of_le_pi_div_two hβ.1 hβ'.2 hββ
  have hsα0 : 0 < sin α := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hα.1 hc.2.symm)
    (by linarith [hα.2])
  have hsβ0 := sin_nonneg_of_nonneg_of_le_pi hβ.1 (by linarith [hβ.2])
  have hcβ'0 := cos_nonneg_of_mem_Icc ⟨by linarith [hβ'.1], hβ'.2⟩
  have hcα'0 := cos_nonneg_of_mem_Icc ⟨by linarith [hα'.1], hα'.2⟩
  -- The left side decreases strictly from `(α, β)` to `(α', β')`, the right side increases.
  have h3 : a * cos α * sin β ≤ a * cos α' * sin β' :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcα ha) hsβ hsβ0 (mul_nonneg ha hcα'0)
  nlinarith [mul_lt_mul_of_pos_left hcβ hsα0, mul_le_mul_of_nonneg_right hsα hcβ'0]

/-- Two points `y`, `y'` of the curve of `x ≥ 0`: if a coordinate of `y` is smaller than that of
`y'`, then `y ≤ y'`. -/
theorem le_of_mem_cubeCurve_of_apply_lt {x : Fin (n - 1) → ℝ} (hx : ∀ j, 0 ≤ x j)
    {y y' : Fin n → ℝ} (hy : y ∈ cubeCurve x) (hy' : y' ∈ cubeCurve x) {m : Fin n}
    (hm : y m < y' m) : y ≤ y' := by
  obtain ⟨hP, heq⟩ := hy
  obtain ⟨hP', heq'⟩ := hy'
  have hb := apply_mem_Icc_of_mem_orderPolytope hP
  have hb' := apply_mem_Icc_of_mem_orderPolytope hP'
  have hmono := monotone_of_mem_orderPolytope hP
  have hmono' := monotone_of_mem_orderPolytope hP'
  -- In terms of the angles `π * y k / 2 ∈ [0, π / 2]`.
  have mem : ∀ k, π * y k / 2 ∈ Icc 0 (π / 2) := fun k ↦
    ⟨by nlinarith [pi_pos, (hb k).1], by nlinarith [pi_pos, (hb k).2]⟩
  have mem' : ∀ k, π * y' k / 2 ∈ Icc 0 (π / 2) := fun k ↦
    ⟨by nlinarith [pi_pos, (hb' k).1], by nlinarith [pi_pos, (hb' k).2]⟩
  have hlt {s s' : ℝ} : π * s / 2 < π * s' / 2 ↔ s < s' :=
    ⟨fun h ↦ by nlinarith [pi_pos], fun h ↦ by nlinarith [pi_pos]⟩
  have heq1 {s : ℝ} (h : π * s / 2 = π / 2) : s = 1 := by nlinarith [pi_pos]
  have heq0 {s : ℝ} (h : π * s / 2 = 0) : s = 0 := by nlinarith [pi_pos]
  have up : ∀ d (h : m + d < n), y ⟨m + d, h⟩ < y' ⟨m + d, h⟩ ∨ y' ⟨m + d, h⟩ = 1 := by
    intro d
    induction d with
    | zero => exact fun _ ↦ Or.inl hm
    | succ d ih =>
      intro h
      rcases ih (by omega) with h1 | h1
      · exact (lt_or_eq_pi_div_two_of_lt (hx ⟨m + d, by omega⟩) (mem _) (mem _) (mem' _)
          (mem' _) (heq ⟨m + d, by omega⟩) (heq' ⟨m + d, by omega⟩) (hlt.2 h1)).imp hlt.1 heq1
      · exact Or.inr (le_antisymm (hb' _).2
          (h1 ▸ hmono' (show (⟨m + d, by omega⟩ : Fin n) ≤ ⟨m + (d + 1), h⟩ from
            Fin.mk_le_mk.2 (by omega))))
  have down : ∀ (d : ℕ) (_ : d ≤ (m : ℕ)), y ⟨m - d, by omega⟩ < y' ⟨m - d, by omega⟩ ∨
      y ⟨m - d, by omega⟩ = 0 := by
    intro d
    induction d with
    | zero => exact fun _ ↦ Or.inl hm
    | succ d ih =>
      intro h
      rcases ih (by omega) with h1 | h1
      · have e : m - d = m - (d + 1) + 1 := by omega
        have j := heq ⟨m - (d + 1), by omega⟩
        have j' := heq' ⟨m - (d + 1), by omega⟩
        simp only [← e] at j j'
        exact (lt_or_eq_zero_of_lt (hx ⟨m - (d + 1), by omega⟩) (mem _) (mem _) (mem' _)
          (mem' _) j j' (hlt.2 h1)).imp hlt.1 heq0
      · exact Or.inr (le_antisymm (h1 ▸ hmono (show (⟨m - (d + 1), by omega⟩ : Fin n) ≤
          ⟨m - d, by omega⟩ from Fin.mk_le_mk.2 (by omega))) (hb _).1)
  intro p
  rcases le_total (m : ℕ) p with hp | hp
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hp
    have hp' : p = ⟨m + d, by omega⟩ := Fin.ext hd
    rcases up d (by omega) with h1 | h1
    · exact hp' ▸ h1.le
    · exact hp' ▸ h1 ▸ (hb _).2
  · have hp' : p = ⟨m - ((m : ℕ) - p), by omega⟩ := Fin.ext (by simp only; omega)
    rcases down ((m : ℕ) - p) (by omega) with h1 | h1
    · exact hp' ▸ h1.le
    · exact hp' ▸ h1 ▸ (hb' _).1

/-- Any two points of the curve of `x ≥ 0` are comparable coordinatewise. -/
theorem le_total_of_mem_cubeCurve {x : Fin (n - 1) → ℝ} (hx : ∀ j, 0 ≤ x j)
    {y y' : Fin n → ℝ} (hy : y ∈ cubeCurve x) (hy' : y' ∈ cubeCurve x) : y ≤ y' ∨ y' ≤ y := by
  by_cases h : ∃ m, y m < y' m
  · obtain ⟨m, hm⟩ := h
    exact Or.inl (le_of_mem_cubeCurve_of_apply_lt hx hy hy' hm)
  · push Not at h
    exact Or.inr h

/-- On the curve of `x ≥ 0`, a point is determined by the sum of its coordinates. -/
theorem injOn_sum_cubeCurve {x : Fin (n - 1) → ℝ} (hx : ∀ j, 0 ≤ x j) :
    InjOn (fun y : Fin n → ℝ ↦ ∑ i, y i) (cubeCurve x) := by
  intro y hy y' hy' h
  rcases le_total_of_mem_cubeCurve hx hy hy' with hle | hle
  · exact funext ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 h · (Finset.mem_univ _))
  · exact (funext ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 h.symm ·
      (Finset.mem_univ _))).symm

/-! ### Existence of a point with a given coordinate sum -/

/-- For `q > 0`, the angle of the vector `(cos t, q sin t)`, which satisfies
`tan (cubeCurveAngle q t) = q * tan t`. -/
private noncomputable def cubeCurveAngle (q t : ℝ) : ℝ :=
  arccos (cos t / √(cos t ^ 2 + (q * sin t) ^ 2))

private lemma cubeCurveAngle_norm_pos {q : ℝ} (hq : 0 < q) (t : ℝ) :
    0 < √(cos t ^ 2 + (q * sin t) ^ 2) := by
  apply sqrt_pos.2
  by_contra! h
  have h2 : q * sin t = 0 := by nlinarith [sq_nonneg (cos t), sq_nonneg (q * sin t)]
  have h3 : sin t = 0 := (mul_eq_zero.1 h2).resolve_left hq.ne'
  nlinarith [sin_sq_add_cos_sq t]

private lemma cubeCurveAngle_arg_mem {q t : ℝ} (hq : 0 < q) (ht : t ∈ Icc 0 (π / 2)) :
    cos t / √(cos t ^ 2 + (q * sin t) ^ 2) ∈ Icc 0 1 := by
  have hN := cubeCurveAngle_norm_pos hq t
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, ht.1], ht.2⟩
  refine ⟨div_nonneg hc hN.le, (div_le_one hN).2 ?_⟩
  exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (q * sin t)])

private lemma cos_cubeCurveAngle {q t : ℝ} (hq : 0 < q) (ht : t ∈ Icc 0 (π / 2)) :
    cos (cubeCurveAngle q t) = cos t / √(cos t ^ 2 + (q * sin t) ^ 2) := by
  have h := cubeCurveAngle_arg_mem hq ht
  exact cos_arccos (by linarith [h.1]) h.2

private lemma sin_cubeCurveAngle {q t : ℝ} (hq : 0 < q) (ht : t ∈ Icc 0 (π / 2)) :
    sin (cubeCurveAngle q t) = q * sin t / √(cos t ^ 2 + (q * sin t) ^ 2) := by
  have hN := cubeCurveAngle_norm_pos hq t
  have hD := (sqrt_pos.1 hN).ne'
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [pi_pos, ht.2])
  rw [cubeCurveAngle, sin_arccos, div_pow, sq_sqrt (by positivity),
    show 1 - cos t ^ 2 / (cos t ^ 2 + (q * sin t) ^ 2) =
      (q * sin t) ^ 2 / (cos t ^ 2 + (q * sin t) ^ 2) by
        rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]; ring,
    sqrt_div' _ (by positivity), sqrt_sq (by positivity)]

private lemma cubeCurveAngle_mem {q t : ℝ} (hq : 0 < q) (ht : t ∈ Icc 0 (π / 2)) :
    cubeCurveAngle q t ∈ Icc 0 (π / 2) :=
  ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (cubeCurveAngle_arg_mem hq ht).1⟩

private lemma cubeCurveAngle_le {q q' t : ℝ} (hq : 0 < q) (hqq : q ≤ q')
    (ht : t ∈ Icc 0 (π / 2)) : cubeCurveAngle q t ≤ cubeCurveAngle q' t := by
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, ht.1], ht.2⟩
  refine arccos_le_arccos (div_le_div_of_nonneg_left hc (cubeCurveAngle_norm_pos hq t) ?_)
  refine sqrt_le_sqrt (add_le_add_right ?_ _)
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hqq 2) (sq_nonneg _)

private lemma continuous_cubeCurveAngle {q : ℝ} (hq : 0 < q) : Continuous (cubeCurveAngle q) :=
  continuous_arccos.comp ((continuous_cos.div (by fun_prop))
    fun t ↦ (cubeCurveAngle_norm_pos hq t).ne')

private lemma cubeCurveAngle_zero (q : ℝ) : cubeCurveAngle q 0 = 0 := by
  simp [cubeCurveAngle]

private lemma cubeCurveAngle_pi_div_two (q : ℝ) :
    cubeCurveAngle q (π / 2) = π / 2 := by
  simp [cubeCurveAngle]

/-- The product of the `x i` over `i ≥ k`. -/
private noncomputable def tailProd (x : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ k ≤ (i : ℕ)), x i

private lemma tailProd_pos {x : Fin (n - 1) → ℝ} (hx : ∀ j, 0 < x j) (k : ℕ) :
    0 < tailProd x k :=
  Finset.prod_pos fun i _ ↦ hx i

private lemma tailProd_eq_mul (x : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    tailProd x j = x j * tailProd x (j + 1) := by
  rw [tailProd, tailProd, ← Finset.prod_insert (s := Finset.univ.filter _) (by simp)]
  congr 1
  ext i
  simp [Fin.ext_iff]
  omega

private lemma tailProd_le {x : Fin (n - 1) → ℝ} (hx : ∀ j, x j ∈ Ioc 0 1) {k l : ℕ}
    (hkl : k ≤ l) : tailProd x k ≤ tailProd x l :=
  Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.monotone_filter_right _ fun _ _ ↦ hkl.trans)
    (fun i _ ↦ (hx i).1.le) fun i _ _ ↦ (hx i).2

/-- For `x` with coordinates in `(0, 1]`, the point of the curve of `x` with last angle `t`. -/
private noncomputable def cubeCurvePath (x : Fin (n - 1) → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun k ↦ 2 / π * cubeCurveAngle (tailProd x k) t

private lemma pi_mul_cubeCurvePath (x : Fin (n - 1) → ℝ) (t : ℝ) (k : Fin n) :
    π * cubeCurvePath x t k / 2 = cubeCurveAngle (tailProd x k) t := by
  rw [cubeCurvePath]; field_simp

private lemma cubeCurvePath_mem {x : Fin (n - 1) → ℝ} (hx : ∀ j, x j ∈ Ioc 0 1) {t : ℝ}
    (ht : t ∈ Icc 0 (π / 2)) : cubeCurvePath x t ∈ cubeCurve x := by
  have hq := tailProd_pos fun j ↦ (hx j).1
  refine ⟨mem_orderPolytope.2 ⟨fun k ↦ ⟨?_, ?_⟩, fun k l hkl ↦ ?_⟩, fun j ↦ ?_⟩
  · exact mul_nonneg (by positivity) (cubeCurveAngle_mem (hq _) ht).1
  · rw [cubeCurvePath, div_mul_eq_mul_div, div_le_one pi_pos]
    linarith [(cubeCurveAngle_mem (hq k) ht).2]
  · exact mul_le_mul_of_nonneg_left (cubeCurveAngle_le (hq _) (tailProd_le hx hkl) ht)
      (by positivity)
  · simp only [pi_mul_cubeCurvePath, sin_cubeCurveAngle (hq _) ht, cos_cubeCurveAngle (hq _) ht]
    rw [tailProd_eq_mul x j]
    ring

private lemma exists_mem_cubeCurve_sum_eq_of_pos {x : Fin (n - 1) → ℝ} (hx : ∀ j, x j ∈ Ioc 0 1)
    {c : ℝ} (hc : c ∈ Icc 0 (n : ℝ)) : ∃ y ∈ cubeCurve x, ∑ i, y i = c := by
  have hq := tailProd_pos fun j ↦ (hx j).1
  have hcont : Continuous fun t ↦ ∑ i, cubeCurvePath x t i :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_cubeCurveAngle (hq i))
  obtain ⟨t, ht, hsum⟩ := intermediate_value_Icc (by positivity) hcont.continuousOn
    (show c ∈ Icc (∑ i, cubeCurvePath x 0 i) (∑ i, cubeCurvePath x (π / 2) i) by
      simpa [cubeCurvePath, cubeCurveAngle_zero, cubeCurveAngle_pi_div_two,
        pi_ne_zero] using hc)
  exact ⟨_, cubeCurvePath_mem hx ht, hsum⟩

/-- For `x` in the cube and `0 ≤ c ≤ n`, the curve of `x` has a point whose coordinates sum to
`c`. -/
theorem exists_mem_cubeCurve_sum_eq {x : Fin (n - 1) → ℝ} (hx : ∀ j, x j ∈ Icc 0 1) {c : ℝ}
    (hc : c ∈ Icc 0 (n : ℝ)) : ∃ y ∈ cubeCurve x, ∑ i, y i = c := by
  -- Replace `x` by `max x ε`, which has positive coordinates, and let `ε` tend to `0`.
  let K : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ cubeCurve (fun j ↦ max (x j) p.1) ∧ ∑ i, p.2 i = c}
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_orderPolytope).of_isClosed_subset ?_
      fun p hp ↦ ⟨hp.1, hp.2.1.1⟩
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_setOfPred_mem_cubeCurve.preimage
        (by fun_prop : Continuous fun p : ℝ × (Fin n → ℝ) ↦ (fun j ↦ max (x j) p.1, p.2))).inter
        (isClosed_eq (by fun_prop) continuous_const))
  have hsub : Ioc (0 : ℝ) 1 ⊆ Prod.fst '' K := fun ε hε ↦ by
    obtain ⟨y, hy, hsum⟩ := exists_mem_cubeCurve_sum_eq_of_pos
      (fun j ↦ ⟨lt_max_of_lt_right hε.1, max_le (hx j).2 hε.2⟩) hc
    exact ⟨(ε, y), ⟨Ioc_subset_Icc_self hε, hy, hsum⟩, rfl⟩
  obtain ⟨⟨ε, y⟩, ⟨-, hy, hsum⟩, rfl⟩ :=
    (hK.image continuous_fst).isClosed.closure_subset_iff.2 hsub
      (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  refine ⟨y, ?_, hsum⟩
  simpa only [max_eq_left (hx _).1] using hy

/-- For `x` in the cube and `0 ≤ c ≤ n`, the curve of `x` has exactly one point whose
coordinates sum to `c`. -/
theorem existsUnique_mem_cubeCurve_sum_eq {x : Fin (n - 1) → ℝ} (hx : ∀ j, x j ∈ Icc 0 1)
    {c : ℝ} (hc : c ∈ Icc 0 (n : ℝ)) : ∃! y, y ∈ cubeCurve x ∧ ∑ i, y i = c := by
  obtain ⟨y, hy, hsum⟩ := exists_mem_cubeCurve_sum_eq hx hc
  exact ⟨y, ⟨hy, hsum⟩, fun y' hy' ↦
    injOn_sum_cubeCurve (fun j ↦ (hx j).1) hy'.1 hy (hy'.2.trans hsum.symm)⟩

/-- The point of the curve of `x` whose coordinates sum to `c`, chosen by `Classical.epsilon`, and
unspecified when there is none. For `x` in the cube and `0 ≤ c ≤ n` it exists and is unique
(`existsUnique_mem_cubeCurve_sum_eq`). -/
noncomputable def cubeCurvePoint (x : Fin (n - 1) → ℝ) (c : ℝ) : Fin n → ℝ :=
  Classical.epsilon fun y ↦ y ∈ cubeCurve x ∧ ∑ i, y i = c

theorem cubeCurvePoint_def (x : Fin (n - 1) → ℝ) (c : ℝ) :
    cubeCurvePoint x c = Classical.epsilon fun y ↦ y ∈ cubeCurve x ∧ ∑ i, y i = c :=
  (rfl)

private lemma cubeCurvePoint_spec {x : Fin (n - 1) → ℝ} {c : ℝ}
    (h : ∃ y ∈ cubeCurve x, ∑ i, y i = c) :
    cubeCurvePoint x c ∈ cubeCurve x ∧ ∑ i, cubeCurvePoint x c i = c := by
  obtain ⟨y, hy⟩ := h
  rw [cubeCurvePoint_def]
  exact Classical.epsilon_spec (p := fun y ↦ y ∈ cubeCurve x ∧ ∑ i, y i = c) ⟨y, hy⟩

/-- For `x` in the cube and `0 ≤ c ≤ n`, `cubeCurvePoint x c` lies on the curve of `x`. -/
theorem cubeCurvePoint_mem {x : Fin (n - 1) → ℝ} (hx : ∀ j, x j ∈ Icc 0 1) {c : ℝ}
    (hc : c ∈ Icc 0 (n : ℝ)) : cubeCurvePoint x c ∈ cubeCurve x :=
  (cubeCurvePoint_spec (exists_mem_cubeCurve_sum_eq hx hc)).1

/-- For `x` in the cube and `0 ≤ c ≤ n`, the coordinates of `cubeCurvePoint x c` sum to `c`. -/
theorem sum_cubeCurvePoint {x : Fin (n - 1) → ℝ} (hx : ∀ j, x j ∈ Icc 0 1) {c : ℝ}
    (hc : c ∈ Icc 0 (n : ℝ)) : ∑ i, cubeCurvePoint x c i = c :=
  (cubeCurvePoint_spec (exists_mem_cubeCurve_sum_eq hx hc)).2

/-- Every point `y` of the curve of `x ≥ 0` is the point of the curve whose coordinates sum to
`∑ i, y i`. -/
theorem cubeCurvePoint_sum {x : Fin (n - 1) → ℝ} (hx : ∀ j, 0 ≤ x j) {y : Fin n → ℝ}
    (hy : y ∈ cubeCurve x) : cubeCurvePoint x (∑ i, y i) = y :=
  have h := cubeCurvePoint_spec ⟨y, hy, rfl⟩
  injOn_sum_cubeCurve hx h.1 hy h.2

/-- A point `y` of the curve of `x ≥ 0` whose coordinates sum to `c` is `cubeCurvePoint x c`. -/
theorem eq_cubeCurvePoint {x : Fin (n - 1) → ℝ} (hx : ∀ j, 0 ≤ x j) {y : Fin n → ℝ}
    (hy : y ∈ cubeCurve x) {c : ℝ} (hc : ∑ i, y i = c) : y = cubeCurvePoint x c :=
  hc ▸ (cubeCurvePoint_sum hx hy).symm

/-- For `n = 1` the curve is the segment, and its point with coordinate sum `c ∈ [0, 1]` is the
point with coordinate `c`. -/
theorem cubeCurvePoint_one (x : Fin (1 - 1) → ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    cubeCurvePoint x c = fun _ ↦ c := by
  have hmem : (fun _ ↦ c : Fin 1 → ℝ) ∈ cubeCurve x := by
    rw [cubeCurve_of_le_one le_rfl]
    exact const_mem_orderPolytope hc
  have hx : ∀ j, 0 ≤ x j := fun j ↦ j.elim0
  simpa using cubeCurvePoint_sum hx hmem

/-! ### Continuity of the point with a given coordinate sum -/

/-- The point of the curve of `x` whose coordinates sum to `c` depends continuously on `(x, c)`
in the cube `[0, 1]^(n - 1)` times `[0, n]`. -/
theorem continuousOn_cubeCurvePoint :
    ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℝ ↦ cubeCurvePoint p.1 p.2)
      ({x | ∀ j, x j ∈ Icc 0 1} ×ˢ Icc 0 (n : ℝ)) := by
  -- The closed set of `((x, c), y)` with `y` on the curve of `x` and coordinate sum `c`.
  set C := {q : ((Fin (n - 1) → ℝ) × ℝ) × (Fin n → ℝ) | q.2 ∈ cubeCurve q.1.1 ∧
    ∑ i, q.2 i = q.1.2}
  have hC : IsClosed C :=
    (isClosed_setOfPred_mem_cubeCurve.preimage
      (f := fun q : ((Fin (n - 1) → ℝ) × ℝ) × (Fin n → ℝ) ↦ (q.1.1, q.2)) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  refine TauCeti.continuousOn_of_closure_graphOn_inter_subset ?_ isCompact_orderPolytope
    fun p hp ↦ cubeCurve_subset_orderPolytope _ (cubeCurvePoint_mem hp.1 hp.2)
  -- The graph lies in `C`, hence so does its closure; on the domain, `C` lies in the graph.
  have hsub : closure (Set.graphOn (fun p : (Fin (n - 1) → ℝ) × ℝ ↦ cubeCurvePoint p.1 p.2)
      ({x | ∀ j, x j ∈ Icc 0 1} ×ˢ Icc 0 (n : ℝ))) ⊆ C := by
    refine closure_minimal ?_ hC
    intro q hq
    obtain ⟨⟨hx, hc⟩, h⟩ := mem_graphOn.1 hq
    rw [mem_ofPred_eq, ← h]
    exact ⟨cubeCurvePoint_mem hx hc, sum_cubeCurvePoint hx hc⟩
  rintro ⟨⟨x, c⟩, y⟩ ⟨hq, ⟨hx, hc⟩, -⟩
  obtain ⟨hy, hsum⟩ := hsub hq
  exact mem_graphOn.2 ⟨⟨hx, hc⟩, (eq_cubeCurvePoint (fun j ↦ (hx j).1) hy hsum).symm⟩

/-! ### The curve as a nonempty compact set, and its continuity -/

/-- For `x` in the cube, the curve of `x` is the image of `[0, n]` under `cubeCurvePoint x`. -/
theorem cubeCurve_eq_image {x : Fin (n - 1) → ℝ} (hx : ∀ j, x j ∈ Icc 0 1) :
    cubeCurve x = cubeCurvePoint x '' Icc 0 (n : ℝ) := by
  refine Subset.antisymm (fun y hy ↦ ⟨∑ i, y i, ?_, cubeCurvePoint_sum (fun j ↦ (hx j).1) hy⟩) ?_
  · -- The coordinates of a point of the simplex lie in `[0, 1]`.
    have hb := apply_mem_Icc_of_mem_orderPolytope (cubeCurve_subset_orderPolytope x hy)
    refine ⟨Finset.sum_nonneg fun i _ ↦ (hb i).1, ?_⟩
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hb i).2
  · rintro _ ⟨c, hc, rfl⟩
    exact cubeCurvePoint_mem hx hc

/-- The curve of `x` as a nonempty compact subset of `Fin n → ℝ`. -/
noncomputable def cubeCurveNonemptyCompacts (x : Fin (n - 1) → ℝ) :
    TopologicalSpace.NonemptyCompacts (Fin n → ℝ) where
  carrier := cubeCurve x
  isCompact' := isCompact_cubeCurve x
  nonempty' := cubeCurve_nonempty x

@[simp]
theorem coe_cubeCurveNonemptyCompacts (x : Fin (n - 1) → ℝ) :
    (cubeCurveNonemptyCompacts x : Set (Fin n → ℝ)) = cubeCurve x :=
  (rfl)

@[simp]
theorem mem_cubeCurveNonemptyCompacts {x : Fin (n - 1) → ℝ} {y : Fin n → ℝ} :
    y ∈ cubeCurveNonemptyCompacts x ↔ y ∈ cubeCurve x :=
  (Iff.rfl)

/-- The curve of `x`, as a nonempty compact set with the Hausdorff distance, depends
continuously on `x` in the cube `[0, 1]^(n - 1)`. -/
theorem continuousOn_cubeCurveNonemptyCompacts :
    ContinuousOn (cubeCurveNonemptyCompacts (n := n)) {x | ∀ j, x j ∈ Icc 0 1} :=
  TopologicalSpace.NonemptyCompacts.continuousOn_of_coe_eq_image isCompact_Icc
    continuousOn_cubeCurvePoint fun _ hx ↦ cubeCurve_eq_image hx

end Floer

end SymplecticGeometry

end
