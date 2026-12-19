/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.BrokenFlowLine.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.CubeCurve

/-!
# Broken flow lines on a simplex form a cube

The broken flow lines `Floer.BrokenSimplexFlowLine n` on the simplex `orderPolytope (Fin n)` are
in bijection with the cube `[0, 1]ⁿ⁻¹` by `Floer.brokenSimplexFlowLineEquivCube n`, and carry the
topology induced by their images in `TopologicalSpace.NonemptyCompacts (Fin n → ℝ)`. This file
shows that the bijection is a homeomorphism, `Floer.brokenSimplexFlowLineHomeomorphCube n`.

The image of a broken flow line is the curve `Floer.cubeCurve x` of its cube coordinates `x`
(`Floer.BrokenSimplexFlowLine.coe_toNonemptyCompacts_eq_cubeCurve`). Each level lies on that
curve (`Floer.SimplexFlowLine.apply_mem_cubeCurve`): where both coordinates `j` and `j + 1` move,
the equation of the curve is the relation between `tan (π y_j / 2)`, `tan (π y_(j+1) / 2)` and
the ratio, and elsewhere one of the two sides vanishes, as a coordinate is `0` or `1`, or `x` is
`0` at a place where the line breaks. Conversely, the image is connected, as each level meets the
next at a vertex (`Floer.SimplexFlowLineClass.IsChainFrom.isConnected`), and contains the vertices
`0` and `n`, so its coordinate sums fill `[0, n]`; since a point of the curve is determined by its
coordinate sum (`Floer.injOn_sum_cubeCurve`), the image is the whole curve.

The curve depends continuously on `x` (`Floer.continuousOn_cubeCurveNonemptyCompacts`), so the
inverse of the bijection is continuous, and as the cube is compact and broken flow lines form a
Hausdorff space, it is a homeomorphism (`Continuous.homeoOfEquivCompactToT2`).

## Main results

* `Floer.BrokenSimplexFlowLine.coe_toNonemptyCompacts_eq_cubeCurve`: the image of a broken flow
  line is the curve of its cube coordinates.
* `Floer.brokenSimplexFlowLineHomeomorphCube n`: the homeomorphism of
  `Floer.BrokenSimplexFlowLine n` with `Fin (n - 1) → unitInterval`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.1.4
-/

public section

open Set

namespace SymplecticGeometry

namespace Floer

variable {n : ℕ}

namespace SimplexFlowLine

open Real

/-- A flow line lies on the curve of `x` when its ratios are the values of `x` at the places
strictly between the coordinates that move along it, and `x` is `0` at the places just below its
two end vertices, other than the vertices `n` and `0`. -/
theorem apply_mem_cubeCurve (ℓ : SimplexFlowLine n) {x : Fin (n - 1) → ℝ}
    (hs : ℓ.startVertex = Fin.last n ∨
      ∀ j : Fin (n - 1), (j : ℕ) + ℓ.startVertex + 1 = n → x j = 0)
    (he : ℓ.endVertex = 0 ∨ ∀ j : Fin (n - 1), (j : ℕ) + ℓ.endVertex + 1 = n → x j = 0)
    (hr : ∀ j : Fin (n - 1), n ≤ (ℓ.startVertex : ℕ) + j → (j : ℕ) + 2 + ℓ.endVertex ≤ n →
      ℓ.ratio j = x j) (s : ℝ) : ℓ s ∈ cubeCurve x := by
  refine mem_cubeCurve_iff.2 ⟨ℓ.apply_mem_orderPolytope s, fun j ↦ ?_⟩
  have hb := TauCeti.mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope s)
  have hpos (k : Fin n) := ℓ.apply_pos_iff_le_startVertex_add s k
  have hone (k : Fin n) := ℓ.apply_eq_one_iff_le_endVertex_add s k
  have hj := j.isLt
  -- a coordinate that is `0` along the line, and one that is `1`
  have zero (k : Fin n) (hk : ¬n ≤ (ℓ.startVertex : ℕ) + k) : sin (π * ℓ s k / 2) = 0 := by
    rw [le_antisymm (not_lt.1 (mt (hpos k).1 hk)) (hb.1 k).1, mul_zero, zero_div, sin_zero]
  have one (k : Fin n) (hk : n ≤ (ℓ.endVertex : ℕ) + k) : cos (π * ℓ s k / 2) = 0 := by
    rw [(hone k).2 hk, mul_one, cos_pi_div_two]
  by_cases h0 : n ≤ (ℓ.startVertex : ℕ) + j
  · by_cases h1 : (j : ℕ) + 2 + ℓ.endVertex ≤ n
    · -- both coordinates move: the equation is that of the ratio
      rw [← hr j h0 h1, ℓ.ratio_eq s j]
      have p1 : ℓ s ⟨j + 1, by omega⟩ ≠ 1 := mt (hone _).1 (by simp only; omega)
      have p1' : ℓ s ⟨j, by omega⟩ ≠ 1 := mt (hone _).1 (by simp only; omega)
      have cA := cos_pos_of_mem_Ioo (ℓ.pi_mul_apply_div_two_mem_Ioo p1')
      have cB := cos_pos_of_mem_Ioo (ℓ.pi_mul_apply_div_two_mem_Ioo p1)
      have tB := ℓ.tan_pi_mul_apply_div_two_pos ((hpos _).2 (by simp only; omega)) p1
      rw [tan_eq_sin_div_cos] at tB
      have sB := (div_pos_iff_of_pos_right cB).1 tB
      rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
      field_simp
    · rcases he with he | he
      · rw [he, Fin.val_zero] at h1
        omega
      by_cases hj1 : (j : ℕ) + ℓ.endVertex + 1 = n
      · rw [he j hj1, one ⟨j + 1, by omega⟩ (by simp only; omega)]
        ring
      · rw [one ⟨j + 1, by omega⟩ (by simp only; omega), one ⟨j, by omega⟩ (by simp only; omega)]
        ring
  · rcases hs with hs | hs
    · rw [hs, Fin.val_last] at h0
      omega
    by_cases hj1 : (j : ℕ) + ℓ.startVertex + 1 = n
    · rw [hs j hj1, zero ⟨j, by omega⟩ h0]
      ring
    · rw [zero ⟨j, by omega⟩ h0, zero ⟨j + 1, by omega⟩ (by simp only; omega)]
      ring

end SimplexFlowLine

namespace SimplexFlowLineClass

theorem isConnected_closedRange (c : SimplexFlowLineClass n) : IsConnected c.closedRange :=
  c.ind fun ℓ h ↦ (closedRange_mk ℓ h).symm ▸ (isConnected_range ℓ.continuous).closure

/-- The closed ranges of the classes of a chain from `a`, together with the vertices `a` and `0`,
form a connected set: each class meets the next at a vertex. -/
theorem IsChainFrom.isConnected {a : Fin (n + 1)} {l : List (SimplexFlowLineClass n)}
    (h : IsChainFrom a l) :
    IsConnected (insert (simplexVertex n a) (insert (simplexVertex n 0)
      (⋃ c ∈ l, c.closedRange))) := by
  induction l generalizing a with
  | nil =>
    rw [isChainFrom_nil.1 h]
    simpa using isConnected_singleton
  | cons c l ih =>
    obtain ⟨rfl, hl⟩ := isChainFrom_cons.1 h
    have hs := c.simplexVertex_startVertex_mem_closedRange
    have he := c.simplexVertex_endVertex_mem_closedRange
    convert c.isConnected_closedRange.union ⟨_, he, mem_insert _ _⟩ (ih hl) using 1
    ext y
    simp only [mem_insert_iff, mem_union, List.mem_cons, iUnion_iUnion_eq_or_left]
    constructor
    · rintro (rfl | h | h | h)
      exacts [Or.inl hs, Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inr (Or.inr h))]
    · rintro (h | rfl | h | h)
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inl he)), Or.inr (Or.inl h),
        Or.inr (Or.inr (Or.inr h))]

end SimplexFlowLineClass

namespace BrokenSimplexFlowLine

open SimplexFlowLineClass TopologicalSpace

theorem isConnected_toNonemptyCompacts (γ : BrokenSimplexFlowLine n) :
    IsConnected (γ.toNonemptyCompacts : Set (Fin n → ℝ)) := by
  rw [coe_toNonemptyCompacts]
  exact γ.isChainFrom_levels.isConnected

/-- The closed range of a level of a broken flow line lies on the curve of its cube
coordinates. -/
theorem closedRange_subset_cubeCurve (γ : BrokenSimplexFlowLine n)
    {c : SimplexFlowLineClass n} (hc : c ∈ γ.levels) :
    c.closedRange ⊆ cubeCurve fun j ↦ (brokenSimplexFlowLineEquivCube n γ j : ℝ) := by
  obtain ⟨ℓ, hℓ, rfl⟩ := c.exists_mk_eq
  obtain ⟨hs, he, hr⟩ := (γ.mem_levels_iff _).1 hc
  simp only [startVertex_mk, endVertex_mk, ratio_mk] at hs he hr
  rw [closedRange_mk]
  refine closure_minimal (range_subset_iff.2 fun s ↦ ?_) (isClosed_cubeCurve _)
  simp only [coe_brokenSimplexFlowLineEquivCube_apply]
  exact ℓ.apply_mem_cubeCurve hs he hr s

/-- The image of a broken flow line is the curve of its cube coordinates. -/
theorem coe_toNonemptyCompacts_eq_cubeCurve (γ : BrokenSimplexFlowLine n) :
    (γ.toNonemptyCompacts : Set (Fin n → ℝ)) =
      cubeCurve fun j ↦ (brokenSimplexFlowLineEquivCube n γ j : ℝ) := by
  set x : Fin (n - 1) → ℝ := fun j ↦ (brokenSimplexFlowLineEquivCube n γ j : ℝ)
  have hsub : (γ.toNonemptyCompacts : Set (Fin n → ℝ)) ⊆ cubeCurve x := by
    rw [coe_toNonemptyCompacts]
    refine insert_subset (simplexVertex_last_mem_cubeCurve x)
      (insert_subset (simplexVertex_zero_mem_cubeCurve x) (iUnion₂_subset fun c hc ↦ ?_))
    exact γ.closedRange_subset_cubeCurve hc
  refine hsub.antisymm fun y hy ↦ ?_
  -- the coordinate sums of the image form an interval containing `0` and `n`
  have hconn := γ.isConnected_toNonemptyCompacts.image (fun z : Fin n → ℝ ↦ ∑ i, z i)
    (by fun_prop)
  have h0 : (0 : ℝ) ∈ (fun z : Fin n → ℝ ↦ ∑ i, z i) '' γ.toNonemptyCompacts :=
    ⟨simplexVertex n 0, (γ.mem_toNonemptyCompacts_iff _).2 (Or.inr (Or.inl rfl)),
      by simp [simplexVertex_zero]⟩
  have hn : (n : ℝ) ∈ (fun z : Fin n → ℝ ↦ ∑ i, z i) '' γ.toNonemptyCompacts :=
    ⟨simplexVertex n (Fin.last n), (γ.mem_toNonemptyCompacts_iff _).2 (Or.inl rfl),
      by simp [simplexVertex_last]⟩
  have hb := (TauCeti.mem_orderPolytope.1 (cubeCurve_subset_orderPolytope x hy)).1
  obtain ⟨z, hz, hsum⟩ := hconn.isPreconnected.Icc_subset h0 hn
    ⟨Finset.sum_nonneg fun i _ ↦ (hb i).1,
      by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hb i).2⟩
  rwa [← injOn_sum_cubeCurve (fun j ↦ (brokenSimplexFlowLineEquivCube n γ j).property.1)
    (hsub hz) hy hsum]

/-- The image of a broken flow line is the curve of its cube coordinates, as nonempty compact
sets. -/
theorem toNonemptyCompacts_eq_cubeCurveNonemptyCompacts (γ : BrokenSimplexFlowLine n) :
    γ.toNonemptyCompacts =
      cubeCurveNonemptyCompacts fun j ↦ (brokenSimplexFlowLineEquivCube n γ j : ℝ) :=
  NonemptyCompacts.ext (by rw [coe_cubeCurveNonemptyCompacts, coe_toNonemptyCompacts_eq_cubeCurve])

/-- The image of the broken flow line with cube coordinates `x` is the curve of `x`. -/
theorem toNonemptyCompacts_brokenSimplexFlowLineEquivCube_symm (x : Fin (n - 1) → unitInterval) :
    ((brokenSimplexFlowLineEquivCube n).symm x).toNonemptyCompacts =
      cubeCurveNonemptyCompacts fun j ↦ (x j : ℝ) := by
  rw [toNonemptyCompacts_eq_cubeCurveNonemptyCompacts, Equiv.apply_symm_apply]

end BrokenSimplexFlowLine

open BrokenSimplexFlowLine in
/-- The broken flow line with given cube coordinates depends continuously on them. -/
theorem continuous_brokenSimplexFlowLineEquivCube_symm :
    Continuous (brokenSimplexFlowLineEquivCube n).symm := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, toNonemptyCompacts_brokenSimplexFlowLineEquivCube_symm]
  exact continuousOn_cubeCurveNonemptyCompacts.comp_continuous (by fun_prop)
    fun x j ↦ (x j).property

/-- The **broken flow lines** on the simplex from the vertex `n` to the vertex `0` form a space
homeomorphic to the cube `[0, 1]ⁿ⁻¹`, by `brokenSimplexFlowLineEquivCube n`: a broken flow line
goes to the ratios of its levels, and its coordinate at the place `j`, between the coordinates
`j` and `j + 1` of the simplex, is `0` exactly when it breaks at the vertex `n - 1 - j`. For
`n = 0` both spaces are points. The inverse of the bijection is continuous, and a continuous
bijection from a compact space to a Hausdorff space is a homeomorphism.

[Pardon2016] has the same cube with the coordinate `1` at a break; the two differ by `t ↦ 1 - t`
in each coordinate.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the part that
says that the broken flow lines on a simplex up to translation form a cube. -/
noncomputable def brokenSimplexFlowLineHomeomorphCube (n : ℕ) :
    BrokenSimplexFlowLine n ≃ₜ (Fin (n - 1) → unitInterval) :=
  (continuous_brokenSimplexFlowLineEquivCube_symm.homeoOfEquivCompactToT2).symm

@[simp]
theorem toEquiv_brokenSimplexFlowLineHomeomorphCube (n : ℕ) :
    (brokenSimplexFlowLineHomeomorphCube n).toEquiv = brokenSimplexFlowLineEquivCube n :=
  (rfl)

@[simp]
theorem coe_brokenSimplexFlowLineHomeomorphCube (n : ℕ) :
    ⇑(brokenSimplexFlowLineHomeomorphCube n) = brokenSimplexFlowLineEquivCube n :=
  (rfl)

@[simp]
theorem coe_brokenSimplexFlowLineHomeomorphCube_symm (n : ℕ) :
    ⇑(brokenSimplexFlowLineHomeomorphCube n).symm = (brokenSimplexFlowLineEquivCube n).symm :=
  (rfl)

end Floer

end SymplecticGeometry

end
