/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The surrounding family relabelled by `u = ℓ * |ℓ|`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), which the book does not
have. The family `χ` of `exists_convexShapeFamily_surround` (`Surround/SurroundFamily.lean`) has
the standard leaf `√(64 r ² + ℓ |ℓ|)` at the label `ℓ`. Before it is smoothed, it is relabelled
by `u = ℓ * |ℓ|`, so that the standard leaf of label `u` is `√(64 r ² + u)`: the relabelled
family is `u ↦ χ (signedSqrt u)`, where `signedSqrt` inverts `ℓ ↦ ℓ * |ℓ|`. This file says what
the relabelled family keeps of the clauses of `exists_convexShapeFamily_surround`. The lemmas
take a general family `χ`, with as hypotheses those clauses that each of them uses.

## The inverse of `ℓ ↦ ℓ * |ℓ|`

* `SymplecticGeometry.signedSqrt`: `u ↦ √u - √(-u)`, that is `√u` for `u ≥ 0` and `-√(-u)` for
  `u ≤ 0`, as `√·` vanishes on `(-∞, 0]`.
* `SymplecticGeometry.signedSqrt_mul_abs`, `SymplecticGeometry.signedSqrt_mul_abs_signedSqrt`:
  it is a two-sided inverse of `ℓ ↦ ℓ * |ℓ|`.
* `SymplecticGeometry.continuous_signedSqrt`, `SymplecticGeometry.strictMono_signedSqrt`: it is
  continuous and strictly increasing.
* `SymplecticGeometry.contDiffAt_signedSqrt`, `SymplecticGeometry.hasDerivAt_signedSqrt`: away
  from `0` it is smooth, with derivative `1 / (2 √|u|)`, which is positive
  (`SymplecticGeometry.deriv_signedSqrt_pos`).
* `SymplecticGeometry.signedSqrt_mem_Icc`: it maps `[a |a|, b |b|]` into `[a, b]`.

## The relabelled family

* `SymplecticGeometry.signedSqrt_mem_Icc_neg_eight_mul`: for `0 ≤ δ`, `signedSqrt` maps
  `[-64 δ ², 1]` into `[-8 δ, 1]`, so that every clause of `exists_convexShapeFamily_surround`
  that holds for each `ℓ ∈ [-8 δ, 1]` (smoothness, convexity, monotonicity, the slope clauses,
  `χ ℓ ≤ χ 1`) holds for the leaf `u ↦ χ (signedSqrt u)` of each `u ∈ [-64 δ ², 1]`; the top
  leaf is the same, by `SymplecticGeometry.signedSqrt_one`.
* `SymplecticGeometry.signedSqrt_mem_Icc_neg_eight_mul_neg_sq`: for `-8 δ < ℓ₃ < 0`, it maps
  `[-64 δ ², -ℓ₃ ²]` into `[-8 δ, ℓ₃]`.
* `SymplecticGeometry.continuousOn_iteratedDeriv_comp_signedSqrt`: the `r`-derivatives of the
  relabelled family are jointly continuous on `[-64 δ ², 1] × (δ, ∞)`.
* `SymplecticGeometry.comp_signedSqrt_eq_sqrt`: the relabelled leaves are `√(64 r ² + u)` from
  `γ` on.
* `SymplecticGeometry.exists_comp_signedSqrt_eq_sqrt`: from the clause on `r₀`, which holds for
  `ℓ` in a right neighbourhood of `-8 δ`, there is `u₄ ∈ (-64 δ ², 0)` such that the leaves
  `u ∈ [-64 δ ², u₄]` are `√(64 r ² + u)` from `r₀` on (in the design, `u₄ = -ℓ₄ ^ 2`).
* `SymplecticGeometry.exists_contDiffOn_comp_signedSqrt` and
  `SymplecticGeometry.deriv_comp_signedSqrt_pos`: from the clause on `ℓ₃`, the relabelled family
  is smooth in `(u, r)` on a neighbourhood of `[-64 δ ², -ℓ₃ ²] × (δ, ∞)` and increasing in `u`
  there, by the chain rule, as `signedSqrt` is smooth with positive derivative on `(-∞, 0)`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.25 and §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

/-! ### The inverse of `ℓ ↦ ℓ * |ℓ|` -/

/-- The signed square root `u ↦ √u - √(-u)`: it is `√u` for `u ≥ 0` and `-√(-u)` for `u ≤ 0`,
and it is the inverse of `ℓ ↦ ℓ * |ℓ|`. -/
noncomputable def signedSqrt (u : ℝ) : ℝ := √u - √(-u)

theorem signedSqrt_def (u : ℝ) : signedSqrt u = √u - √(-u) := (rfl)

theorem signedSqrt_of_nonneg {u : ℝ} (hu : 0 ≤ u) : signedSqrt u = √u := by
  simp [signedSqrt_def, Real.sqrt_eq_zero'.2 (neg_nonpos.2 hu)]

theorem signedSqrt_of_nonpos {u : ℝ} (hu : u ≤ 0) : signedSqrt u = -√(-u) := by
  simp [signedSqrt_def, Real.sqrt_eq_zero'.2 hu]

@[simp]
theorem signedSqrt_neg (u : ℝ) : signedSqrt (-u) = -signedSqrt u := by
  simp [signedSqrt_def]

@[simp]
theorem signedSqrt_zero : signedSqrt 0 = 0 := by simp [signedSqrt_def]

@[simp]
theorem signedSqrt_one : signedSqrt 1 = 1 := by simp [signedSqrt_of_nonneg]

/-- `signedSqrt` is a left inverse of `ℓ ↦ ℓ * |ℓ|`. -/
@[simp]
theorem signedSqrt_mul_abs (ℓ : ℝ) : signedSqrt (ℓ * |ℓ|) = ℓ := by
  rcases le_total 0 ℓ with h | h
  · rw [abs_of_nonneg h, signedSqrt_of_nonneg (mul_nonneg h h), Real.sqrt_mul_self h]
  · rw [abs_of_nonpos h, signedSqrt_of_nonpos (by nlinarith), mul_neg, neg_neg,
      Real.sqrt_mul_self_eq_abs, abs_of_nonpos h, neg_neg]

/-- `signedSqrt` is a right inverse of `ℓ ↦ ℓ * |ℓ|`. -/
@[simp]
theorem signedSqrt_mul_abs_signedSqrt (u : ℝ) : signedSqrt u * |signedSqrt u| = u := by
  rcases le_total 0 u with h | h
  · rw [signedSqrt_of_nonneg h, abs_of_nonneg (Real.sqrt_nonneg u), Real.mul_self_sqrt h]
  · rw [signedSqrt_of_nonpos h, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
      Real.mul_self_sqrt (neg_nonneg.2 h), neg_neg]

theorem continuous_signedSqrt : Continuous signedSqrt := by
  have : signedSqrt = fun u ↦ √u - √(-u) := funext signedSqrt_def
  rw [this]
  fun_prop

theorem strictMono_signedSqrt : StrictMono signedSqrt := by
  intro u v huv
  rcases le_total 0 u with hu | hu
  · rw [signedSqrt_of_nonneg hu, signedSqrt_of_nonneg (hu.trans huv.le)]
    exact Real.sqrt_lt_sqrt hu huv
  rcases le_total v 0 with hv | hv
  · rw [signedSqrt_of_nonpos hu, signedSqrt_of_nonpos hv, neg_lt_neg_iff]
    exact Real.sqrt_lt_sqrt (neg_nonneg.2 hv) (neg_lt_neg huv)
  · rw [signedSqrt_of_nonpos hu, signedSqrt_of_nonneg hv]
    have : 0 < √(-u) ∨ 0 < √v := by
      rcases hu.lt_or_eq with hu' | rfl
      · exact .inl (Real.sqrt_pos.2 (neg_pos.2 hu'))
      · exact .inr (Real.sqrt_pos.2 huv)
    rcases this with h | h <;> linarith [Real.sqrt_nonneg (-u), Real.sqrt_nonneg v]

/-- `signedSqrt` maps `[a |a|, b |b|]` into `[a, b]`. -/
theorem signedSqrt_mem_Icc {a b u : ℝ} (hu : u ∈ Icc (a * |a|) (b * |b|)) :
    signedSqrt u ∈ Icc a b := by
  have h := strictMono_signedSqrt.monotone
  exact ⟨signedSqrt_mul_abs a ▸ h hu.1, signedSqrt_mul_abs b ▸ h hu.2⟩

/-- Away from `0`, `signedSqrt` is smooth. -/
theorem contDiffAt_signedSqrt {n : WithTop ℕ∞} {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ n signedSqrt u := by
  have : signedSqrt = fun u ↦ √u - √(-u) := funext signedSqrt_def
  rw [this]
  exact (Real.contDiffAt_sqrt hu).sub
    ((Real.contDiffAt_sqrt (neg_ne_zero.2 hu)).comp u contDiff_neg.contDiffAt)

/-- Away from `0`, `signedSqrt` has derivative `1 / (2 √|u|)`. -/
theorem hasDerivAt_signedSqrt {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt signedSqrt (1 / (2 * √|u|)) u := by
  have : signedSqrt = fun u ↦ √u - √(-u) := funext signedSqrt_def
  rw [this]
  have h := ((hasDerivAt_id' u).sqrt hu).sub ((hasDerivAt_neg u).sqrt (neg_ne_zero.2 hu))
  convert h using 1
  rcases hu.lt_or_gt with hu' | hu'
  · simp [abs_of_neg hu', Real.sqrt_eq_zero'.2 hu'.le, neg_div, mul_comm]
  · simp [abs_of_pos hu', Real.sqrt_eq_zero'.2 (neg_nonpos.2 hu'.le)]

/-- Away from `0`, the derivative of `signedSqrt` is positive. -/
theorem deriv_signedSqrt_pos {u : ℝ} (hu : u ≠ 0) : 0 < deriv signedSqrt u := by
  rw [(hasDerivAt_signedSqrt hu).deriv]
  have := Real.sqrt_pos.2 (abs_pos.2 hu)
  positivity

/-! ### The relabelled family -/

/-- For `0 ≤ δ`, `signedSqrt` maps `[-64 δ ², 1]` into `[-8 δ, 1]`, the labels of the family of
`exists_convexShapeFamily_surround`. -/
theorem signedSqrt_mem_Icc_neg_eight_mul {δ u : ℝ} (hδ : 0 ≤ δ) (hu : u ∈ Icc (-64 * δ ^ 2) 1) :
    signedSqrt u ∈ Icc (-8 * δ) 1 := by
  refine signedSqrt_mem_Icc ⟨?_, by simpa using hu.2⟩
  rw [abs_of_nonpos (by linarith)]
  linarith [hu.1]

/-- If the `r`-derivatives of a family `χ` are jointly continuous on `[-8 δ, 1] × (δ, ∞)`, those
of the relabelled family `u ↦ χ (signedSqrt u)` are jointly continuous on
`[-64 δ ², 1] × (δ, ∞)`. -/
theorem continuousOn_iteratedDeriv_comp_signedSqrt {χ : ℝ → ℝ → ℝ} {δ : ℝ} {k : ℕ}
    (hδ : 0 ≤ δ)
    (hχ : ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (χ q.1) q.2) (Icc (-8 * δ) 1 ×ˢ Ioi δ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (χ (signedSqrt q.1)) q.2)
      (Icc (-64 * δ ^ 2) 1 ×ˢ Ioi δ) :=
  hχ.comp (continuous_signedSqrt.prodMap continuous_id).continuousOn
    fun _ hq ↦ ⟨signedSqrt_mem_Icc_neg_eight_mul hδ hq.1, hq.2⟩

/-- If the leaves `ℓ ∈ [-8 δ, 1]` of a family `χ` are `√(64 r ² + ℓ |ℓ|)` from `γ` on, then the
leaves `u ∈ [-64 δ ², 1]` of the relabelled family are `√(64 r ² + u)` from `γ` on. -/
theorem comp_signedSqrt_eq_sqrt {χ : ℝ → ℝ → ℝ} {δ γ : ℝ} (hδ : 0 ≤ δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|)) :
    ∀ u ∈ Icc (-64 * δ ^ 2) 1, ∀ r, γ ≤ r → χ (signedSqrt u) r = √(64 * r ^ 2 + u) :=
  fun u hu r hr ↦ by
    rw [hχ _ (signedSqrt_mem_Icc_neg_eight_mul hδ hu) r hr, signedSqrt_mul_abs_signedSqrt]

/-- If, for `ℓ` in a right neighbourhood of `-8 δ`, the leaves of a family `χ` are
`√(64 r ² + ℓ |ℓ|)` from `r₀` on, then there is `u₄ ∈ (-64 δ ², 0)` such that the leaves
`u ∈ [-64 δ ², u₄]` of the relabelled family are `√(64 r ² + u)` from `r₀` on. -/
theorem exists_comp_signedSqrt_eq_sqrt {χ : ℝ → ℝ → ℝ} {δ r₀ : ℝ} (hδ : 0 < δ)
    (hχ : ∀ᶠ ℓ in 𝓝[≥] (-8 * δ), ∀ r, r₀ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|)) :
    ∃ u₄ ∈ Ioo (-64 * δ ^ 2) 0, ∀ u ∈ Icc (-64 * δ ^ 2) u₄, ∀ r, r₀ ≤ r →
      χ (signedSqrt u) r = √(64 * r ^ 2 + u) := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hχ
  -- The label `ℓ₄ = min ((b - 8 δ) / 2) (-4 δ)` lies in `(-8 δ, min b 0)`.
  set ℓ₄ := min ((b + -8 * δ) / 2) (-4 * δ)
  have h₁ : -8 * δ < ℓ₄ := lt_min (by linarith [hb.out]) (by linarith)
  have h₂ : ℓ₄ < b := (min_le_left _ _).trans_lt (by linarith [hb.out])
  have h₃ : ℓ₄ < 0 := (min_le_right _ _).trans_lt (by linarith)
  have hab : (-8 * δ) * |-8 * δ| = -64 * δ ^ 2 := by
    rw [abs_of_neg (by linarith)]; ring
  refine ⟨ℓ₄ * |ℓ₄|, ⟨?_, ?_⟩, fun u hu r hr ↦ ?_⟩
  · rw [abs_of_neg h₃]; nlinarith
  · rw [abs_of_neg h₃]; nlinarith
  · have h := signedSqrt_mem_Icc (a := -8 * δ) (b := ℓ₄) ⟨hab ▸ hu.1, hu.2⟩
    rw [hsub ⟨h.1, h.2.trans_lt h₂⟩ r hr, signedSqrt_mul_abs_signedSqrt]

/-- For `-8 δ < ℓ₃ < 0`, `signedSqrt` maps `[-64 δ ², -ℓ₃ ²]` into `[-8 δ, ℓ₃]`. -/
theorem signedSqrt_mem_Icc_neg_eight_mul_neg_sq {δ ℓ₃ u : ℝ} (hℓ₃ : ℓ₃ ∈ Ioo (-8 * δ) 0)
    (hu : u ∈ Icc (-64 * δ ^ 2) (-ℓ₃ ^ 2)) : signedSqrt u ∈ Icc (-8 * δ) ℓ₃ :=
  signedSqrt_mem_Icc ⟨by rw [abs_of_neg (by linarith [hℓ₃.1, hℓ₃.2])]; linarith [hu.1],
    by rw [abs_of_neg hℓ₃.2]; linarith [hu.2]⟩

/-- If a family `χ` is smooth in `(ℓ, r)` on a neighbourhood of `[-8 δ, ℓ₃] × (δ, ∞)`, with
`ℓ₃ < 0`, then the relabelled family `u ↦ χ (signedSqrt u)` is smooth in `(u, r)` on a
neighbourhood of `[-64 δ ², -ℓ₃ ²] × (δ, ∞)`. -/
theorem exists_contDiffOn_comp_signedSqrt {χ : ℝ → ℝ → ℝ} {n : WithTop ℕ∞} {δ ℓ₃ : ℝ}
    (hℓ₃ : ℓ₃ ∈ Ioo (-8 * δ) 0) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ))
    (hχ : ContDiffOn ℝ n (Function.uncurry χ) U) :
    ∃ V ∈ 𝓝ˢ (Icc (-64 * δ ^ 2) (-ℓ₃ ^ 2) ×ˢ Ioi δ),
      ContDiffOn ℝ n (Function.uncurry fun u ↦ χ (signedSqrt u)) V := by
  have hmaps : MapsTo (Prod.map signedSqrt id) (Icc (-64 * δ ^ 2) (-ℓ₃ ^ 2) ×ˢ Ioi δ)
      (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ) := fun _ hq ↦
    ⟨signedSqrt_mem_Icc_neg_eight_mul_neg_sq hℓ₃ hq.1, hq.2⟩
  have hopen : Iio 0 ×ˢ univ ∈ 𝓝ˢ (Icc (-64 * δ ^ 2) (-ℓ₃ ^ 2) ×ˢ Ioi δ) :=
    (isOpen_Iio.prod isOpen_univ).mem_nhdsSet.2 fun q hq ↦
      ⟨hq.1.2.trans_lt (by nlinarith [hℓ₃.2]), trivial⟩
  refine ⟨Iio 0 ×ˢ univ ∩ Prod.map signedSqrt id ⁻¹' U,
    inter_mem hopen ((continuous_signedSqrt.prodMap continuous_id).tendsto_nhdsSet hmaps hU), ?_⟩
  -- The relabelled family, uncurried, is `uncurry χ ∘ Prod.map signedSqrt id` by definition.
  have : (Function.uncurry fun u ↦ χ (signedSqrt u)) =
      Function.uncurry χ ∘ Prod.map signedSqrt id := funext fun _ ↦ rfl
  rw [this]
  exact hχ.comp (fun q hq ↦ (((contDiffAt_signedSqrt hq.1.1.ne).comp q
    contDiffAt_fst).prodMk contDiffAt_snd).contDiffWithinAt)
    fun _ hq ↦ hq.2

/-- If a family `χ` is differentiable in `(ℓ, r)` on a neighbourhood of `[-8 δ, ℓ₃] × (δ, ∞)`,
with `ℓ₃ < 0`, and increasing in `ℓ` there, `0 < ∂χ/∂ℓ`, then the relabelled family
`u ↦ χ (signedSqrt u)` has `0 < ∂/∂u` on `[-64 δ ², -ℓ₃ ²] × (δ, ∞)`, by the chain rule. -/
theorem deriv_comp_signedSqrt_pos {χ : ℝ → ℝ → ℝ} {δ ℓ₃ : ℝ} (hℓ₃ : ℓ₃ ∈ Ioo (-8 * δ) 0)
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ))
    (hχ : DifferentiableOn ℝ (Function.uncurry χ) U)
    (hpos : ∀ ℓ ∈ Icc (-8 * δ) ℓ₃, ∀ r, δ < r → 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ) :
    ∀ u ∈ Icc (-64 * δ ^ 2) (-ℓ₃ ^ 2), ∀ r, δ < r →
      0 < deriv (fun u' ↦ χ (signedSqrt u') r) u := by
  intro u hu r hr
  have hu₀ : u < 0 := hu.2.trans_lt (by nlinarith [hℓ₃.2])
  have hℓ : signedSqrt u ∈ Icc (-8 * δ) ℓ₃ :=
    signedSqrt_mem_Icc_neg_eight_mul_neg_sq hℓ₃ hu
  have e : (fun ℓ' ↦ χ ℓ' r) = Function.uncurry χ ∘ fun ℓ' ↦ (ℓ', r) := by
    ext; simp
  have hd : DifferentiableAt ℝ (fun ℓ' ↦ χ ℓ' r) (signedSqrt u) := by
    rw [e]
    exact (hχ.differentiableAt (mem_nhdsSet_iff_forall.1 hU (signedSqrt u, r) ⟨hℓ, hr⟩)).comp
      (signedSqrt u) (differentiableAt_id.prodMk (differentiableAt_const r))
  have h : HasDerivAt (fun u' ↦ χ (signedSqrt u') r) _ u :=
    hd.hasDerivAt.comp u (hasDerivAt_signedSqrt hu₀.ne)
  rw [h.deriv]
  have := Real.sqrt_pos.2 (abs_pos.2 hu₀.ne)
  have := hpos _ hℓ r hr
  positivity

end SymplecticGeometry

end
