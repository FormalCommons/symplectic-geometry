/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import SymplecticGeometry.Analysis.SpecialFunctions.SignedSqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The surrounding family relabelled by `u = ℓ * |ℓ|`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle/Basic.lean`), which the book does
not have. The family `χ` of `exists_convexShapeFamily_surround` (`Surround/SurroundFamily.lean`) has
the standard leaf `√(64 r ² + ℓ |ℓ|)` at the label `ℓ`. Before it is smoothed, it is relabelled
by `u = ℓ * |ℓ|`, so that the standard leaf of label `u` is `√(64 r ² + u)`: the relabelled
family is `u ↦ χ (signedSqrt u)`, where `signedSqrt` (`Analysis/SpecialFunctions/SignedSqrt.lean`)
inverts `ℓ ↦ ℓ * |ℓ|`. This file says what the relabelled family keeps of the clauses of
`exists_convexShapeFamily_surround`. The lemmas take a general family `χ`, with as hypotheses
those clauses that each of them uses.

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
  `ℓ` in a right neighbourhood of `-8 δ`, there is `v ∈ (-64 δ ², 0)` such that the leaves
  `u ∈ [-64 δ ², v]` are `√(64 r ² + u)` from `r₀` on (`v` plays the role of the
  design's `-ℓ₄ ^ 2`).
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
`√(64 r ² + ℓ |ℓ|)` from `r₀` on, then there is `v ∈ (-64 δ ², 0)` such that the leaves
`u ∈ [-64 δ ², v]` of the relabelled family are `√(64 r ² + u)` from `r₀` on. -/
theorem exists_comp_signedSqrt_eq_sqrt {χ : ℝ → ℝ → ℝ} {δ r₀ : ℝ} (hδ : 0 < δ)
    (hχ : ∀ᶠ ℓ in 𝓝[≥] (-8 * δ), ∀ r, r₀ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|)) :
    ∃ v ∈ Ioo (-64 * δ ^ 2) 0, ∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r →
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
  have hd : DifferentiableAt ℝ (fun ℓ' ↦ χ ℓ' r) (signedSqrt u) :=
    (TauCeti.hasDerivAt_slice_left (hχ.differentiableAt
      (mem_nhdsSet_iff_forall.1 hU (signedSqrt u, r) ⟨hℓ, hr⟩))).differentiableAt
  have h : HasDerivAt (fun u' ↦ χ (signedSqrt u') r) _ u :=
    hd.hasDerivAt.comp u (hasDerivAt_signedSqrt hu₀.ne)
  rw [h.deriv]
  have := Real.sqrt_pos.2 (abs_pos.2 hu₀.ne)
  have := hpos _ hℓ r hr
  positivity

end SymplecticGeometry

end
