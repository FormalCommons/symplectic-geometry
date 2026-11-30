/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Continuation
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Relabel
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape
import SymplecticGeometry.Topology.Constructions.SumProd
import SymplecticGeometry.Topology.ContinuousOn

/-!
# The glued family of leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle/Basic.lean`), which the book does
not have. A family `χ ℓ`, `ℓ ∈ [-8 δ, 1]`, as given by `exists_convexShapeFamily_surround`
(`Surround/SurroundFamily.lean`), is relabelled by `u = ℓ * |ℓ|` (`CylinderLeaves/Relabel.lean`)
and continued past `u = 1` by `leafContinuation (χ 1)` (`CylinderLeaves/Continuation.lean`). The
result is `SymplecticGeometry.gluedLeafFamily χ`:

  `gluedLeafFamily χ u = χ (signedSqrt u)` for `u ≤ 1`, `leafContinuation (χ 1) u` for `u > 1`.

This file proves that, on a rectangle `[u₃, u₄] × [r₁, r₂]` with `-64 δ² < u₃ < -ℓ₃²`,
`δ < r₁ ≤ r₂` and `u₄ > 1` close enough to `1`, the glued family meets the hypotheses of
`exists_shapeFoliation_bounded_below` (`Surround/ShapeFoliation/Smoothing.lean`).

## Main results

* `SymplecticGeometry.gluedLeafFamily_of_le_one`, `SymplecticGeometry.gluedLeafFamily_of_one_le`:
  the two pieces, which agree at `u = 1`.
* `SymplecticGeometry.gluedLeafFamily_mem_image`: each leaf `u ∈ [-64 δ², 1]` is a leaf
  `ℓ ∈ [-8 δ, 1]` of `χ`.
* `SymplecticGeometry.contDiffAt_gluedLeafFamily`: each leaf `u ≥ -64 δ²` is as smooth on
  `(δ, ∞)` as the leaves of `χ`.
* `SymplecticGeometry.continuousOn_iteratedDeriv_gluedLeafFamily`: the `r`-derivatives are jointly
  continuous on `[-64 δ², u₄] × [r₁, r₂]`, across `u = 1`.
* `SymplecticGeometry.continuousOn_gluedLeafFamily_apply`: for `δ < r`, the map
  `u ↦ gluedLeafFamily χ u r` is continuous on `[-64 δ², 1]`.
* `SymplecticGeometry.gluedLeafFamily_lt`: below `u₄ > 1`, every leaf lies below the leaf `u₄`.
* `SymplecticGeometry.gluedLeafFamily_eq_sqrt`: the leaves are standard wherever those of `χ` are.
* `SymplecticGeometry.isConvexShapeAt_gluedLeafFamily`: the leaves `u ∈ [-64 δ², 1]` are convex
  shapes on `(δ, ∞)` when the leaves of `χ` are.
* `SymplecticGeometry.monotoneOn_gluedLeafFamily`,
  `SymplecticGeometry.strictMonoOn_gluedLeafFamily`: the leaves `u ∈ [-64 δ², 1]` are
  (strictly) monotone on a set `s` when the leaves of `χ` are.
* `SymplecticGeometry.eventually_isConvexShapeAt_gluedLeafFamily`: for `u₂ > 1` close enough to
  `1`, the leaves `u ∈ [-64 δ², u₂]` are convex shapes on `[r₁, ∞)` for any `r₁ > δ`.
* `SymplecticGeometry.exists_isOpen_gluedLeafFamily`: an open set on which the glued family is
  smooth in `(u, r)` and increasing in `u`. It contains the low leaves `u < -ℓ₃²`, by the clause
  on `ℓ₃`, the leaves past `u = 1`, which are the continuation, and the part where the leaves
  are standard, hence the edges `{u₃, u₄} × [r₁, r₂]` and `[u₃, u₄] × {r₂}` of the rectangle.
* `SymplecticGeometry.eventually_gluedLeafFamily_hypotheses`: for `u₄ > 1` close enough to `1`,
  all the hypotheses of `exists_shapeFoliation_bounded_below` on `[u₃, u₄] × [r₁, r₂]`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.25 and §4.6.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

/-- The **glued family**: the family `χ` relabelled by `u = ℓ * |ℓ|` for `u ≤ 1`, and the
continuation `leafContinuation (χ 1)` of its top leaf for `u > 1`. -/
noncomputable def gluedLeafFamily (χ : ℝ → ℝ → ℝ) (u : ℝ) : ℝ → ℝ :=
  if u ≤ 1 then χ (signedSqrt u) else leafContinuation (χ 1) u

theorem gluedLeafFamily_def (χ : ℝ → ℝ → ℝ) (u : ℝ) :
    gluedLeafFamily χ u = if u ≤ 1 then χ (signedSqrt u) else leafContinuation (χ 1) u :=
  (rfl)

variable {χ : ℝ → ℝ → ℝ} {δ u r : ℝ}

theorem gluedLeafFamily_of_le_one (hu : u ≤ 1) : gluedLeafFamily χ u = χ (signedSqrt u) := by
  simp [gluedLeafFamily_def, hu]

theorem gluedLeafFamily_of_one_le (hu : 1 ≤ u) :
    gluedLeafFamily χ u = leafContinuation (χ 1) u := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [gluedLeafFamily_of_le_one le_rfl, signedSqrt_one, leafContinuation_one]
  · simp [gluedLeafFamily_def, hu.not_ge]

@[simp]
theorem gluedLeafFamily_one : gluedLeafFamily χ 1 = χ 1 := by
  rw [gluedLeafFamily_of_le_one le_rfl, signedSqrt_one]

/-- For `0 ≤ δ`, each leaf `u ∈ [-64 δ², 1]` of the glued family is a leaf `ℓ ∈ [-8 δ, 1]` of
`χ`, namely the leaf `signedSqrt u`. -/
theorem gluedLeafFamily_mem_image (hδ : 0 ≤ δ) (hu : u ∈ Icc (-64 * δ ^ 2) 1) :
    gluedLeafFamily χ u ∈ χ '' Icc (-8 * δ) 1 :=
  ⟨signedSqrt u, signedSqrt_mem_Icc_neg_eight_mul hδ hu, (gluedLeafFamily_of_le_one hu.2).symm⟩

/-- Near a point `x` with `x.1 < 1`, the glued family is the relabelled family. -/
theorem uncurry_gluedLeafFamily_eventuallyEq_of_lt_one {x : ℝ × ℝ} (hx : x.1 < 1) :
    Function.uncurry (gluedLeafFamily χ) =ᶠ[𝓝 x] Function.uncurry fun u ↦ χ (signedSqrt u) := by
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds hx)] with p hp
  simp only [Function.uncurry_def, gluedLeafFamily_of_le_one hp.le]

/-- Near a point `x` with `1 < x.1`, the glued family is the continuation of the top leaf. -/
theorem uncurry_gluedLeafFamily_eventuallyEq_of_one_lt {x : ℝ × ℝ} (hx : 1 < x.1) :
    Function.uncurry (gluedLeafFamily χ) =ᶠ[𝓝 x]
      Function.uncurry (leafContinuation (χ 1)) := by
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds hx)] with p hp
  simp only [Function.uncurry_def, gluedLeafFamily_of_one_le hp.le]

/-- If the leaves `ℓ ∈ [-8 δ, 1]` of `χ` are `Cⁿ` on `(δ, ∞)`, so is every leaf `u ≥ -64 δ²` of
the glued family. -/
theorem contDiffAt_gluedLeafFamily {n : WithTop ℕ∞} (hδ : 0 ≤ δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ContDiffOn ℝ n (χ ℓ) (Ioi δ)) (hu : -64 * δ ^ 2 ≤ u)
    (hr : δ < r) : ContDiffAt ℝ n (gluedLeafFamily χ u) r := by
  rcases le_or_gt u 1 with h | h
  · obtain ⟨ℓ, hℓ, hℓu⟩ := gluedLeafFamily_mem_image (χ := χ) hδ ⟨hu, h⟩
    exact hℓu ▸ (hχ ℓ hℓ).contDiffAt (Ioi_mem_nhds hr)
  · rw [gluedLeafFamily_of_one_le h.le]
    have h1 := (hχ 1 ⟨by linarith, le_rfl⟩).contDiffAt (Ioi_mem_nhds hr)
    rw [leafContinuation_eq_fun]
    refine (h1.add (ContDiffAt.sqrt (by fun_prop) ?_)).sub (ContDiffAt.sqrt (by fun_prop) ?_) <;>
      positivity

/-- If the leaves `ℓ ∈ [-8 δ, 1]` of `χ` are the standard leaves `√(64 r² + ℓ |ℓ|)` from `γ` on,
the leaves `u ≥ -64 δ²` of the glued family are the standard leaves `√(64 r² + u)` from `γ` on. -/
theorem gluedLeafFamily_eq_sqrt {γ : ℝ} (hδ : 0 ≤ δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|))
    (hu : -64 * δ ^ 2 ≤ u) (hr : γ ≤ r) : gluedLeafFamily χ u r = √(64 * r ^ 2 + u) := by
  rcases le_or_gt u 1 with h | h
  · rw [gluedLeafFamily_of_le_one h]
    exact comp_signedSqrt_eq_sqrt hδ hχ u ⟨hu, h⟩ r hr
  · rw [gluedLeafFamily_of_one_le h.le]
    exact leafContinuation_of_eq (by simpa using hχ 1 ⟨by linarith, le_rfl⟩ r hr) u

/-- If the `r`-derivatives of order `k` of `χ` are jointly continuous on `[-8 δ, 1] × (δ, ∞)`
and the top leaf `χ 1` is `Cᵏ` on `(δ, ∞)`, then those of the glued family are jointly
continuous on `[-64 δ², u₄] × [r₁, r₂]` for `δ < r₁`. -/
theorem continuousOn_iteratedDeriv_gluedLeafFamily {k : ℕ} {u₄ r₁ r₂ : ℝ} (hδ : 0 ≤ δ)
    (hr₁ : δ < r₁)
    (hχ : ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (χ q.1) q.2) (Icc (-8 * δ) 1 ×ˢ Ioi δ))
    (h1 : ContDiffOn ℝ k (χ 1) (Ioi δ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (gluedLeafFamily χ q.1) q.2)
      (Icc (-64 * δ ^ 2) u₄ ×ˢ Icc r₁ r₂) := by
  have hsub : Icc r₁ r₂ ⊆ Ioi δ := fun r hr ↦ hr₁.trans_le hr.1
  -- The piece `u ≤ 1`, from the relabelled family.
  have hlow : ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (gluedLeafFamily χ q.1) q.2)
      (Icc (-64 * δ ^ 2) 1 ×ˢ Icc r₁ r₂) :=
    ((continuousOn_iteratedDeriv_comp_signedSqrt hδ hχ).mono (prod_mono subset_rfl hsub)).congr
      fun q hq ↦ by simp only [gluedLeafFamily_of_le_one hq.1.2]
  -- The piece `u ≥ 1`, from the continuation, which is smooth in `(u, r)`.
  have hhigh : ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (gluedLeafFamily χ q.1) q.2)
      (Icc 1 u₄ ×ˢ Icc r₁ r₂) := by
    refine (continuousOn_iteratedDeriv_prod_right_of_eqOn (n := k) isOpen_Ioi
      (g := fun p : ℝ × ℝ ↦ leafContinuation (χ 1) p.1 p.2) (t := Icc 1 u₄)
      (fun p hp r _ ↦ by simp only [gluedLeafFamily_of_one_le hp.1]) (fun q hq ↦ ?_)
      le_rfl).mono (prod_mono subset_rfl hsub)
    exact (contDiffOn_leafContinuation h1).contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨(zero_lt_one.trans_le hq.1.1 : (0 : ℝ) < q.1), hq.2⟩)
  rcases le_or_gt u₄ 1 with h | h
  · exact hlow.mono (prod_mono (Icc_subset_Icc_right h) subset_rfl)
  · rw [← Icc_union_Icc_eq_Icc (by nlinarith) h.le]
    exact hlow.union_prod_of_isClosed hhigh isClosed_Icc isClosed_Icc

/-- If `χ` is continuous on `[-8 δ, 1] × (δ, ∞)`, then for `δ < r` the glued family at the radius
`r`, `u ↦ gluedLeafFamily χ u r`, is continuous on `[-64 δ², 1]`. -/
theorem continuousOn_gluedLeafFamily_apply (hδ : 0 ≤ δ)
    (hcont : ContinuousOn (Function.uncurry χ) (Icc (-8 * δ) 1 ×ˢ Ioi δ)) (hr : δ < r) :
    ContinuousOn (fun u ↦ gluedLeafFamily χ u r) (Icc (-64 * δ ^ 2) 1) := by
  refine (hcont.comp ((continuous_signedSqrt.prodMk continuous_const).continuousOn)
    fun u hu ↦ ⟨signedSqrt_mem_Icc_neg_eight_mul hδ hu, hr⟩).congr fun u hu ↦ ?_
  simp [gluedLeafFamily_of_le_one hu.2]

/-- If the leaves `ℓ ∈ [-8 δ, 1]` of `χ` lie below the top leaf `χ 1` on `(δ, ∞)`, then for
`1 < u₄` every leaf `u ∈ [-64 δ², u₄)` of the glued family lies strictly below the leaf `u₄`
there. -/
theorem gluedLeafFamily_lt {u₄ : ℝ} (hδ : 0 ≤ δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → χ ℓ r ≤ χ 1 r) (hu₄ : 1 < u₄)
    (hu : u ∈ Ico (-64 * δ ^ 2) u₄) (hr : δ < r) :
    gluedLeafFamily χ u r < gluedLeafFamily χ u₄ r := by
  rw [gluedLeafFamily_of_one_le hu₄.le]
  rcases le_or_gt u 1 with h | h
  · obtain ⟨ℓ, hℓ, hℓu⟩ := gluedLeafFamily_mem_image (χ := χ) hδ ⟨hu.1, h⟩
    rw [← hℓu]
    exact (hχ ℓ hℓ r hr).trans_lt (lt_leafContinuation hu₄)
  · rw [gluedLeafFamily_of_one_le h.le]
    exact strictMonoOn_leafContinuation_param (χ 1) r
      (show -(64 * r ^ 2) ≤ u by nlinarith [sq_nonneg r])
      (show -(64 * r ^ 2) ≤ u₄ by nlinarith [sq_nonneg r]) hu.2

/-- If the leaves `ℓ ∈ [-8 δ, 1]` of `χ` are convex shapes on `(δ, ∞)`, then so are the leaves
`u ∈ [-64 δ², 1]` of the glued family, which are leaves of `χ`. -/
theorem isConvexShapeAt_gluedLeafFamily (hδ : 0 ≤ δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hu : u ∈ Icc (-64 * δ ^ 2) 1) (hr : δ < r) :
    IsConvexShapeAt (gluedLeafFamily χ u) r := by
  obtain ⟨ℓ, hℓ, h⟩ := gluedLeafFamily_mem_image hδ hu
  exact h ▸ hχ ℓ hℓ r hr

/-- If the leaves `ℓ ∈ [-8 δ, 1]` of `χ` are monotone on a set `s`, then so are the leaves
`u ∈ [-64 δ², 1]` of the glued family, which are leaves of `χ`. -/
theorem monotoneOn_gluedLeafFamily {s : Set ℝ} (hδ : 0 ≤ δ)
    (hmono : ∀ ℓ ∈ Icc (-8 * δ) 1, MonotoneOn (χ ℓ) s)
    (hu : u ∈ Icc (-64 * δ ^ 2) 1) :
    MonotoneOn (gluedLeafFamily χ u) s := by
  obtain ⟨ℓ, hℓ, h⟩ := gluedLeafFamily_mem_image hδ hu
  exact h ▸ hmono ℓ hℓ

/-- If the leaves `ℓ ∈ [-8 δ, 1]` of `χ` are strictly monotone on a set `s`, then so are the
leaves `u ∈ [-64 δ², 1]` of the glued family, which are leaves of `χ`. -/
theorem strictMonoOn_gluedLeafFamily {s : Set ℝ} (hδ : 0 ≤ δ)
    (hmono : ∀ ℓ ∈ Icc (-8 * δ) 1, StrictMonoOn (χ ℓ) s)
    (hu : u ∈ Icc (-64 * δ ^ 2) 1) :
    StrictMonoOn (gluedLeafFamily χ u) s := by
  obtain ⟨ℓ, hℓ, h⟩ := gluedLeafFamily_mem_image hδ hu
  exact h ▸ hmono ℓ hℓ

/-- If the top leaf `χ 1` is `C²` on `(δ, ∞)`, the leaves `ℓ ∈ [-8 δ, 1]` of `χ` are convex
shapes on `(δ, ∞)` and standard from `γ` on, and `δ < r₁`, then for every `u₂ > 1` close enough
to `1` the leaves `u ∈ [-64 δ², u₂]` of the glued family are convex shapes on `[r₁, ∞)`: below
`u = 1` they are leaves of `χ`, and above it they are close to `χ 1` on the compact
`[r₁, max γ r₁]` and standard beyond. -/
theorem eventually_isConvexShapeAt_gluedLeafFamily {γ r₁ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ContDiffOn ℝ 2 (χ 1) (Ioi δ))
    (hconv : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hstd : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|))
    (hr₁ : δ < r₁) :
    ∀ᶠ u₂ in 𝓝[>] 1, ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ r, r₁ ≤ r →
      IsConvexShapeAt (gluedLeafFamily χ u) r := by
  have h1' : (1 : ℝ) ∈ Icc (-8 * δ) 1 := ⟨by linarith, le_rfl⟩
  have hsub : Icc r₁ (max γ r₁) ⊆ Ioi δ := fun r hr ↦ hr₁.trans_le hr.1
  obtain ⟨η, hη, hη'⟩ := exists_forall_isConvexShapeAt_leafContinuation (χ₁ := χ 1)
    (fun r hr ↦ h1.contDiffAt (Ioi_mem_nhds (hsub hr))) fun r hr ↦ hconv 1 h1' r (hsub hr)
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + η by linarith)] with u₂ hu₂ u hu r hr
  have hδr : δ < r := hr₁.trans_le hr
  rcases le_or_gt u 1 with h | h
  · exact isConvexShapeAt_gluedLeafFamily hδ hconv ⟨hu.1, h⟩ hδr
  rcases le_or_gt r (max γ r₁) with h' | h'
  · rw [gluedLeafFamily_of_one_le h.le]
    exact hη' _ (by rw [abs_of_pos (by linarith)]; linarith [hu.2, hu₂.2]) _ ⟨hr, h'⟩
  · refine IsConvexShapeAt.congr_of_eventuallyEq
      (isConvexShapeAt_sqrt_mul_sq_add (a := 64) (c := u) (by norm_num) (hδ.trans_lt hδr)
        (by nlinarith [hu.1])) ?_
    filter_upwards [Ioi_mem_nhds ((le_max_left γ r₁).trans_lt h')] with r' hr'
    exact gluedLeafFamily_eq_sqrt hδ hstd hu.1 hr'.out.le

/-- **Where the glued family is smooth in `(u, r)`.** Let `χ` be a family whose top leaf `χ 1`
is smooth on `(δ, ∞)`, whose leaves `ℓ ∈ [-8 δ, 1]` are standard from `γ` on, and which is
smooth in `(ℓ, r)` on a neighbourhood `V` of `[-8 δ, ℓ₃] × (δ, ∞)` and increasing in `ℓ` there,
for some `ℓ₃ ∈ (-8 δ, 0)`. Then there is an open set `U`, containing `[-64 δ², -ℓ₃²) × (δ, ∞)`,
`(1, ∞) × (δ, ∞)` and `(-64 δ², ∞) × (max γ δ, ∞)`, on which the glued family is smooth in
`(u, r)`, with positive derivative in `u` at the points with `-64 δ² ≤ u`. -/
theorem exists_isOpen_gluedLeafFamily {γ ℓ₃ : ℝ}
    (h1 : ContDiffOn ℝ ∞ (χ 1) (Ioi δ))
    (hstd : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|))
    (hℓ₃ : ℓ₃ ∈ Ioo (-8 * δ) 0) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ))
    (hVχ : ContDiffOn ℝ ∞ (Function.uncurry χ) V)
    (hpos : ∀ ℓ ∈ Icc (-8 * δ) ℓ₃, ∀ r, δ < r → 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ) :
    ∃ U, IsOpen U ∧
      Ico (-64 * δ ^ 2) (-ℓ₃ ^ 2) ×ˢ Ioi δ ∪ Ioi 1 ×ˢ Ioi δ ∪
        Ioi (-64 * δ ^ 2) ×ˢ Ioi (max γ δ) ⊆ U ∧
      ContDiffOn ℝ ∞ (Function.uncurry (gluedLeafFamily χ)) U ∧
      ∀ x ∈ U, -64 * δ ^ 2 ≤ x.1 → 0 < deriv (fun u' ↦ gluedLeafFamily χ u' x.2) x.1 := by
  have hδ : 0 < δ := by linarith [hℓ₃.1, hℓ₃.2]
  have hℓ₃0 : -ℓ₃ ^ 2 < 0 := by nlinarith [hℓ₃.2]
  obtain ⟨V', hV', hV'χ⟩ := exists_contDiffOn_comp_signedSqrt hℓ₃ hV hVχ
  -- The three pieces: near the low leaves, past `u = 1`, and the standard part from `max γ δ`
  -- on.
  set U₃ := interior V' ∩ Iio (-ℓ₃ ^ 2) ×ˢ Ioi δ
  set U₄ : Set (ℝ × ℝ) := Ioi 1 ×ˢ Ioi δ
  set U₅ : Set (ℝ × ℝ) := Ioi (-64 * δ ^ 2) ×ˢ Ioi (max γ δ)
  have hU₅ : IsOpen U₅ := isOpen_Ioi.prod isOpen_Ioi
  have hpos₅ : ∀ x ∈ U₅, 0 < 64 * x.2 ^ 2 + x.1 := fun x hx ↦ by
    have : δ < x.2 := (le_max_right γ δ).trans_lt hx.2
    nlinarith [hx.1.out]
  have heq₅ : ∀ x ∈ U₅, Function.uncurry (gluedLeafFamily χ) =ᶠ[𝓝 x]
      Function.uncurry fun u r ↦ √(64 * r ^ 2 + u) := fun x hx ↦ by
    filter_upwards [hU₅.mem_nhds hx] with p hp
    exact gluedLeafFamily_eq_sqrt hδ.le hstd hp.1.out.le ((le_max_left γ δ).trans hp.2.out.le)
  refine ⟨U₃ ∪ U₄ ∪ U₅, ((isOpen_interior.inter
    (isOpen_Iio.prod isOpen_Ioi)).union (isOpen_Ioi.prod isOpen_Ioi)).union hU₅, ?_, ?_, ?_⟩
  · rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl ⟨subset_interior_iff_mem_nhdsSet.2 hV' ⟨⟨hx.1.1, hx.1.2.le⟩, hx.2⟩,
        ⟨hx.1.2, hx.2⟩⟩)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · refine fun x hx ↦ ContDiffAt.contDiffWithinAt ?_
    rcases hx with (hx | hx) | hx
    · have hx1 : x.1 < 1 := hx.2.1.out.trans (hℓ₃0.trans zero_lt_one)
      exact ((hV'χ.contDiffAt (mem_interior_iff_mem_nhds.1 hx.1)).congr_of_eventuallyEq
        (uncurry_gluedLeafFamily_eventuallyEq_of_lt_one hx1))
    · refine ((contDiffOn_leafContinuation h1).contDiffAt
        ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨zero_lt_one.trans hx.1.out, hx.2⟩)
        ).congr_of_eventuallyEq (uncurry_gluedLeafFamily_eventuallyEq_of_one_lt hx.1)
    · have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ √(64 * p.2 ^ 2 + p.1)) x :=
        ContDiffAt.sqrt (by fun_prop) (hpos₅ x hx).ne'
      exact hs.congr_of_eventuallyEq (heq₅ x hx)
  · rintro x ((hx | hx) | hx) hx₀
    · have hx1 : x.1 < 1 := hx.2.1.out.trans (hℓ₃0.trans zero_lt_one)
      rw [(uncurry_gluedLeafFamily_eventuallyEq_of_lt_one hx1).uncurry_right.deriv_eq]
      exact deriv_comp_signedSqrt_pos hℓ₃ hV (hVχ.differentiableOn (by simp)) hpos x.1
        ⟨hx₀, hx.2.1.out.le⟩ x.2 hx.2.2
    · rw [(uncurry_gluedLeafFamily_eventuallyEq_of_one_lt hx.1).uncurry_right.deriv_eq,
        (hasDerivAt_leafContinuation_param (χ₁ := χ 1) (r := x.2) (u := x.1) ?_).deriv]
      · have : 0 < √(64 * x.2 ^ 2 + x.1) := Real.sqrt_pos.2 (by nlinarith [hx.1.out])
        positivity
      · nlinarith [hx.1.out, sq_nonneg x.2]
    · rw [(heq₅ x hx).uncurry_right.deriv_eq]
      have h := ((hasDerivAt_id' x.1).const_add (64 * x.2 ^ 2)).sqrt (hpos₅ x hx).ne'
      rw [h.deriv]
      have : 0 < √(64 * x.2 ^ 2 + x.1) := Real.sqrt_pos.2 (hpos₅ x hx)
      positivity

/-- **The glued family meets the hypotheses of `exists_shapeFoliation_bounded_below`.** Let `χ`
be a family with the clauses of `exists_convexShapeFamily_surround` that are listed as
hypotheses here, for a radius `γ` from which its leaves are standard and some `ℓ₃ ∈ (-8 δ, 0)`.
Let `-64 δ² < u₃ < -ℓ₃²`, `δ < r₁ ≤ r₂` and `γ < r₂`. Then for every `u₄ > 1` close enough to `1`,
on the rectangle `[u₃, u₄] × [r₁, r₂]` the leaves of the glued family are `C²` convex shapes,
their `r`-derivatives of order at most `2` are jointly continuous, every leaf `u < u₄` lies below
the leaf `u₄`, and on a neighbourhood of the edges `{u₃, u₄} × [r₁, r₂]` and `[u₃, u₄] × {r₂}`
the family is smooth in `(u, r)` with positive derivative in `u`. -/
theorem eventually_gluedLeafFamily_hypotheses {γ ℓ₃ u₃ r₁ r₂ : ℝ}
    (hcont : ∀ k ≤ 2, ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (χ q.1) q.2)
      (Icc (-8 * δ) 1 ×ˢ Ioi δ))
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ContDiffOn ℝ ∞ (χ ℓ) (Ioi δ))
    (hconv : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hstd : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|))
    (hℓ₃ : ℓ₃ ∈ Ioo (-8 * δ) 0) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ))
    (hVχ : ContDiffOn ℝ ∞ (Function.uncurry χ) V)
    (hpos : ∀ ℓ ∈ Icc (-8 * δ) ℓ₃, ∀ r, δ < r → 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ)
    (htop : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → χ ℓ r ≤ χ 1 r)
    (hu₃ : u₃ ∈ Ioo (-64 * δ ^ 2) (-ℓ₃ ^ 2)) (hr₁ : δ < r₁) (hr₂ : γ < r₂) (hr : r₁ ≤ r₂) :
    ∀ᶠ u₄ in 𝓝[>] 1,
      (∀ x ∈ Icc u₃ u₄ ×ˢ Icc r₁ r₂, ContDiffAt ℝ 2 (gluedLeafFamily χ x.1) x.2) ∧
      (∀ x ∈ Icc u₃ u₄ ×ˢ Icc r₁ r₂, IsConvexShapeAt (gluedLeafFamily χ x.1) x.2) ∧
      (∀ k ≤ 2, ContinuousOn (fun x : ℝ × ℝ ↦ iteratedDeriv k (gluedLeafFamily χ x.1) x.2)
        (Icc u₃ u₄ ×ˢ Icc r₁ r₂)) ∧
      (∀ u ∈ Ico u₃ u₄, ∀ r ∈ Icc r₁ r₂, gluedLeafFamily χ u r < gluedLeafFamily χ u₄ r) ∧
      ∃ U ∈ 𝓝ˢ ({u₃, u₄} ×ˢ Icc r₁ r₂ ∪ Icc u₃ u₄ ×ˢ {r₂}),
        ContDiffOn ℝ ∞ (Function.uncurry (gluedLeafFamily χ)) U ∧
        ∀ x ∈ U, 0 < deriv (fun u' ↦ gluedLeafFamily χ u' x.2) x.1 := by
  have hδ : 0 < δ := by linarith [hℓ₃.1, hℓ₃.2]
  have h1 : (1 : ℝ) ∈ Icc (-8 * δ) 1 := ⟨by linarith, le_rfl⟩
  have hsub : Icc r₁ r₂ ⊆ Ioi δ := fun r hr ↦ hr₁.trans_le hr.1
  filter_upwards [self_mem_nhdsWithin, eventually_isConvexShapeAt_gluedLeafFamily hδ.le
    ((hχ 1 h1).of_le (by simp)) hconv hstd hr₁] with u₄ (hu₄ : 1 < u₄) hconv₄
  have hlow : ∀ u ∈ Icc u₃ u₄, -64 * δ ^ 2 ≤ u := fun u hu ↦ hu₃.1.le.trans hu.1
  refine ⟨fun x hx ↦ contDiffAt_gluedLeafFamily hδ.le
      (fun ℓ hℓ ↦ (hχ ℓ hℓ).of_le (by simp)) (hlow _ hx.1) (hsub hx.2),
    fun x hx ↦ hconv₄ x.1 ⟨hlow _ hx.1, hx.1.2⟩ x.2 hx.2.1, fun k hk ↦ ?_, fun u hu r hr ↦ ?_, ?_⟩
  · exact (continuousOn_iteratedDeriv_gluedLeafFamily hδ.le hr₁ (hcont k hk)
      ((hχ 1 h1).of_le (by simp))).mono
      (prod_mono (Icc_subset_Icc_left hu₃.1.le) subset_rfl)
  · exact gluedLeafFamily_lt hδ.le htop hu₄ ⟨hu₃.1.le.trans hu.1, hu.2⟩ (hsub hr)
  · obtain ⟨U, hUo, hU, hUχ, hUpos⟩ := exists_isOpen_gluedLeafFamily (hχ 1 h1) hstd hℓ₃ hV hVχ hpos
    refine ⟨U ∩ Ioi (-64 * δ ^ 2) ×ˢ univ, (hUo.inter (isOpen_Ioi.prod isOpen_univ)).mem_nhdsSet.2
      ?_, hUχ.mono inter_subset_left, fun x hx ↦ hUpos x hx.1 hx.2.1.out.le⟩
    rintro ⟨u, r⟩ (⟨rfl | rfl, hx2⟩ | ⟨hx1, rfl⟩)
    · exact ⟨hU (Or.inl (Or.inl ⟨⟨hu₃.1.le, hu₃.2⟩, hr₁.trans_le hx2.1⟩)), hu₃.1, trivial⟩
    · have h : 1 < u := hu₄
      exact ⟨hU (Or.inl (Or.inr ⟨h, hr₁.trans_le hx2.1⟩)),
        (by nlinarith [sq_nonneg δ] : -64 * δ ^ 2 < u), trivial⟩
    · exact ⟨hU (Or.inr ⟨hu₃.1.trans_le hx1.1, max_lt hr₂ (hr₁.trans_le hr)⟩),
        hu₃.1.trans_le hx1.1, trivial⟩

end SymplecticGeometry

end
