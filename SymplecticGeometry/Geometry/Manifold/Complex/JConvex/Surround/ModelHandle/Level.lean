/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ShapeFoliation.Level

import SymplecticGeometry.Analysis.Calculus.ContDiff.Blend
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SurroundFamily

/-!
# The level function of the `i`-convex model handle

The level function glued from the leaves of `Surround/ModelHandle/Basic.lean` on the outside of
the leaf `1`, its level `-1`, its values near the cylinder, the function of Cieliebak and
Eliashberg's Theorem 4.2 (i)–(iii) for the standard complex structure on `ℂᵏ × ℂᵐ` without its
plurisubharmonic clause, and Theorem 4.2 (i)–(iii) itself.

## The glued level

* `SymplecticGeometry.glueShapeLevel H g χ θ`: below the height `θ`, the blend
  `(1 - χ ∘ L) * H + (χ ∘ L) * L` of a level function `H` of the leaves with `L = 64 t - s`;
  from `θ` on, `g t - s`. `SymplecticGeometry.glueShapeLevel_of_lt` and
  `SymplecticGeometry.glueShapeLevel_of_le` give the two branches, and the
  `glueShapeLevel_eventuallyEq_…` lemmas the function it agrees with near a point in each case.
* `SymplecticGeometry.shapeLevel_eq_of_standardLeaf`: on the closed quadrant, a level function
  of the leaves is `L` wherever the label `s - 64 t` is that of a standard leaf, since such a
  point lies on that leaf.
* `SymplecticGeometry.contDiffAt_shapeLevel_of_le_of_le`: the clauses of a level function `H`
  of the leaves hold between two leaves, at a point that `existsUnique_cylinderLeaf_sq_eq` puts
  on a leaf. `SymplecticGeometry.contDiffAt_one_sub_comp_mul_add_comp_mul_shapeLevel`: they hold
  for the blend of `H` with `L` in a band of standard leaves, where `H` and `L` agree on the
  quadrant, so that the blend lemmas of `SymplecticGeometry/Analysis/Calculus/ContDiff/Blend.lean`
  and `SymplecticGeometry.IsLeviPosShapeLevelAt.one_sub_mul_add_mul` apply.
* `SymplecticGeometry.contDiffAt_glueShapeLevel`: for the leaves of
  `exists_shapeFoliation_cylinder`, their level function `H` of
  `exists_contDiff_shapeLevel_overR_overS`, a `g` of
  `eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici` that is `64 t` up to `t₀`, a cutoff
  `χ` that switches from `0` to `1` along a band of standard leaves and `γ ² < θ < t₀`, the glued
  function is smooth at each point of the closed quadrant on or above a leaf `v ∈ (u', u₂)`, or
  above `θ`, with `∂/∂t > 0`, `∂/∂s ≤ 0` and Levi-positive levels. Near such a point it is
  `g t - s`; or `H`, between the leaves `v` and `u'`; or, in the band, the blend of `H` with
  `L`. At the height `θ`, both formulas are `L` nearby, by the standard leaves where `γ ² ≤ t`.

## The level `-1`

* `SymplecticGeometry.cylinderLeaf_sq_eq_or_lt`: over each `s ≥ 0`, a leaf `v ∈ [-64 δ ², u₂]`
  is either standard, at the height `(s - v) / 64` with `v ≤ s`, or below the height `γ ²`,
  with `s < 64 γ ² + v`. On the axis it lies at or below the leaf `-64 δ ²`, at the height
  `δ ² < γ ²`, as every leaf past `-64 δ ²` does
  (`SymplecticGeometry.cylinderLeaf_apply_zero_sq_lt_sq`). So, by
  `SymplecticGeometry.cylinderLeaf_sq_le_iff` and `SymplecticGeometry.cylinderLeaf_sq_eq_iff`,
  where `γ ² ≤ t` the leaf `v` and its closed outside are the line `s = 64 t + v` and the
  half-plane `s ≤ 64 t + v`. For `v = 1`, this is where the two pieces of `Σ''` in the proof of
  Theorem 4.2, the leaf `1` below `θ` and the level `-1` of `g t - s` from `θ` on, meet, at
  heights up to `t₀`.
* `SymplecticGeometry.neg_le_glueShapeLevel_and_lt_neg_iff_and_eq_neg_iff`: on the closed
  outside of a leaf `v` up to the height `t₀`, the glued level is at least `-v`, and for each
  leaf `w ∈ (u', v]` it is below `-w` exactly strictly below the leaf `w`, and `-w` exactly on
  it. Below `θ` and past the band it is `-u` for the leaf `u ∈ [u', v]` through the point
  (`SymplecticGeometry.existsUnique_cylinderLeaf_sq_eq_of_deriv_neg`); in and before the band it
  is `64 t - s ≥ -u' > -w`, at a point strictly above the leaf `w`; from `θ` on it is
  `64 t - s`, and the leaves `v` and `w` there are the lines `s = 64 t + v` and `s = 64 t + w`.

## The closed outside of `Σ''`

* `SymplecticGeometry.modelHandleShapeExterior`: the closed outside of `Σ''` in the shape
  coordinates `(s, t)`, given by a leaf, a height `t₁` and a function `G`, with
  `SymplecticGeometry.mem_modelHandleShapeExterior` and
  `SymplecticGeometry.isClosed_modelHandleShapeExterior`: it is closed when the leaf is
  continuous on `[0, ∞)` and `G` is continuous.
* `SymplecticGeometry.modelHandleShapeHypersurface`: the hypersurface `Σ''` itself in the shape
  coordinates, the same data with equalities in place of the inequalities, with
  `SymplecticGeometry.mem_modelHandleShapeHypersurface`; it lies in the closed outside
  (`SymplecticGeometry.modelHandleShapeHypersurface_subset_modelHandleShapeExterior`).
* `SymplecticGeometry.modelHandleExterior`: the preimage `Ωext` of the closed outside under
  `shape`, with `SymplecticGeometry.mem_modelHandleExterior` and
  `SymplecticGeometry.isClosed_modelHandleExterior`. The leaf `1` is continuous on `[0, ∞)`, by
  `continuousOn_Ici_of_sq_eq_comp_sq` (`Analysis/SpecialFunctions/Sqrt.lean`), since near the
  axis it is `√(T 1 (R ²))`.
* `SymplecticGeometry.cylinderLeaf_one_sq_le_of_mem_exterior` and
  `SymplecticGeometry.glueShapeLevel_eq_neg_one_iff_of_mem_exterior`: the statements of the
  level `-1` on the closed outside of `Σ''`, the leaf `1` up to `t₀` and then the graph
  `s = g t + 1`. A point of it up to `t₀` is on or above the leaf `1`, and the glued level is
  `-1` there exactly on `Σ''`.
* `SymplecticGeometry.mem_modelHandleShapeExterior_iff_cylinderLeaf_one_sq_le`: up to `t₀`, the
  closed outside of `Σ''` is the closed outside of the leaf `1`.

## Near the cylinder

* `SymplecticGeometry.glueShapeLevel_eq_glueShapeLevel_zero_snd`: where the leaves `u ∈ [u₁, v]`
  are constant in `R` on `[0, 1]`, on the part `s ≤ 1`, `t ≤ ρ u₁ 0 ²` of the closed outside of
  the leaf `v` the glued level is `H`, and its value at a point is its value at the point of the
  axis at the same height `t`: both lie on the same leaf, at the height `ρ u 0 ²`.
* `SymplecticGeometry.exists_mem_Ico_cylinderLeaf_eq_apply_zero`: such a label `u₁' ∈ [0, 1)`
  for the leaves of `SymplecticGeometry.exists_shapeFoliation_cylinder`, whose leaf crosses the
  axis between the leaf `1` and the height `δ ²`.

## The level function on the closed outside of `Σ''`

* `SymplecticGeometry.exists_modelHandle_exterior_level`: Theorem 4.2 (i)–(iii) of the book for
  the function alone, without the strict plurisubharmonicity of `g ∘ Ψ` on compact sets. Its
  hypersurface `Σ''` is the leaf `1` up to a height `t₁`, then the graph `s = G t + 1`; the
  leaves are stated with every property of `SymplecticGeometry.exists_shapeFoliation_cylinder`
  for a `γ'` with `γ' ² < t₁`, so that later steps can use what the leaf `1` is. On
  the closed outside of `Σ''` the function `Ψ = glueShapeLevel H G χ θ ∘ shape` is smooth with
  the signs of the book, Levi-positive on its levels, equal to `a t - s` from `γ ²` on, `-1`
  exactly on `Σ''`, and a function of `t` alone near the cylinder. The data are chosen in this
  order: `t₁ = t₀` and `G` from
  `SymplecticGeometry.eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici`, then `γ'` and
  `θ` with `γ' ² < θ < t₀`, then `δ` and the leaves of
  `SymplecticGeometry.exists_shapeFoliation_cylinder` for `γ'`, then the band `u'' < u'` of the
  cutoff `χ`, below the label `-64 δ₁ ²` of the leaf through the axis at the height `δ₁ ²`
  (`SymplecticGeometry.exists_mem_Ico_cylinderLeaf_eq_apply_zero`), with `χ` from
  `Real.exists_contDiff_monotone_eqOn_zero_Iic_deriv_pos_Ioo`. The clauses at a point come from
  `SymplecticGeometry.contDiffAt_glueShapeLevel`,
  `SymplecticGeometry.glueShapeLevel_eq_neg_one_iff_of_mem_exterior` and
  `SymplecticGeometry.glueShapeLevel_eq_glueShapeLevel_zero_snd`.

## The model handle outside `Σ''`

* `SymplecticGeometry.exists_modelHandle_exterior`: Theorem 4.2 (i)–(iii) of the book, with
  `Σ''` for the book's `Σ`. It adds two things to `exists_modelHandle_exterior_level`. The first
  is a convex shape `χ` as in Theorem 4.1 but standard of slope `64`, so the shape of that
  theorem for `a = 64`: the top leaf `χ 1` of
  `SymplecticGeometry.exists_convexShapeFamily_surround` at the same `δ`. Its `Σ` agrees with the
  leaf `1` on `{γ ² ≤ t}`. The second is the strict plurisubharmonicity of `g ∘ Ψ` on
  `Ωext ∩ K` for compact `K` and convex enough `g`, from the Levi clause by
  `SymplecticGeometry.exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact`
  (`JConvex/Hypersurface.lean`), since `Ωext ∩ K` is compact. The book's `Σ` has a corner of
  class `C^{1,1}` where its Struwe curve meets the cylinder `r = δ`, so it is not a level of a
  function with nonzero gradient there. `Σ''` is the level `-1` of `Ψ`, where `∂H/∂t > 0`; the
  leaf `1` that it follows up to `t₁` and `Σ` are both the line `s = 64 t + 1` where `γ ² ≤ t`.
  See `ERRATA.md`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Real Set Filter Topology TauCeti
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

/-! ### The glued level on the outside of the leaf `1` -/

/-- The level function of the model handle near the cylinder, glued from a level function `H`
of the leaves, the function `L = 64 t - s` and a function `g t - s`: below the height `θ` it is
the blend `(1 - χ ∘ L) * H + (χ ∘ L) * L`, and from `θ` on it is `g t - s`. -/
noncomputable def glueShapeLevel (H : ℝ × ℝ → ℝ) (g χ : ℝ → ℝ) (θ : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.2 < θ then (1 - χ (64 * q.2 - q.1)) * H q + χ (64 * q.2 - q.1) * (64 * q.2 - q.1)
  else g q.2 - q.1

theorem glueShapeLevel_def (H : ℝ × ℝ → ℝ) (g χ : ℝ → ℝ) (θ : ℝ) (q : ℝ × ℝ) :
    glueShapeLevel H g χ θ q =
      if q.2 < θ then (1 - χ (64 * q.2 - q.1)) * H q + χ (64 * q.2 - q.1) * (64 * q.2 - q.1)
      else g q.2 - q.1 :=
  (rfl)

/-- Below the height `θ`, the glued level is the blend of `H` and `L = 64 t - s`. -/
theorem glueShapeLevel_of_lt (H : ℝ × ℝ → ℝ) (g χ : ℝ → ℝ) {θ : ℝ} {q : ℝ × ℝ}
    (hq : q.2 < θ) :
    glueShapeLevel H g χ θ q =
      (1 - χ (64 * q.2 - q.1)) * H q + χ (64 * q.2 - q.1) * (64 * q.2 - q.1) := by
  simp only [glueShapeLevel_def, hq, ↓reduceIte]

/-- From the height `θ` on, the glued level is `g t - s`. -/
theorem glueShapeLevel_of_le (H : ℝ × ℝ → ℝ) (g χ : ℝ → ℝ) {θ : ℝ} {q : ℝ × ℝ}
    (hq : θ ≤ q.2) : glueShapeLevel H g χ θ q = g q.2 - q.1 := by
  simp only [glueShapeLevel_def, hq.not_gt, ↓reduceIte]

/-- Below the height `θ`, the glued level agrees near `q` with the blend of `H` and
`L = 64 t - s`. -/
theorem glueShapeLevel_eventuallyEq_of_lt (H : ℝ × ℝ → ℝ) (g χ : ℝ → ℝ) {θ : ℝ} {q : ℝ × ℝ}
    (hq : q.2 < θ) :
    glueShapeLevel H g χ θ =ᶠ[𝓝 q]
      fun z ↦ (1 - χ (64 * z.2 - z.1)) * H z + χ (64 * z.2 - z.1) * (64 * z.2 - z.1) := by
  filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const hq] with z hz
    using glueShapeLevel_of_lt H g χ hz

/-- Below the height `θ`, where `L = 64 t - s < a` and the cutoff `χ` is `0` on `Iic a`, the
glued level agrees with `H` near `q`. -/
theorem glueShapeLevel_eventuallyEq_of_lt_of_lt (H : ℝ × ℝ → ℝ) (g : ℝ → ℝ) {χ : ℝ → ℝ}
    {θ a : ℝ} {q : ℝ × ℝ} (hχ₀ : EqOn χ 0 (Iic a)) (hq : q.2 < θ) (hL : 64 * q.2 - q.1 < a) :
    glueShapeLevel H g χ θ =ᶠ[𝓝 q] H := by
  filter_upwards [glueShapeLevel_eventuallyEq_of_lt H g χ hq,
    (by fun_prop : Continuous fun z : ℝ × ℝ ↦ 64 * z.2 - z.1).continuousAt.eventually_lt
      continuousAt_const hL] with z hz hLz
  rw [hz, hχ₀ (mem_Iic.2 hLz.le)]
  simp

/-- Below the height `t₀` up to which `g = 64 t`, where `b < L = 64 t - s` and the cutoff `χ`
is `1` on `Ici b`, the glued level agrees with `g t - s` near `q`. -/
theorem glueShapeLevel_eventuallyEq_sub_of_lt_of_lt (H : ℝ × ℝ → ℝ) {g χ : ℝ → ℝ}
    {θ t₀ b : ℝ} {q : ℝ × ℝ} (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀))
    (hχ₁ : EqOn χ 1 (Ici b)) (hq : q.2 < t₀) (hL : b < 64 * q.2 - q.1) :
    glueShapeLevel H g χ θ =ᶠ[𝓝 q] fun z ↦ g z.2 - z.1 := by
  filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const hq,
    continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun z : ℝ × ℝ ↦ 64 * z.2 - z.1).continuousAt hL] with z hz hLz
  rcases lt_or_ge z.2 θ with hzθ | hzθ
  · rw [glueShapeLevel_of_lt H g χ hzθ, hχ₁ (mem_Ici.2 hLz.le), hg₆₄ (mem_Iic.2 hz.le)]
    simp
  · exact glueShapeLevel_of_le H g χ hzθ

/-- Above the height `θ`, the glued level agrees with `g t - s` near `q`. -/
theorem glueShapeLevel_eventuallyEq_sub_of_lt (H : ℝ × ℝ → ℝ) (g χ : ℝ → ℝ) {θ : ℝ}
    {q : ℝ × ℝ} (hq : θ < q.2) : glueShapeLevel H g χ θ =ᶠ[𝓝 q] fun z ↦ g z.2 - z.1 := by
  filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt hq] with z hz
    using glueShapeLevel_of_le H g χ hz.le

/-- On a standard leaf `ρ R = √(R ^ 2 - u) / 8`, the point over `s ≥ u`, `s ≥ 0`, has
`t = ρ (√s) ^ 2 = (s - u) / 64`. -/
theorem sq_apply_sqrt_eq_of_standardLeaf {ρ : ℝ → ℝ} {u s : ℝ}
    (hρ : ρ √s = √(√s ^ 2 - u) / 8) (hs : 0 ≤ s) (hu : u ≤ s) :
    ρ √s ^ 2 = (s - u) / 64 := by
  rw [hρ, div_pow, Real.sq_sqrt hs, Real.sq_sqrt (by linarith)]
  norm_num

/-- **The leaves above the leaf `-64 δ ²` on the axis.** Write `u₀ = -64 δ ²`. Let the leaves
`r = ρ u R`, `u ∈ Icc u₀ u₂`, be positive with `∂ρ/∂u < 0` at `R > 0`, with
`ρ u 0 ^ 2 = T u 0` and `∂T/∂u < 0`, and let the leaves `u ∈ Icc u₀ (u₀ + ε)`, `0 ≤ ε`, be the
standard leaves `ρ u R = √(R ^ 2 - u) / 8`. Then each leaf `u ∈ Ioc u₀ u₂` crosses the axis
below the height `δ ²` of the leaf `u₀`. -/
theorem cylinderLeaf_apply_zero_sq_lt_sq {δ u₂ ε u : ℝ} {ρ T : ℝ → ℝ → ℝ} (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hu : u ∈ Ioc (-64 * δ ^ 2) u₂) :
    ρ u 0 ^ 2 < δ ^ 2 := by
  have hu₀ : ρ (-64 * δ ^ 2) √0 ^ 2 = δ ^ 2 := by
    rw [sq_apply_sqrt_eq_of_standardLeaf (hstd₀ _ ⟨le_rfl, by linarith⟩ _ (Real.sqrt_nonneg 0))
      le_rfl (by nlinarith [sq_nonneg δ])]
    ring
  have h : ρ u √0 ^ 2 < ρ (-64 * δ ^ 2) √0 ^ 2 :=
    strictAntiOn_cylinderLeaf_sq_of_deriv_neg hpos hρu hρT hTu le_rfl
      ⟨le_rfl, hu.1.le.trans hu.2⟩ (Ioc_subset_Icc_self hu) hu.1
  rw [Real.sqrt_zero] at h hu₀
  rwa [hu₀] at h

/-- **The level of the leaves is `64 t - s` on the standard leaves.** Let `H` be `-u` at the
points `(R ², ρ u R ²)`, `R ≥ 0`, of the leaves `u ∈ Icc u₀ u₂`, where the leaves `u ≤ u₀ + ε`
are the standard leaves `ρ u R = √(R ² - u) / 8`, and so is every leaf at the heights where
`γ ≤ ρ u R` or `64 γ ² + u ≤ R ²`. Let `q` be a point of the closed quadrant whose label
`u = s - 64 t` lies in `Icc u₀ u₂`, with `u ≤ u₀ + ε` or `γ ² ≤ t`. Then `q` lies on the leaf
`u`, so `H q = 64 t - s`. -/
theorem shapeLevel_eq_of_standardLeaf {ρ : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {γ u₀ u₂ ε : ℝ}
    (hH : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hstd₀ : ∀ u ∈ Icc u₀ (u₀ + ε), ∀ R, 0 ≤ R → ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hu : q.1 - 64 * q.2 ∈ Icc u₀ u₂)
    (hstd' : q.1 - 64 * q.2 ≤ u₀ + ε ∨ γ ^ 2 ≤ q.2) :
    H q = 64 * q.2 - q.1 := by
  set u := q.1 - 64 * q.2 with hu_def
  have hR := Real.sqrt_nonneg q.1
  have hRsq : √q.1 ^ 2 = q.1 := Real.sq_sqrt hq₁
  have hρ : ρ u √q.1 = √(√q.1 ^ 2 - u) / 8 := by
    rcases hstd' with h | h
    · exact hstd₀ u ⟨hu.1, h⟩ _ hR
    · exact hstd u hu _ hR (Or.inr (by rw [hRsq, hu_def]; linarith))
  have hρsq : ρ u √q.1 ^ 2 = q.2 := by
    rw [sq_apply_sqrt_eq_of_standardLeaf hρ hq₁ (by rw [hu_def]; linarith), hu_def]
    ring
  rw [apply_eq_neg_of_cylinderLeaf_sq_eq (hH u hu) hq₁ hρsq, hu_def]
  ring

/-- **The level of the leaves between two leaves.** Let the leaves `r = ρ u R`,
`u ∈ Icc u₀ u₂`, be positive with `∂ρ/∂u < 0` at `R > 0`, with `ρ u 0 ^ 2 = T u 0` and
`∂T/∂u < 0`, as `SymplecticGeometry.cylinderLeaf_pos_and_deriv_neg_of_overR_overS` gives for
the leaves of `SymplecticGeometry.exists_contDiff_shapeLevel_overR_overS`, and let `H` be smooth
with `∂H/∂t > 0`, `∂H/∂s ≤ 0` and Levi-positive levels on the leaves `u ∈ Ioo u₀ u₂`. Then `H`
has these properties at each point `q` of the closed quadrant between the leaf `w` and a leaf
`v ≤ w`, with `u₀ < v` and `w < u₂`, since `q` lies on a leaf `u ∈ Icc v w`. -/
theorem contDiffAt_shapeLevel_of_le_of_le {ρ T : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    {u₀ u₂ v w : ℝ} {q : ℝ × ℝ}
    (hpos : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc u₀ u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc u₀ u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hH : ∀ u ∈ Ioo u₀ u₂, ∀ R, 0 ≤ R →
      ContDiffAt ℝ ∞ H (R ^ 2, ρ u R ^ 2) ∧ 0 < fderiv ℝ H (R ^ 2, ρ u R ^ 2) (0, 1) ∧
        fderiv ℝ H (R ^ 2, ρ u R ^ 2) (1, 0) ≤ 0 ∧
        IsLeviPosShapeLevelAt H (R ^ 2, ρ u R ^ 2))
    (hv : u₀ < v) (hw : w < u₂) (hvw : v ≤ w) (hq₁ : 0 ≤ q.1) (hq : ρ w √q.1 ^ 2 ≤ q.2)
    (hq' : q.2 ≤ ρ v √q.1 ^ 2) :
    ContDiffAt ℝ ∞ H q ∧ 0 < fderiv ℝ H q (0, 1) ∧ fderiv ℝ H q (1, 0) ≤ 0 ∧
      IsLeviPosShapeLevelAt H q := by
  obtain ⟨u, ⟨hu, hut⟩, -⟩ :=
    existsUnique_cylinderLeaf_sq_eq_of_deriv_neg hpos hρu hρT hTu hv.le hw.le hvw hq₁ ⟨hq, hq'⟩
  have := hH u ⟨hv.trans_le hu.1, hu.2.trans_lt hw⟩ _ (Real.sqrt_nonneg q.1)
  rwa [mk_sq_sqrt_eq_of_cylinderLeaf_sq_eq hq₁ hut] at this

/-- **The blend in the band of standard leaves.** Let `H` be a level function of the leaves
`r = ρ u R`, `u ∈ Icc u₀ u₂`, that are standard for `u ≤ u₀ + ε`, and smooth on the leaves
`u ∈ Ioo u₀ u₂`. At a point `q` of the
closed quadrant with label `u₀ < s - 64 t < min (u₀ + ε) u₂`, `H` agrees with `L = 64 t - s` on
the quadrant near `q`, so for `χ` smooth at `L q` the blend `(1 - χ ∘ L) * H + (χ ∘ L) * L` is
smooth at `q`, with the derivatives `64` in `t` and `-1` in `s` of `L`, and Levi-positive levels
over `q`. -/
theorem contDiffAt_one_sub_comp_mul_add_comp_mul_shapeLevel {ρ : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    {χ : ℝ → ℝ} {γ u₀ u₂ ε : ℝ}
    (hH₀ : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hH : ∀ u ∈ Ioo u₀ u₂, ∀ R, 0 ≤ R → ContDiffAt ℝ ∞ H (R ^ 2, ρ u R ^ 2))
    (hstd₀ : ∀ u ∈ Icc u₀ (u₀ + ε), ∀ R, 0 ≤ R → ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    {q : ℝ × ℝ} (hχ : ContDiffAt ℝ ∞ χ (64 * q.2 - q.1)) (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2)
    (hu₀ : u₀ < q.1 - 64 * q.2) (hu₀ε : q.1 - 64 * q.2 < u₀ + ε)
    (hu₂ : q.1 - 64 * q.2 < u₂) :
    ContDiffAt ℝ ∞
        (fun z ↦ (1 - χ (64 * z.2 - z.1)) * H z + χ (64 * z.2 - z.1) * (64 * z.2 - z.1)) q ∧
      0 < fderiv ℝ
        (fun z ↦ (1 - χ (64 * z.2 - z.1)) * H z + χ (64 * z.2 - z.1) * (64 * z.2 - z.1)) q
        (0, 1) ∧
      fderiv ℝ
        (fun z ↦ (1 - χ (64 * z.2 - z.1)) * H z + χ (64 * z.2 - z.1) * (64 * z.2 - z.1)) q
        (1, 0) ≤ 0 ∧
      IsLeviPosShapeLevelAt
        (fun z ↦ (1 - χ (64 * z.2 - z.1)) * H z + χ (64 * z.2 - z.1) * (64 * z.2 - z.1)) q := by
  set L : ℝ × ℝ → ℝ := fun z ↦ 64 * z.2 - z.1 with hL_def
  have hLc : ContDiff ℝ ∞ L := by fun_prop
  have hLa := hLc.continuous.continuousAt (x := q)
  have hHL : H =ᶠ[𝓝[Ici 0 ×ˢ Ici 0] q] L := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hLa.eventually_lt continuousAt_const (show L q < -u₀ by linarith)),
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt hLa
        (show -(u₀ + ε) < L q by linarith)),
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt hLa
        (show -u₂ < L q by linarith))] with z hz h₁ h₂ h₃
    simp only [hL_def] at h₁ h₂ h₃ ⊢
    exact shapeLevel_eq_of_standardLeaf hH₀ hstd₀ hstd hz.1 hz.2
      ⟨by linarith, by linarith⟩ (Or.inl (by linarith))
  set u := q.1 - 64 * q.2 with hu_def
  have hρq : ρ u √q.1 ^ 2 = q.2 := by
    rw [sq_apply_sqrt_eq_of_standardLeaf (hstd₀ u ⟨hu₀.le, hu₀ε.le⟩ _ (Real.sqrt_nonneg q.1))
      hq₁ (by rw [hu_def]; linarith), hu_def]
    ring
  have hHc := hH u ⟨hu₀, hu₂⟩ _ (Real.sqrt_nonneg q.1)
  rw [mk_sq_sqrt_eq_of_cylinderLeaf_sq_eq hq₁ hρq] at hHc
  have hU : UniqueDiffWithinAt ℝ (Ici (0 : ℝ) ×ˢ Ici 0) q :=
    (uniqueDiffOn_Ici 0 _ hq₁).prod (uniqueDiffOn_Ici 0 _ hq₂)
  have h64 : DifferentiableAt ℝ (fun t : ℝ ↦ 64 * t) q.2 := by fun_prop
  rw [fderiv_one_sub_mul_add_mul_of_eventuallyEq_nhdsWithin (w := fun z ↦ χ (L z))
    (hHc.differentiableAt (by simp)) (hLc.differentiable (by simp) q)
    ((hχ.comp q hLc.contDiffAt).differentiableAt (by simp)) hHL hU]
  refine ⟨hHc.one_sub_comp_mul_add_comp_mul hLc.contDiffAt hχ, ?_, ?_,
    IsLeviPosShapeLevelAt.one_sub_mul_add_mul ?_ hHL _⟩
  · rw [fderiv_sub_fst_apply_zero_one h64]
    simp
  · rw [fderiv_sub_fst_apply_one_zero h64]
    norm_num
  · exact isLeviPosShapeLevelAt_sub_fst (g := fun t ↦ 64 * t) (by fun_prop)
      (by simp [iteratedDeriv_succ])

/-- At a point `q` with `s > 0`, label `s - 64 t ∈ Ioo u₀ u₂` and height strictly between `γ ²`
and `t₀`, up to which `g = 64 t`, the leaves are standard nearby, so the glued level agrees near
`q` with `g t - s`: below `θ` both `H` and the blend are `L = 64 t - s`. -/
theorem glueShapeLevel_eventuallyEq_sub_of_standardLeaf {ρ : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    {g χ : ℝ → ℝ} {γ u₀ u₂ ε θ t₀ : ℝ}
    (hH₀ : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hstd₀ : ∀ u ∈ Icc u₀ (u₀ + ε), ∀ R, 0 ≤ R → ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀)) {q : ℝ × ℝ} (hq₁ : 0 < q.1)
    (hγ : γ ^ 2 < q.2) (ht₀ : q.2 < t₀) (hu₀ : u₀ < q.1 - 64 * q.2)
    (hu₂ : q.1 - 64 * q.2 < u₂) :
    glueShapeLevel H g χ θ =ᶠ[𝓝 q] fun z ↦ g z.2 - z.1 := by
  have hsnd := continuous_snd.continuousAt (x := q)
  have hLa := (by fun_prop : Continuous fun z : ℝ × ℝ ↦ 64 * z.2 - z.1).continuousAt (x := q)
  filter_upwards [hsnd.eventually_lt continuousAt_const ht₀,
    continuousAt_const.eventually_lt hsnd hγ,
    continuousAt_const.eventually_lt continuous_fst.continuousAt hq₁,
    hLa.eventually_lt continuousAt_const (show 64 * q.2 - q.1 < -u₀ by linarith),
    continuousAt_const.eventually_lt hLa (show -u₂ < 64 * q.2 - q.1 by linarith)]
    with z hzt hzγ hz₁ hz₂ hz₃
  rcases lt_or_ge z.2 θ with hzθ | hzθ
  · rw [glueShapeLevel_of_lt H g χ hzθ, shapeLevel_eq_of_standardLeaf hH₀ hstd₀ hstd hz₁.le
      ((sq_nonneg γ).trans hzγ.le) ⟨by linarith, by linarith⟩ (Or.inr hzγ.le),
      hg₆₄ (mem_Iic.2 hzt.le)]
    ring
  · exact glueShapeLevel_of_le H g χ hzθ

/-- **A leaf over a height `s`.** Write `u₀ = -64 δ ²`, with `0 < δ < γ`, and let the
leaves `r = ρ u R`, `u ∈ Icc u₀ u₂`, be positive with `∂ρ/∂u < 0` at `R > 0`, with
`ρ u 0 ^ 2 = T u 0` and `∂T/∂u < 0`, standard for `u ≤ u₀ + ε` with `0 ≤ ε`, and standard
where `γ ≤ ρ u R` or `64 γ ² + u ≤ R ²`. Then for each leaf `v ∈ Icc u₀ u₂` and each `s ≥ 0`,
either `v ≤ s` and the leaf `v` is standard over `s`, at the height
`ρ v √s ^ 2 = (s - v) / 64`, or it is below the height `γ ²` over `s`, and
`s < 64 γ ² + v`. -/
theorem cylinderLeaf_sq_eq_or_lt {γ δ u₂ ε v s : ℝ} {ρ T : ℝ → ℝ → ℝ} (hδ : 0 < δ)
    (hδγ : δ < γ) (hv : v ∈ Icc (-64 * δ ^ 2) u₂) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8) (hs : 0 ≤ s) :
    (v ≤ s ∧ ρ v √s ^ 2 = (s - v) / 64) ∨ (ρ v √s ^ 2 < γ ^ 2 ∧ s < 64 * γ ^ 2 + v) := by
  by_cases hc : γ ≤ ρ v √s ∨ 64 * γ ^ 2 + v ≤ √s ^ 2
  · have hρ := hstd v hv _ (Real.sqrt_nonneg s) hc
    have hvs : v ≤ s := by
      by_contra h
      push Not at h
      rw [hρ, Real.sq_sqrt hs, Real.sqrt_eq_zero_of_nonpos (by linarith)] at hc
      rcases hc with hc | hc
      · linarith
      · nlinarith
    exact Or.inl ⟨hvs, sq_apply_sqrt_eq_of_standardLeaf hρ hs hvs⟩
  push Not at hc
  obtain ⟨hc₁, hc₂⟩ := hc
  rw [Real.sq_sqrt hs] at hc₂
  refine Or.inr ⟨?_, hc₂⟩
  have hγδ : δ ^ 2 < γ ^ 2 := pow_lt_pow_left₀ hδγ hδ.le two_ne_zero
  rcases hs.eq_or_lt with rfl | hs'
  · -- On the axis, the leaf `v` is at or below the height `δ ²` of the leaf `u₀`.
    rcases hv.1.eq_or_lt with hv₀ | hv₀
    · rw [← hv₀, sq_apply_sqrt_eq_of_standardLeaf
        (hstd₀ _ ⟨le_rfl, by linarith⟩ _ (Real.sqrt_nonneg 0)) le_rfl (by nlinarith)]
      linarith
    · rw [Real.sqrt_zero]
      exact (cylinderLeaf_apply_zero_sq_lt_sq hε hpos hρu hρT hTu hstd₀ ⟨hv₀, hv.2⟩).trans hγδ
  · exact pow_lt_pow_left₀ hc₁ (hpos v hv _ (Real.sqrt_pos.2 hs')).le two_ne_zero

/-- **The closed outside of a leaf above the height `γ ²`.** For leaves
as in `SymplecticGeometry.cylinderLeaf_sq_eq_or_lt` and a leaf `v ∈ Icc u₀ u₂`, a point `q`
with `0 ≤ s` and `γ ² ≤ t` is on or above the leaf `v` exactly when `s ≤ 64 t + v`. -/
theorem cylinderLeaf_sq_le_iff {γ δ u₂ ε v : ℝ} {ρ T : ℝ → ℝ → ℝ} (hδ : 0 < δ)
    (hδγ : δ < γ) (hv : v ∈ Icc (-64 * δ ^ 2) u₂) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : γ ^ 2 ≤ q.2) :
    ρ v √q.1 ^ 2 ≤ q.2 ↔ q.1 ≤ 64 * q.2 + v := by
  rcases cylinderLeaf_sq_eq_or_lt hδ hδγ hv hε hpos hρu hρT hTu hstd₀ hstd hq₁ with
    ⟨-, h⟩ | ⟨h₁, h₂⟩
  · rw [h]
    constructor <;> intro <;> linarith
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- **A leaf above the height `γ ²` is a line.** For leaves as in
`SymplecticGeometry.cylinderLeaf_sq_eq_or_lt` and a leaf `v ∈ Icc u₀ u₂`, a point `q` with
`0 ≤ s` and `γ ² ≤ t` is on the leaf `v` exactly when `s = 64 t + v`. -/
theorem cylinderLeaf_sq_eq_iff {γ δ u₂ ε v : ℝ} {ρ T : ℝ → ℝ → ℝ} (hδ : 0 < δ)
    (hδγ : δ < γ) (hv : v ∈ Icc (-64 * δ ^ 2) u₂) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : γ ^ 2 ≤ q.2) :
    ρ v √q.1 ^ 2 = q.2 ↔ q.1 = 64 * q.2 + v := by
  rcases cylinderLeaf_sq_eq_or_lt hδ hδγ hv hε hpos hρu hρT hTu hstd₀ hstd hq₁ with
    ⟨-, h⟩ | ⟨h₁, h₂⟩
  · rw [h]
    constructor <;> intro <;> linarith
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- **The glued level on the outside of a leaf.** Write `u₀ = -64 δ ²`, with
`0 < δ < γ`. Let the leaves `r = ρ u R`, `u ∈ Icc u₀ u₂`, be positive with
`∂ρ/∂u < 0` at `R > 0`, with `ρ u 0 ^ 2 = T u 0` and `∂T/∂u < 0` at `s = 0`, standard
(`ρ u R = √(R ² - u) / 8`) for `u ≤ u₀ + ε` and wherever `γ ≤ ρ u R` or `64 γ ² + u ≤ R ²`, as
`SymplecticGeometry.exists_shapeFoliation_cylinder` gives them through
`SymplecticGeometry.cylinderLeaf_pos_and_deriv_neg_of_overR_overS`. Let `H` be a level function of
the leaves with the clauses of
`SymplecticGeometry.exists_contDiff_shapeLevel_overR_overS`. Let `g` be smooth, `64 t` up to
`t₀`, with `1 < g' t + 2 min (g'' t, 0) t` for `t ≥ 0`, as
`SymplecticGeometry.eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici` gives it. Let
`u₀ < u'' < u' < u₀ + ε`, let `χ` be smooth, `0` on `Iic (-u')` and `1` on
`Ici (-u'')`, and let `γ ² < θ < t₀`. Then at each point `q` of the closed quadrant that is on
or above a leaf `v` with `u' < v < u₂`, or strictly above the height `θ`, the glued function
`SymplecticGeometry.glueShapeLevel H g χ θ` is smooth, with `∂/∂t > 0` and `∂/∂s ≤ 0`, and its
levels over `q` are Levi-positive. -/
theorem contDiffAt_glueShapeLevel {γ δ u₂ ε t₀ θ u' u'' v : ℝ} {ρ T : ℝ → ℝ → ℝ}
    {H : ℝ × ℝ → ℝ} {g χ : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hvu₂ : v < u₂)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hH₀ : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hH : ∀ u ∈ Ioo (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      ContDiffAt ℝ ∞ H (R ^ 2, ρ u R ^ 2) ∧ 0 < fderiv ℝ H (R ^ 2, ρ u R ^ 2) (0, 1) ∧
        fderiv ℝ H (R ^ 2, ρ u R ^ 2) (1, 0) ≤ 0 ∧
        IsLeviPosShapeLevelAt H (R ^ 2, ρ u R ^ 2))
    (hg : ContDiff ℝ ∞ g) (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀))
    (hg' : ∀ t, 0 ≤ t → 1 < deriv g t + 2 * min (iteratedDeriv 2 g t) 0 * t)
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : EqOn χ 0 (Iic (-u'))) (hχ₁ : EqOn χ 1 (Ici (-u'')))
    (hu'' : -64 * δ ^ 2 < u'') (hu''u' : u'' < u') (hu'ε : u' < -64 * δ ^ 2 + ε)
    (hu'v : u' < v) (hθ : γ ^ 2 < θ) (hθt₀ : θ < t₀)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hq : ρ v √q.1 ^ 2 ≤ q.2 ∨ θ < q.2) :
    ContDiffAt ℝ ∞ (glueShapeLevel H g χ θ) q ∧
      0 < fderiv ℝ (glueShapeLevel H g χ θ) q (0, 1) ∧
      fderiv ℝ (glueShapeLevel H g χ θ) q (1, 0) ≤ 0 ∧
      IsLeviPosShapeLevelAt (glueShapeLevel H g χ θ) q := by
  set F := glueShapeLevel H g χ θ
  -- The four clauses pass to `F` from a function that agrees with it near `q`.
  have hT : ∀ G : ℝ × ℝ → ℝ, F =ᶠ[𝓝 q] G →
      ContDiffAt ℝ ∞ G q ∧ 0 < fderiv ℝ G q (0, 1) ∧ fderiv ℝ G q (1, 0) ≤ 0 ∧
        IsLeviPosShapeLevelAt G q →
      ContDiffAt ℝ ∞ F q ∧ 0 < fderiv ℝ F q (0, 1) ∧ fderiv ℝ F q (1, 0) ≤ 0 ∧
        IsLeviPosShapeLevelAt F q := fun G h ⟨hc, hd₁, hd₂, hl⟩ ↦ by
    rw [h.fderiv_eq]
    exact ⟨hc.congr_of_eventuallyEq h, hd₁, hd₂, hl.congr_of_eventuallyEq h⟩
  -- They hold where `F` agrees with `g t - s` near `q`.
  have hG : F =ᶠ[𝓝 q] (fun z ↦ g z.2 - z.1) →
      ContDiffAt ℝ ∞ F q ∧ 0 < fderiv ℝ F q (0, 1) ∧ fderiv ℝ F q (1, 0) ≤ 0 ∧
        IsLeviPosShapeLevelAt F q := fun h ↦ by
    have hgq := hg' q.2 hq₂
    have : 2 * min (iteratedDeriv 2 g q.2) 0 * q.2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right (iteratedDeriv 2 g q.2) 0]) hq₂
    have hgd := hg.differentiable (by simp) q.2
    refine hT _ h ⟨((hg.comp contDiff_snd).sub contDiff_fst).contDiffAt, ?_, ?_,
      isLeviPosShapeLevelAt_sub_fst (hg.contDiffAt.of_le (by norm_num)) hgq⟩
    · rw [fderiv_sub_fst_apply_zero_one hgd]
      linarith
    · rw [fderiv_sub_fst_apply_one_zero hgd]
      norm_num
  have hγδ : δ ^ 2 < γ ^ 2 := pow_lt_pow_left₀ hδγ hδ.le two_ne_zero
  rcases lt_or_ge θ q.2 with hgt | hle
  · -- Above `θ`, `F = g t - s`.
    exact hG (glueShapeLevel_eventuallyEq_sub_of_lt H g χ hgt)
  replace hq := hq.resolve_right hle.not_gt
  rcases hle.lt_or_eq with hlt | heq
  · rcases lt_or_ge (64 * q.2 - q.1) (-u') with hL | hL
    · -- Past the band, `F = H`, and `q` lies between the leaves `v` and `u'`.
      refine hT H (glueShapeLevel_eventuallyEq_of_lt_of_lt H g hχ₀ hlt hL)
        (contDiffAt_shapeLevel_of_le_of_le hpos hρu hρT hTu hH (by linarith) hvu₂ hu'v.le hq₁ hq
          ?_)
      rw [sq_apply_sqrt_eq_of_standardLeaf
        (hstd₀ u' ⟨by linarith, hu'ε.le⟩ _ (Real.sqrt_nonneg q.1)) hq₁ (by linarith)]
      linarith
    rcases le_or_gt (64 * q.2 - q.1) (-u'') with hL' | hL'
    · -- In the band, `F` is the blend of `H` and `L = 64 t - s`.
      exact hT _ (glueShapeLevel_eventuallyEq_of_lt H g χ hlt)
        (contDiffAt_one_sub_comp_mul_add_comp_mul_shapeLevel hH₀ (fun u hu R hR ↦ (hH u hu R hR).1)
          hstd₀ hstd hχ.contDiffAt hq₁ hq₂ (by linarith) (by linarith) (by linarith))
    · -- Before the band, `F = L = g t - s`.
      exact hG (glueShapeLevel_eventuallyEq_sub_of_lt_of_lt H hg₆₄ hχ₁ (hlt.trans hθt₀) hL')
  · rcases lt_or_ge (-u'') (64 * q.2 - q.1) with hL | hL
    · exact hG (glueShapeLevel_eventuallyEq_sub_of_lt_of_lt H hg₆₄ hχ₁ (heq.trans_lt hθt₀) hL)
    · -- At the height `θ` and in or past the band, the leaves are standard near `q`, as
      -- `γ ² < t` there, and `q` lies below the leaf `v`.
      have hs : 0 < q.1 := by nlinarith
      have h₁ : q.1 - 64 * q.2 ≤ v := by
        have := (cylinderLeaf_sq_le_iff hδ hδγ ⟨by linarith, hvu₂.le⟩ (by linarith) hpos hρu hρT
          hTu hstd₀ hstd hq₁ (heq ▸ hθ.le)).1 hq
        linarith
      exact hG (glueShapeLevel_eventuallyEq_sub_of_standardLeaf hH₀ hstd₀ hstd hg₆₄ hs
        (heq ▸ hθ) (heq.trans_lt hθt₀) (by linarith) (by linarith))

/-- **The glued level on the outside of a leaf.** For leaves `ρ` as in
`SymplecticGeometry.cylinderLeaf_sq_eq_or_lt`, their level function `H`, equal to `-u` on the
leaf `u`, the function `g`, equal to `64 t` up to `t₀`, and a cutoff `χ`, `0` up to `-u'` and
`1` from `-u''` on, with `u₀ < u'' < u' < u₀ + ε` and `γ ² < θ`, let `u' < w ≤ v ≤ u₂`. At
each point `q` of the closed quadrant with `t ≤ t₀` on or above the leaf `v`, the glued level
`SymplecticGeometry.glueShapeLevel H g χ θ` is at least `-v`; it is less than `-w` exactly
strictly below the leaf `w`, and `-w` exactly on the leaf `w`. -/
theorem neg_le_glueShapeLevel_and_lt_neg_iff_and_eq_neg_iff {γ δ u₂ ε t₀ θ u' u'' v w : ℝ}
    {ρ T : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {g χ : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hvu₂ : v ≤ u₂)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hH₀ : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀))
    (hχ₀ : EqOn χ 0 (Iic (-u'))) (hχ₁ : EqOn χ 1 (Ici (-u'')))
    (hu'' : -64 * δ ^ 2 < u'') (hu''u' : u'' < u') (hu'ε : u' < -64 * δ ^ 2 + ε)
    (hu'w : u' < w) (hwv : w ≤ v) (hθ : γ ^ 2 < θ)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (ht₀ : q.2 ≤ t₀) (hq : ρ v √q.1 ^ 2 ≤ q.2) :
    -v ≤ glueShapeLevel H g χ θ q ∧
      (glueShapeLevel H g χ θ q < -w ↔ q.2 < ρ w √q.1 ^ 2) ∧
      (glueShapeLevel H g χ θ q = -w ↔ ρ w √q.1 ^ 2 = q.2) := by
  have hδ₀ : -64 * δ ^ 2 < 0 := by nlinarith
  have hA := strictAntiOn_cylinderLeaf_sq_of_deriv_neg hpos hρu hρT hTu hq₁
  have hw : w ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, hwv.trans hvu₂⟩
  rcases lt_or_ge q.2 θ with hlt | hge
  · rcases lt_or_ge (64 * q.2 - q.1) (-u') with hL | hL
    · -- Past the band, the glued level is `H q = -u` for the leaf `u ∈ Icc u' v` through `q`.
      rw [(glueShapeLevel_eventuallyEq_of_lt_of_lt H g hχ₀ hlt hL).eq_of_nhds]
      have hq' : q.2 ≤ ρ u' √q.1 ^ 2 := by
        rw [sq_apply_sqrt_eq_of_standardLeaf
          (hstd₀ u' ⟨by linarith, hu'ε.le⟩ _ (Real.sqrt_nonneg q.1)) hq₁ (by linarith)]
        linarith
      obtain ⟨u, ⟨hu, hut⟩, -⟩ := existsUnique_cylinderLeaf_sq_eq_of_deriv_neg hpos hρu hρT
        hTu (by linarith) hvu₂ (hu'w.le.trans hwv) hq₁ ⟨hq, hq'⟩
      have hu' : u ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith [hu.1], hu.2.trans hvu₂⟩
      rw [apply_eq_neg_of_cylinderLeaf_sq_eq (hH₀ u hu') hq₁ hut]
      refine ⟨by linarith [hu.2], ?_, ?_⟩
      · rw [← hut, hA.lt_iff_gt hu' hw, neg_lt_neg_iff]
      · rw [← hut, hA.injOn.eq_iff hw hu', neg_inj, eq_comm]
    · -- In and before the band, the glued level is `64 t - s ≥ -u' > -w`, and `q` lies above
      -- the standard leaf `v' = max (s - 64 t) u₀ < w`, so strictly above the leaf `w`.
      have hF : glueShapeLevel H g χ θ q = 64 * q.2 - q.1 := by
        rw [glueShapeLevel_of_lt H g χ hlt]
        rcases le_or_gt (64 * q.2 - q.1) (-u'') with hL' | hL'
        · rw [shapeLevel_eq_of_standardLeaf hH₀ hstd₀ hstd hq₁ hq₂ ⟨by linarith, by linarith⟩
            (Or.inl (by linarith))]
          ring
        · rw [hχ₁ (mem_Ici.2 hL'.le), Pi.one_apply]
          ring
      set v' := max (q.1 - 64 * q.2) (-64 * δ ^ 2)
      have hv'₁ : q.1 - 64 * q.2 ≤ v' := le_max_left _ _
      have hv' : v' ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε) :=
        ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
      have hv'w : v' < w := max_lt (by linarith) (by linarith)
      have hρv' := sq_apply_sqrt_eq_of_standardLeaf (hstd₀ v' hv' _ (Real.sqrt_nonneg q.1)) hq₁
        (max_le (by linarith) (by linarith))
      have h := hA ⟨hv'.1, by linarith [hw.2]⟩ hw hv'w
      simp only at h
      rw [hF]
      refine ⟨by linarith, ⟨fun h' ↦ by linarith, fun h' ↦ by linarith⟩,
        ⟨fun h' ↦ by linarith, fun h' ↦ by linarith⟩⟩
  · -- From `θ` on, the glued level is `64 t - s`, and the leaves `v` and `w` are the lines
    -- `s = 64 t + v` and `s = 64 t + w`.
    have hε : 0 ≤ ε := by linarith
    have hγt : γ ^ 2 ≤ q.2 := by linarith
    rw [glueShapeLevel_of_le H g χ hge, hg₆₄ (mem_Iic.2 ht₀)]
    have hv := (cylinderLeaf_sq_le_iff hδ hδγ ⟨by linarith [hw.1], hvu₂⟩ hε hpos hρu hρT hTu hstd₀
      hstd hq₁ hγt).1 hq
    have hwle := cylinderLeaf_sq_le_iff hδ hδγ hw hε hpos hρu hρT hTu hstd₀ hstd hq₁ hγt
    have hweq := cylinderLeaf_sq_eq_iff hδ hδγ hw hε hpos hρu hρT hTu hstd₀ hstd hq₁ hγt
    refine ⟨by linarith, ⟨fun h ↦ lt_of_not_ge fun h' ↦ ?_, fun h ↦ ?_⟩,
      ⟨fun h ↦ hweq.2 (by linarith), fun h ↦ by linarith [hweq.1 h]⟩⟩
    · linarith [hwle.1 h']
    · by_contra h'
      exact (hwle.2 (by linarith)).not_gt h

/-! ### The closed outside of `Σ''` -/

/-- The closed outside of the hypersurface `Σ''` of the model handle in the shape coordinates
`(s, t)`, for a leaf `ρ₁`, a height `t₁` and a function `G`: the points with `t ≤ t₁` and
`ρ₁ √s ≤ √t`, or with `t₁ ≤ t` and `s ≤ G t + 1`. -/
def modelHandleShapeExterior (ρ₁ : ℝ → ℝ) (t₁ : ℝ) (G : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 ≤ t₁ ∧ ρ₁ √q.1 ≤ √q.2 ∨ t₁ ≤ q.2 ∧ q.1 ≤ G q.2 + 1}

@[simp]
theorem mem_modelHandleShapeExterior {ρ₁ G : ℝ → ℝ} {t₁ : ℝ} {q : ℝ × ℝ} :
    q ∈ modelHandleShapeExterior ρ₁ t₁ G ↔
      q.2 ≤ t₁ ∧ ρ₁ √q.1 ≤ √q.2 ∨ t₁ ≤ q.2 ∧ q.1 ≤ G q.2 + 1 :=
  Iff.rfl

/-- The closed outside of `Σ''` in the shape coordinates is closed when the leaf `ρ₁` is
continuous on `[0, ∞)` and `G` is continuous. -/
theorem isClosed_modelHandleShapeExterior {ρ₁ G : ℝ → ℝ} {t₁ : ℝ}
    (hρ : ContinuousOn ρ₁ (Ici 0)) (hG : Continuous G) :
    IsClosed (modelHandleShapeExterior ρ₁ t₁ G) := by
  have hρ' : Continuous fun x ↦ ρ₁ √x :=
    hρ.comp_continuous Real.continuous_sqrt fun x ↦ Real.sqrt_nonneg x
  exact ((isClosed_le continuous_snd continuous_const).inter
    (isClosed_le (hρ'.comp continuous_fst) continuous_snd.sqrt)).union
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_fst ((hG.comp continuous_snd).add continuous_const)))

/-- The hypersurface `Σ''` of the model handle in the shape coordinates `(s, t)`, for a leaf
`ρ₁`, a height `t₁` and a function `G`: the points with `t ≤ t₁` and `ρ₁ √s = √t`, or with
`t₁ ≤ t` and `s = G t + 1`. -/
def modelHandleShapeHypersurface (ρ₁ : ℝ → ℝ) (t₁ : ℝ) (G : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 ≤ t₁ ∧ ρ₁ √q.1 = √q.2 ∨ t₁ ≤ q.2 ∧ q.1 = G q.2 + 1}

@[simp]
theorem mem_modelHandleShapeHypersurface {ρ₁ G : ℝ → ℝ} {t₁ : ℝ} {q : ℝ × ℝ} :
    q ∈ modelHandleShapeHypersurface ρ₁ t₁ G ↔
      q.2 ≤ t₁ ∧ ρ₁ √q.1 = √q.2 ∨ t₁ ≤ q.2 ∧ q.1 = G q.2 + 1 :=
  Iff.rfl

/-- `Σ''` lies in its closed outside, in the shape coordinates. -/
theorem modelHandleShapeHypersurface_subset_modelHandleShapeExterior {ρ₁ G : ℝ → ℝ} {t₁ : ℝ} :
    modelHandleShapeHypersurface ρ₁ t₁ G ⊆ modelHandleShapeExterior ρ₁ t₁ G := by
  rintro q (⟨h, h'⟩ | ⟨h, h'⟩)
  · exact Or.inl ⟨h, h'.le⟩
  · exact Or.inr ⟨h, h'.le⟩

/-- The closed outside `Ωext` of the hypersurface `Σ''` of the model handle, for a leaf `ρ₁`, a
height `t₁` and a function `G`: the points `p` whose shape coordinates lie in
`SymplecticGeometry.modelHandleShapeExterior ρ₁ t₁ G`. -/
noncomputable def modelHandleExterior (k m : ℕ) (ρ₁ : ℝ → ℝ) (t₁ : ℝ) (G : ℝ → ℝ) :
    Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
  shape ⁻¹' modelHandleShapeExterior ρ₁ t₁ G

theorem modelHandleExterior_def (k m : ℕ) (ρ₁ : ℝ → ℝ) (t₁ : ℝ) (G : ℝ → ℝ) :
    modelHandleExterior k m ρ₁ t₁ G = shape ⁻¹' modelHandleShapeExterior ρ₁ t₁ G :=
  (rfl)

@[simp]
theorem mem_modelHandleExterior {ρ₁ G : ℝ → ℝ} {t₁ : ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    p ∈ modelHandleExterior k m ρ₁ t₁ G ↔ shape p ∈ modelHandleShapeExterior ρ₁ t₁ G :=
  Iff.rfl

/-- The closed outside of `Σ''` is closed when the leaf `ρ₁` is continuous on `[0, ∞)` and `G`
is continuous. -/
theorem isClosed_modelHandleExterior {ρ₁ G : ℝ → ℝ} {t₁ : ℝ} (hρ : ContinuousOn ρ₁ (Ici 0))
    (hG : Continuous G) : IsClosed (modelHandleExterior k m ρ₁ t₁ G) := by
  rw [modelHandleExterior_def]
  exact (isClosed_modelHandleShapeExterior hρ hG).preimage continuous_shape

/-- **On the closed outside of `Σ''` up to `t₀`, a point is on or above the leaf `1`.** For
leaves as in `SymplecticGeometry.cylinderLeaf_sq_eq_or_lt` and `g` equal to `64 t` up to
`t₀ ≥ γ ²`, let `q` be a point of the closed quadrant with `0 ≤ ρ 1 √s`, and with `t ≤ t₀` and
`ρ 1 √s ≤ √t`, or with `t₀ ≤ t` and `s ≤ g t + 1`. If `t ≤ t₀`, then `ρ 1 √s ² ≤ t`. -/
theorem cylinderLeaf_one_sq_le_of_mem_exterior {γ δ u₂ ε t₀ : ℝ} {ρ T : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hu₂ : 1 ≤ u₂) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀)) (hγt₀ : γ ^ 2 ≤ t₀)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hρq : 0 ≤ ρ 1 √q.1)
    (hq : q ∈ modelHandleShapeExterior (ρ 1) t₀ g) (ht : q.2 ≤ t₀) :
    ρ 1 √q.1 ^ 2 ≤ q.2 := by
  rcases mem_modelHandleShapeExterior.1 hq with ⟨-, h⟩ | ⟨h, h'⟩
  · exact (Real.le_sqrt hρq hq₂).1 h
  · rw [hg₆₄ (mem_Iic.2 ht)] at h'
    exact (cylinderLeaf_sq_le_iff hδ hδγ ⟨by nlinarith, hu₂⟩ hε hpos hρu hρT hTu hstd₀ hstd hq₁
      (by linarith)).2 h'

/-- **Up to `t₀`, the closed outside of `Σ''` is the closed outside of the leaf `1`.** For
leaves as in `SymplecticGeometry.cylinderLeaf_sq_eq_or_lt` and `g` equal to `64 t` up to
`t₀ ≥ γ ²`, a point `q` of the closed quadrant with `0 ≤ ρ 1 √s` and `t ≤ t₀` lies in
`SymplecticGeometry.modelHandleShapeExterior (ρ 1) t₀ g` exactly when `ρ 1 √s ² ≤ t`. -/
theorem mem_modelHandleShapeExterior_iff_cylinderLeaf_one_sq_le {γ δ u₂ ε t₀ : ℝ}
    {ρ T : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hu₂ : 1 ≤ u₂) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀)) (hγt₀ : γ ^ 2 ≤ t₀)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hρq : 0 ≤ ρ 1 √q.1) (ht : q.2 ≤ t₀) :
    q ∈ modelHandleShapeExterior (ρ 1) t₀ g ↔ ρ 1 √q.1 ^ 2 ≤ q.2 :=
  ⟨fun hq ↦ cylinderLeaf_one_sq_le_of_mem_exterior hδ hδγ hu₂ hε hpos hρu hρT hTu hstd₀ hstd
    hg₆₄ hγt₀ hq₁ hq₂ hρq hq ht,
    fun h ↦ mem_modelHandleShapeExterior.2 (Or.inl ⟨ht, (Real.le_sqrt hρq hq₂).2 h⟩)⟩

/-- **The level `-1` of the glued level on the closed outside of `Σ''`.** For the data of
`SymplecticGeometry.neg_le_glueShapeLevel_and_lt_neg_iff_and_eq_neg_iff` with `v = w = 1`
and `θ < t₀`, let `q` be a point of the closed quadrant with `0 ≤ ρ 1 √s`, and with
`t ≤ t₀` and `ρ 1 √s ≤ √t`, or with `t₀ ≤ t` and `s ≤ g t + 1`. Then the glued level
`SymplecticGeometry.glueShapeLevel H g χ θ` is `-1` at `q` exactly when `q` lies on
`Σ'' = SymplecticGeometry.modelHandleShapeHypersurface (ρ 1) t₀ g`: when `t ≤ t₀` and
`ρ 1 √s = √t`, or `t₀ ≤ t` and `s = g t + 1`. -/
theorem glueShapeLevel_eq_neg_one_iff_of_mem_exterior {γ δ u₂ ε t₀ θ u' u'' : ℝ}
    {ρ T : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {g χ : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hu₂ : 1 ≤ u₂)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hH₀ : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀))
    (hχ₀ : EqOn χ 0 (Iic (-u'))) (hχ₁ : EqOn χ 1 (Ici (-u'')))
    (hu'' : -64 * δ ^ 2 < u'') (hu''u' : u'' < u') (hu'ε : u' < -64 * δ ^ 2 + ε)
    (hu'₁ : u' < 1) (hθ : γ ^ 2 < θ) (hθt₀ : θ < t₀)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hρq : 0 ≤ ρ 1 √q.1)
    (hq : q ∈ modelHandleShapeExterior (ρ 1) t₀ g) :
    glueShapeLevel H g χ θ q = -1 ↔ q ∈ modelHandleShapeHypersurface (ρ 1) t₀ g := by
  have hε : 0 ≤ ε := by linarith
  rw [mem_modelHandleShapeHypersurface]
  rcases le_or_gt q.2 t₀ with ht | ht
  · -- Up to `t₀`, the level `-1` is the leaf `1`, which from `γ ²` on is `s = 64 t + 1`.
    rw [(neg_le_glueShapeLevel_and_lt_neg_iff_and_eq_neg_iff hδ hδγ hu₂ hpos hρu hρT hTu hstd₀
      hstd hH₀ hg₆₄ hχ₀ hχ₁ hu'' hu''u' hu'ε hu'₁ le_rfl hθ hq₁ hq₂ ht
      (cylinderLeaf_one_sq_le_of_mem_exterior hδ hδγ hu₂ hε hpos hρu hρT hTu hstd₀ hstd hg₆₄
        (by linarith) hq₁ hq₂ hρq hq ht)).2.2]
    constructor
    · intro h
      exact Or.inl ⟨ht, by rw [← h, Real.sqrt_sq hρq]⟩
    · rintro (⟨-, h⟩ | ⟨h, h'⟩)
      · rw [h, Real.sq_sqrt hq₂]
      · rw [hg₆₄ (mem_Iic.2 ht)] at h'
        exact (cylinderLeaf_sq_eq_iff hδ hδγ ⟨by nlinarith, hu₂⟩ hε hpos hρu hρT hTu hstd₀ hstd hq₁
          (by linarith)).2 h'
  · -- Above `t₀`, the glued level is `g t - s`.
    rw [glueShapeLevel_of_le H g χ (by linarith)]
    constructor
    · intro h
      exact Or.inr ⟨ht.le, by linarith⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> linarith

/-! ### The glued level near the cylinder -/

/-- **The glued level depends on `t` alone near the cylinder.** Let the leaves `r = ρ u R`,
`u ∈ Icc u₀ u₂`, be positive with `∂ρ/∂u < 0` at `R > 0`, with
`ρ u 0 ^ 2 = T u 0` and `∂T/∂u < 0`, let `H` be `-u` on the leaf `u`, and let the cutoff `χ` be
`0` on `Iic (-u')`. Let `u₀ ≤ u₁ ≤ v ≤ u₂`, let the leaves `u ∈ Icc u₁ v` be constant in `R`
on `Icc 0 1`, and let `u' < -64 ρ u₁ 0 ²` and `ρ u₁ 0 ² < θ`. Then at each point `q` with
`0 ≤ s ≤ 1` and `t ≤ ρ u₁ 0 ²` on or above the leaf `v`, the glued level
`SymplecticGeometry.glueShapeLevel H g χ θ` takes the same value as at the point `(0, t)` of the
axis. -/
theorem glueShapeLevel_eq_glueShapeLevel_zero_snd {u₀ u₁ u₂ v θ u' : ℝ} {ρ T : ℝ → ℝ → ℝ}
    {H : ℝ × ℝ → ℝ} {g χ : ℝ → ℝ}
    (hpos : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc u₀ u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc u₀ u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hH₀ : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hχ₀ : EqOn χ 0 (Iic (-u'))) (hu₀₁ : u₀ ≤ u₁) (hu₁ : u₁ ≤ v) (hu₂ : v ≤ u₂)
    (hconst : ∀ u ∈ Icc u₁ v, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0)
    (hu' : u' < -64 * ρ u₁ 0 ^ 2) (hθ : ρ u₁ 0 ^ 2 < θ)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hs : q.1 ≤ 1) (ht : q.2 ≤ ρ u₁ 0 ^ 2)
    (hq : ρ v √q.1 ^ 2 ≤ q.2) :
    glueShapeLevel H g χ θ q = glueShapeLevel H g χ θ (0, q.2) := by
  have hR : √q.1 ∈ Icc 0 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hs⟩
  -- The point `q` lies on a leaf `u ∈ Icc u₁ v`, which is at the height `t` over `Icc 0 1`.
  obtain ⟨u, ⟨hu, hut⟩, -⟩ := existsUnique_cylinderLeaf_sq_eq_of_deriv_neg hpos hρu hρT hTu
    hu₀₁ hu₂ hu₁ hq₁ ⟨hq, by rwa [hconst u₁ ⟨le_rfl, hu₁⟩ _ hR]⟩
  have hu₀₂ : u ∈ Icc u₀ u₂ := ⟨hu₀₁.trans hu.1, hu.2.trans hu₂⟩
  have hHq : H q = -u := apply_eq_neg_of_cylinderLeaf_sq_eq (hH₀ u hu₀₂) hq₁ hut
  have hH0 : H (0, q.2) = -u := by
    have := hH₀ u hu₀₂ 0 le_rfl
    rwa [← hconst u hu _ hR, hut, zero_pow two_ne_zero] at this
  -- At both points, `t < θ` and `L = 64 t - s < -u'`, so the glued level is `H`.
  have hlt : q.2 < θ := ht.trans_lt hθ
  rw [(glueShapeLevel_eventuallyEq_of_lt_of_lt H g hχ₀ hlt (by linarith)).eq_of_nhds,
    (glueShapeLevel_eventuallyEq_of_lt_of_lt H g hχ₀ (q := (0, q.2)) hlt
      (by simp only; linarith)).eq_of_nhds, hHq, hH0]

/-- **A top label whose leaf crosses the axis below the height `δ ²`.** Write `u₀ = -64 δ ²`,
with `0 < δ`. Let the leaves `r = ρ u R`, `u ∈ Icc u₀ u₂` with `1 ≤ u₂`, be positive with
`∂ρ/∂u < 0` at `R > 0`, with `ρ u 0 ^ 2 = T u 0` and `∂T/∂u < 0`, let the leaves
`u ∈ Icc u₀ (u₀ + ε)`, `0 ≤ ε`, be the standard leaves `ρ u R = √(R ² - u) / 8`, and let the leaves
`u ∈ Icc u₁ u₂`, for some `u₁ < 1`, be constant in `R` on `Icc 0 1`. Then there is a label
`u₁' ∈ Ico 0 1` whose leaves `u ∈ Icc u₁' u₂` are constant in `R` on `Icc 0 1`, with
`0 < ρ 1 0 < ρ u₁' 0` and `ρ u₁' 0 ² < δ ²`. -/
theorem exists_mem_Ico_cylinderLeaf_eq_apply_zero {δ u₁ u₂ ε : ℝ} {ρ T : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hu₂ : 1 ≤ u₂) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hu₁ : u₁ < 1) (hconst : ∀ u ∈ Icc u₁ u₂, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0) :
    ∃ u₁' ∈ Ico (0 : ℝ) 1, (∀ u ∈ Icc u₁' u₂, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0) ∧
      0 < ρ 1 0 ∧ ρ 1 0 < ρ u₁' 0 ∧ ρ u₁' 0 ^ 2 < δ ^ 2 := by
  have hδ₀ : -64 * δ ^ 2 < 0 := by nlinarith
  have hanti := strictAntiOn_cylinderLeaf_sq_of_deriv_neg hpos hρu hρT hTu le_rfl
  simp only [Real.sqrt_zero] at hanti
  set u₁' := max u₁ 0
  have hu₁'₀ : 0 ≤ u₁' := le_max_right _ _
  have hu₁'₁ : u₁' < 1 := max_lt hu₁ one_pos
  have hconst' : ∀ u ∈ Icc u₁' u₂, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0 :=
    fun u hu ↦ hconst u ⟨(le_max_left _ _).trans hu.1, hu.2⟩
  have hρ0 : ∀ u ∈ Icc u₁' 1, 0 < ρ u 0 := fun u hu ↦ by
    rw [← hconst' u ⟨hu.1, hu.2.trans hu₂⟩ 1 ⟨zero_le_one, le_rfl⟩]
    exact hpos u ⟨by linarith [hu.1], hu.2.trans hu₂⟩ 1 one_pos
  have h1 : (1 : ℝ) ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, hu₂⟩
  have hu₁'I : u₁' ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, by linarith⟩
  refine ⟨u₁', ⟨hu₁'₀, hu₁'₁⟩, hconst', hρ0 1 ⟨hu₁'₁.le, le_rfl⟩,
    lt_of_pow_lt_pow_left₀ 2 (hρ0 u₁' ⟨le_rfl, hu₁'₁.le⟩).le (hanti hu₁'I h1 hu₁'₁), ?_⟩
  exact cylinderLeaf_apply_zero_sq_lt_sq hε hpos hρu hρT hTu hstd₀ ⟨by linarith, hu₁'I.2⟩

/-! ### The level function on the closed outside of `Σ''` -/

/-- **The level function of the model handle on the closed outside of `Σ''`.** For `1 < a`,
`0 < γ` and every small `δ > 0`, there are `γ' > δ` and a height `t₁` with
`γ' ² < t₁ < γ ²`, leaves `ρ` with all the properties that
`SymplecticGeometry.exists_shapeFoliation_cylinder` gives for `γ'` at `δ`, among them
`0 < ρ 1 0 < δ`, a radius `δ₁ > ρ 1 0` with `δ₁ ² < t₁`, a smooth `G` equal to `64 t` up to
`t₁` and to `a t` from `γ ²` on, and a function `H` of the shape coordinates `(s, t)` with the
following properties. Write `Ωext = modelHandleExterior k m (ρ 1) t₁ G` for the set of the `p`
with `t ≤ t₁` and `ρ 1 √s ≤ √t`, or with `t₁ ≤ t` and `s ≤ G t + 1`, and `Σ''` for the set of
the `p` whose shape coordinates lie in `modelHandleShapeHypersurface (ρ 1) t₁ G`: those with
`t ≤ t₁` and `ρ 1 √s = √t`, or with `t₁ ≤ t` and `s = G t + 1`. At each `p ∈ Ωext`,
the function `H ∘ shape` is continuous at `p`; `H` is smooth at `shape p` with `∂H/∂t > 0` and
`∂H/∂s ≤ 0` there; the Levi form of `H ∘ shape` at `p` is positive on the complex tangencies of
its level;
`H ∘ shape` agrees with the model handle function `a t - s` if `γ ² ≤ t`; it is `-1` exactly
when `p ∈ Σ''`; and if `s ≤ 1` and `t ≤ δ₁ ²`, its value is that of `H` at the point `(0, t)`
of the axis. -/
theorem exists_modelHandle_exterior_level {a γ : ℝ} (ha : 1 < a) (hγ : 0 < γ) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ γ' t₁ : ℝ, 0 < γ' ∧ δ < γ' ∧ γ' ^ 2 < t₁ ∧ t₁ < γ ^ 2 ∧
      ∃ u₂ > 1, u₂ < 1 + γ' ∧ ∃ ε > 0, ∃ σ > 0, ∃ ρ T : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry ρ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R →
        IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧
          0 ≤ deriv (ρ u) R) ∧
      ContDiffOn ℝ ∞ (Function.uncurry T) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioo (-σ) σ) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → R ^ 2 < σ →
        ρ u R ^ 2 = T u (R ^ 2)) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ s ∈ Ico 0 σ, 0 < T u s ∧
        0 ≤ deriv (T u) s ∧
        deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
        deriv (fun u' ↦ T u' s) u < 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
        ρ u R = √(R ^ 2 - u) / 8) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
        (γ' ≤ ρ u R ∨ 64 * γ' ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8) ∧
      (∃ u₁ < 1, ∀ u ∈ Icc u₁ u₂, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0) ∧
      0 < ρ 1 0 ∧ ρ 1 0 < δ ∧
      ∃ δ₁ : ℝ, ρ 1 0 < δ₁ ∧ δ₁ ^ 2 < t₁ ∧
      ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ EqOn G (fun t ↦ 64 * t) (Iic t₁) ∧
        EqOn G (fun t ↦ a * t) (Ici (γ ^ 2)) ∧
      ∃ H : ℝ × ℝ → ℝ, ∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G,
        ContinuousAt (H ∘ shape) p ∧
        ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
        fderiv ℝ H (shape p) (1, 0) ≤ 0 ∧ IsLeviPosLevelAt (H ∘ shape) p ∧
        (γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 a p) ∧
        (H (shape p) = -1 ↔ shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G) ∧
        ((shape p).1 ≤ 1 → (shape p).2 ≤ δ₁ ^ 2 → H (shape p) = H (0, (shape p).2)) := by
  -- First the height `t₀ < γ ²` and the function `G`, then `γ'` and `θ` below `t₀`.
  obtain ⟨t₀, ⟨G, hG, hG₆₄, hGa, hG'⟩, ht₀, ht₀γ⟩ :=
    ((eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici ha (by norm_num : (1 : ℝ) < 64)
      (pow_pos hγ 2)).and (Ioo_mem_nhdsGT (pow_pos hγ 2))).exists
  set γ' := √(t₀ / 2)
  have hγ' : 0 < γ' := Real.sqrt_pos.2 (by linarith)
  have hγ't₀ : γ' ^ 2 = t₀ / 2 := Real.sq_sqrt (by linarith)
  set θ := 3 * t₀ / 4 with hθdef
  have hθ : γ' ^ 2 < θ := by linarith
  have hθt₀ : θ < t₀ := by linarith
  filter_upwards [exists_shapeFoliation_cylinder hγ', Ioo_mem_nhdsGT hγ'] with δ hδ' hδγ'
  obtain ⟨hδ, hδγ⟩ := hδγ'
  obtain ⟨u₂, hu₂, hu₂γ, ε, hε, σ, hσ, ρ, T, hρs, hρc, hTs, hρT, hTc, hstd₀, hstd,
    ⟨u₁, hu₁, hconst⟩, hρ1⟩ := hδ'
  obtain ⟨φ, hφ₀, hφ⟩ := exists_contDiff_shapeLevel_overR_overS hσ hρs hρc hTs hρT hTc
  obtain ⟨hpos, hρu, hρT₀, hTu⟩ := cylinderLeaf_pos_and_deriv_neg_of_overR_overS hσ hρc hρT hTc
  have hδ₀ : -64 * δ ^ 2 < 0 := by nlinarith
  have h1 : (1 : ℝ) ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, hu₂.le⟩
  -- The radius `δ₁ = ρ u₁' 0` of a top leaf constant near the axis lies between `ρ 1 0` and `δ`.
  obtain ⟨u₁', ⟨hu₁'₀, hu₁'₁⟩, hconst', hρ1pos, hδ₁, hδ₁δ⟩ :=
    exists_mem_Ico_cylinderLeaf_eq_apply_zero hδ hu₂.le hε.le hpos hρu hρT₀ hTu hstd₀ hu₁ hconst
  set δ₁ := ρ u₁' 0
  have hδγ' : δ ^ 2 < γ' ^ 2 := pow_lt_pow_left₀ hδγ hδ.le two_ne_zero
  -- The band of the cutoff: `u₀ < u'' < u' < min (u₀ + ε) 1`, with `u' < -64 δ₁ ²`.
  set w := min (min (-64 * δ ^ 2 + ε) 1) (-64 * δ₁ ^ 2)
  have hw : -64 * δ ^ 2 < w := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  set u' := (-64 * δ ^ 2 + w) / 2 with hu'def
  set u'' := (-64 * δ ^ 2 + u') / 2 with hu''def
  have hwε : w ≤ -64 * δ ^ 2 + ε := (min_le_left _ _).trans (min_le_left _ _)
  have hw₁ : w ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hwδ₁ : w ≤ -64 * δ₁ ^ 2 := min_le_right _ _
  have hu''u' : u'' < u' := by linarith
  obtain ⟨χ, hχs, -, -, hχ₀, hχ₁, -⟩ :=
    Real.exists_contDiff_monotone_eqOn_zero_Iic_deriv_pos_Ioo (neg_lt_neg hu''u') one_pos
  refine ⟨γ', t₀, hγ', hδγ, by linarith, ht₀γ, u₂, hu₂, hu₂γ, ε, hε, σ, hσ, ρ, T, hρs, hρc,
    hTs, hρT, hTc, hstd₀, hstd, ⟨u₁, hu₁, hconst⟩, hρ1pos, hρ1, δ₁, hδ₁, by linarith, G, hG,
    hG₆₄, hGa, glueShapeLevel φ G χ θ, fun p hp ↦ ?_⟩
  replace hp := mem_modelHandleExterior.1 hp
  have hq₁ := shape_fst_nonneg p
  have hq₂ := shape_snd_nonneg p
  have hρq : 0 ≤ ρ 1 √(shape p).1 := by
    rcases hq₁.eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero]
      exact hρ1pos.le
    · exact (hpos 1 h1 _ (Real.sqrt_pos.2 h)).le
  -- Up to `t₀`, the point is on or above the leaf `1`.
  have hin : (shape p).2 ≤ t₀ → ρ 1 √(shape p).1 ^ 2 ≤ (shape p).2 :=
    cylinderLeaf_one_sq_le_of_mem_exterior hδ hδγ hu₂.le hε.le hpos hρu hρT₀ hTu hstd₀ hstd
      hG₆₄ (by linarith) hq₁ hq₂ hρq hp
  have hq : ρ 1 √(shape p).1 ^ 2 ≤ (shape p).2 ∨ θ < (shape p).2 := by
    rcases le_or_gt (shape p).2 t₀ with ht | ht
    · exact Or.inl (hin ht)
    · exact Or.inr (by linarith)
  obtain ⟨hc, hd₁, hd₂, hl⟩ := contDiffAt_glueShapeLevel hδ hδγ hu₂ hpos hρu hρT₀ hTu hstd₀ hstd
    hφ₀ hφ hG hG₆₄ hG' hχs hχ₀ hχ₁ (by linarith) hu''u' (by linarith) (by linarith) hθ hθt₀ hq₁
    hq₂ hq
  refine ⟨hc.continuousAt.comp continuous_shape.continuousAt, hc, hd₁, hd₂,
    isLeviPosShapeLevelAt_iff.1 hl p rfl, fun ht ↦ ?_,
    glueShapeLevel_eq_neg_one_iff_of_mem_exterior hδ hδγ hu₂.le hpos hρu hρT₀ hTu hstd₀ hstd
      hφ₀ hG₆₄ hχ₀ hχ₁ (by linarith) hu''u' (by linarith) (by linarith) hθ hθt₀ hq₁ hq₂ hρq hp,
    fun hs ht ↦ ?_⟩
  · -- From `γ ²` on, the glued level is `G t - s = a t - s`.
    rw [glueShapeLevel_of_le φ G χ (by linarith), hGa (mem_Ici.2 ht), modelHandle_def]
    ring
  · -- Near the cylinder, the glued level depends on `t` alone.
    exact glueShapeLevel_eq_glueShapeLevel_zero_snd (g := G) (θ := θ) hpos hρu hρT₀ hTu hφ₀
      hχ₀ (by linarith) hu₁'₁.le hu₂.le (fun u hu ↦ hconst' u ⟨hu.1, hu.2.trans hu₂.le⟩)
      (by linarith) (by linarith) hq₁ hs (by linarith) (hin (by linarith))

/-- **The model handle outside `Σ''`** (Cieliebak–Eliashberg, Theorem 4.2 (i)–(iii), for the
standard complex structure, with the hypersurface `Σ''` in place of the book's `Σ`). For `1 < a`,
`0 < γ` and every small `δ > 0`: `δ < γ`; there is a shape `χ`, smooth on `(δ, ∞)` and continuous
on `[δ, ∞)`, an `i`-convex shape at every `r > δ`, equal to `√(64 r² + 1)` on `[γ, ∞)`, with
slope tending to `+∞` at `δ` and `1 < χ δ < 1 + γ`. So `χ` is a shape as in Theorem 4.1, but
standard of slope `64`: it is the shape of that theorem for `a = 64`, not for `a`. There are
leaves `ρ`, heights `t₁` and `δ₁`, a function `G` and a function `H` of the shape coordinates with
all the properties of `SymplecticGeometry.exists_modelHandle_exterior_level`, stated on the
closed outside `Ωext = modelHandleExterior k m (ρ 1) t₁ G` of `Σ''`. Moreover, for every compact
`K` there is `C ≥ 0` such that `g ∘ H ∘ shape` is strictly plurisubharmonic on `Ωext ∩ K` for
every `g` that is `C²` on the values of `H ∘ shape` there, with `0 < g'` and `C g' ≤ g''`.

The leaves and `χ` come from two separate constructions. Both the leaf `1` and the
hypersurface of `χ` are the line `s = 64 t + 1` where `γ ² ≤ t`, and the cylinder of the
leaf `1` has radius `ρ 1 0 < δ`, so it lies inside that of `χ`. -/
theorem exists_modelHandle_exterior {a γ : ℝ} (ha : 1 < a) (hγ : 0 < γ) :
    ∀ᶠ δ in 𝓝[>] 0, δ < γ ∧
      (∃ χ : ℝ → ℝ, ContDiffOn ℝ ∞ χ (Ioi δ) ∧ ContinuousOn χ (Ici δ) ∧
        (∀ r, δ < r → IsConvexShapeAt χ r) ∧ (∀ r, γ ≤ r → χ r = √(64 * r ^ 2 + 1)) ∧
        Tendsto (deriv χ) (𝓝[>] δ) atTop ∧ 1 < χ δ ∧ χ δ < 1 + γ) ∧
      ∃ γ' t₁ : ℝ, 0 < γ' ∧ δ < γ' ∧ γ' ^ 2 < t₁ ∧ t₁ < γ ^ 2 ∧
      ∃ u₂ > 1, u₂ < 1 + γ' ∧ ∃ ε > 0, ∃ σ > 0, ∃ ρ T : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry ρ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R →
        IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧
          0 ≤ deriv (ρ u) R) ∧
      ContDiffOn ℝ ∞ (Function.uncurry T) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioo (-σ) σ) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → R ^ 2 < σ →
        ρ u R ^ 2 = T u (R ^ 2)) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ s ∈ Ico 0 σ, 0 < T u s ∧
        0 ≤ deriv (T u) s ∧
        deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
        deriv (fun u' ↦ T u' s) u < 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
        ρ u R = √(R ^ 2 - u) / 8) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
        (γ' ≤ ρ u R ∨ 64 * γ' ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8) ∧
      (∃ u₁ < 1, ∀ u ∈ Icc u₁ u₂, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0) ∧
      0 < ρ 1 0 ∧ ρ 1 0 < δ ∧
      ∃ δ₁ : ℝ, ρ 1 0 < δ₁ ∧ δ₁ ^ 2 < t₁ ∧
      ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ EqOn G (fun t ↦ 64 * t) (Iic t₁) ∧
        EqOn G (fun t ↦ a * t) (Ici (γ ^ 2)) ∧
      ∃ H : ℝ × ℝ → ℝ, (∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G,
        ContinuousAt (H ∘ shape) p ∧
        ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
        fderiv ℝ H (shape p) (1, 0) ≤ 0 ∧ IsLeviPosLevelAt (H ∘ shape) p ∧
        (γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 a p) ∧
        (H (shape p) = -1 ↔ shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G) ∧
        ((shape p).1 ≤ 1 → (shape p).2 ≤ δ₁ ^ 2 → H (shape p) = H (0, (shape p).2))) ∧
      ∀ K : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)), IsCompact K →
        ∃ C, 0 ≤ C ∧ ∀ g : ℝ → ℝ,
          (∀ t ∈ (H ∘ shape) '' (modelHandleExterior k m (ρ 1) t₁ G ∩ K),
            ContDiffAt ℝ 2 g t) →
          (∀ t ∈ (H ∘ shape) '' (modelHandleExterior k m (ρ 1) t₁ G ∩ K), 0 < deriv g t) →
          (∀ t ∈ (H ∘ shape) '' (modelHandleExterior k m (ρ 1) t₁ G ∩ K),
            C * deriv g t ≤ iteratedDeriv 2 g t) →
          ∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G ∩ K,
            IsStrictlyPlurisubharmonicAt (g ∘ H ∘ shape) p := by
  filter_upwards [exists_modelHandle_exterior_level (k := k) (m := m) ha hγ,
    exists_convexShapeFamily_surround hγ 0, Ioo_mem_nhdsGT hγ] with δ hlev hfam hδγ
  obtain ⟨γ', t₁, hγ', hδγ', hγ't₁, ht₁γ, u₂, hu₂, hu₂γ, ε, hε, σ, hσ, ρ, T, hρs, hρc, hTs,
    hρT, hTc, hstd₀, hstd, hconst, hρ10, hρ1δ, δ₁, hδ₁, hδ₁t₁, G, hG, hG₆₄, hGa, H, hH⟩ := hlev
  obtain ⟨χ, -, hχs, hχc, -, hχconv, -, hχstd, -, -, hχt, -, -, hχ1, hχ1'⟩ := hfam
  have h1 : (1 : ℝ) ∈ Icc (-8 * δ) 1 := ⟨by linarith [hδγ.1], le_rfl⟩
  have h1' : (1 : ℝ) ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by nlinarith, hu₂.le⟩
  -- The closed outside of `Σ''` is closed, since the leaf `1` is continuous up to the axis.
  have hS : IsClosed (modelHandleExterior k m (ρ 1) t₁ G) :=
    isClosed_modelHandleExterior (continuousOn_Ici_of_sq_eq_comp_sq hσ
      (hρs.continuousOn.uncurry_left 1 h1')
      ((hTs.continuousOn.uncurry_left 1 h1').continuousAt (Ioo_mem_nhds (by linarith) hσ))
      (hρT 1 h1') fun R hR ↦ by
        rcases hR.eq_or_lt with rfl | hR
        · exact hρ10.le
        · exact (hρc 1 h1' R hR).1.pos_value.le) hG.continuous
  refine ⟨hδγ.2, ⟨χ 1, hχs 1 h1, hχc 1 h1, hχconv 1 h1,
    fun r hr ↦ by rw [hχstd 1 h1 r hr]; norm_num,
    hχt 1 h1, hχ1, hχ1'⟩, γ', t₁, hγ', hδγ', hγ't₁, ht₁γ, u₂, hu₂, hu₂γ, ε, hε, σ, hσ, ρ, T, hρs,
    hρc, hTs, hρT, hTc, hstd₀, hstd, hconst, hρ10, hρ1δ, δ₁, hδ₁, hδ₁t₁, G, hG, hG₆₄, hGa, H,
    hH, fun K hK ↦ ?_⟩
  -- On a compact set, the Levi clause gives a convex reparametrization.
  refine exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact (hK.inter_left hS) ?_ ?_
  all_goals
    intro p hp
    obtain ⟨-, hHs, -, -, hLevi, -⟩ := hH p hp.1
  · exact (hHs.of_le (by simp)).comp p contDiff_shape.contDiffAt
  · exact hLevi

end SymplecticGeometry

end
