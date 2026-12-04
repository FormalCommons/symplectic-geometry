/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm

/-!
# Smoothing the maximum of strictly plurisubharmonic functions

The maximum of two strictly plurisubharmonic functions on a complex manifold is not smooth where
they agree. Replacing it by the smoothed maximum `SymplecticGeometry.smoothedMax δ` keeps strict
plurisubharmonicity, and changes nothing where the two functions differ by at least `δ`.

Write `h = smoothedAbs δ`, so that `smoothedMax δ (f y) (g y) = (f + g + h ∘ (f - g)) / 2`. Since
`h` is convex, the Levi form of `h ∘ (f - g)` is at least `h'(f - g)` times that of `f - g`, so
twice the Levi form of the smoothed maximum is at least `(1 + h') L_f + (1 - h') L_g`. As
`|h'| ≤ 1`, both coefficients are nonnegative and their sum is `2`, so this is positive when
`L_f` and `L_g` are.

The gluing result: if `φ` is strictly plurisubharmonic on an open set `U`, and `ψ` on an open set
`V`, and near the points of `U` outside `V` the function `φ` exceeds `ψ` by at least `δ` (and
symmetrically near the points of `V` outside `U`), then the function equal to `φ` on `U \ V`, to
`ψ` on `V \ U` and to the smoothed maximum on `U ∩ V` is smooth and strictly plurisubharmonic on
`U ∪ V`. Typically `U` and `V` lie on the two sides of a hypersurface and overlap in a collar of
it, `φ` dominating on the side of `U` and `ψ` on the side of `V`.

## Main declarations

* `ContMDiffAt.smoothedMax`: the smoothed maximum of two `C^n` functions is `C^n`.
* `HasMFDerivAt.smoothedMax`, `MDifferentiableAt.mfderiv_smoothedMax`: the differential of the
  smoothed maximum is `w • df + (1 - w) • dg` with `w = (1 + smoothedSign δ (f x - g x)) / 2` in
  `[0, 1]`, the manifold form of `SymplecticGeometry.hasFDerivAt_smoothedMax_weighted`.
* `MDifferentiableAt.mvfderiv_smoothedMax`: the same formula for `mvfderiv`. It gives `df` where
  `g + δ ≤ f` and `dg` where `f + δ ≤ g` (`SymplecticGeometry.mvfderiv_smoothedMax_eq_left`,
  `SymplecticGeometry.mvfderiv_smoothedMax_eq_right`).
* `SymplecticGeometry.mem_criticalPoints_or_of_mem_criticalPoints_smoothedMax`: a critical point
  of the smoothed maximum is one of `f` where `g + δ ≤ f`, one of `g` where `f + δ ≤ g`, or a
  point with `|f - g| < δ` at which `dg = -μ • df` for some `μ > 0`.
* `SymplecticGeometry.contMDiff_piecewise_smoothedMax`: the function equal to `smoothedMax δ φ S`
  on an open set `D'` and to `S` off it, where `φ` is only `C^n` near the closure of `D'` and
  `φ + δ < S` on the frontier of `D'`, is `C^n`.
* `SymplecticGeometry.mem_criticalPoints_or_of_mem_criticalPoints_piecewise_smoothedMax`: a
  critical point of that function lies off `D'` and is one of `S`, near which the function is
  `S`, or lies in `D'` and is of one of the three kinds above.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.smoothedMax`: the smoothed maximum of two
  functions that are `C²` and strictly plurisubharmonic at `x` is strictly plurisubharmonic at
  `x`.
* `SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_glue`: gluing two strictly
  plurisubharmonic functions by a smoothed maximum where they overlap.
* `SymplecticGeometry.exists_isStrictlyPlurisubharmonicAt_glue`: its form on a complex normed
  space, for `φ` strictly plurisubharmonic everywhere and `ψ` on an open set.
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax` and
  `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_of_lt`: that
  glued function is strictly plurisubharmonic where `S` is, if `φ` is so on `D'`, and at the
  points of `D'` where `φ` is so and exceeds `S` by more than `δ`.
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_of_le`: if
  moreover `S` is strictly plurisubharmonic on `{S ≤ c}`, that glued function is so on its own
  sublevel set `{· ≤ c}`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 3, smoothing of maxima of `J`-convex functions.
  The case split for the critical points of a smoothed maximum follows the proof of Theorem 8.5.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

open SymplecticGeometry

section ContMDiff

variable {H : Type*} [TopologicalSpace H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞} {f g : M → ℝ} {x : M}

/-- The smoothed maximum of two functions that are `C^n` at `x` is `C^n` at `x`. -/
theorem ContMDiffAt.smoothedMax (hf : ContMDiffAt I 𝓘(ℝ) n f x) (hg : ContMDiffAt I 𝓘(ℝ) n g x)
    (δ : ℝ) : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ smoothedMax δ (f y) (g y)) x :=
  (contDiff_smoothedMax δ).comp_contMDiffAt (f := fun y ↦ (f y, g y)) (hf.prodMk_space hg)

/-- The smoothed maximum of two `C^n` functions is `C^n`. -/
theorem ContMDiff.smoothedMax (hf : ContMDiff I 𝓘(ℝ) n f) (hg : ContMDiff I 𝓘(ℝ) n g)
    (δ : ℝ) : ContMDiff I 𝓘(ℝ) n fun y ↦ smoothedMax δ (f y) (g y) :=
  fun x ↦ (hf x).smoothedMax (hg x) δ

/-- The manifold derivative of the smoothed maximum of two real functions, as a weighted average:
with `w = (1 + smoothedSign δ (f x - g x)) / 2`, which lies in `[0, 1]`
(`one_add_smoothedSign_div_two_mem_Icc`), it is `w • f' + (1 - w) • g'`. -/
theorem HasMFDerivAt.smoothedMax {f' g' : TangentSpace I x →L[ℝ] ℝ}
    (hf : HasMFDerivAt I 𝓘(ℝ) f x f') (hg : HasMFDerivAt I 𝓘(ℝ) g x g') (δ : ℝ) :
    HasMFDerivAt I 𝓘(ℝ) (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) x
      (((1 + smoothedSign δ (f x - g x)) / 2) • f' +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) • g') := by
  have hF := (hasFDerivAt_smoothedMax_weighted (δ := δ)
    (hasFDerivAt_fst (p := (f x, g x))) hasFDerivAt_snd).hasMFDerivAt
  rw [modelWithCornersSelf_prod] at hF
  refine (hF.comp x (hf.prodMk hg)).congr_mfderiv ?_
  -- The composite is typed through the tangent space of `ℝ × ℝ` at `(f x, g x)`, which is
  -- `ℝ × ℝ` only by definition, so no rewriting lemma applies to it; the two sides agree by
  -- unfolding.
  ext v
  rfl

/-- The manifold derivative of the smoothed maximum of two real functions differentiable at `x`:
with `w = (1 + smoothedSign δ (f x - g x)) / 2 ∈ [0, 1]`, it is
`w • mfderiv I 𝓘(ℝ) f x + (1 - w) • mfderiv I 𝓘(ℝ) g x`. -/
theorem MDifferentiableAt.mfderiv_smoothedMax (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (δ : ℝ) :
    (mfderiv I 𝓘(ℝ) (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) x :
      TangentSpace I x →L[ℝ] ℝ) =
      ((1 + smoothedSign δ (f x - g x)) / 2) • (by exact mfderiv I 𝓘(ℝ) f x) +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) • (by exact mfderiv I 𝓘(ℝ) g x) :=
  (hf.hasMFDerivAt.smoothedMax hg.hasMFDerivAt δ).mfderiv

/-- The derivative of the smoothed maximum of two real functions differentiable at `x`, read in
`ℝ`: with `w = (1 + smoothedSign δ (f x - g x)) / 2 ∈ [0, 1]`, it is
`w • mvfderiv I f x + (1 - w) • mvfderiv I g x`. -/
theorem MDifferentiableAt.mvfderiv_smoothedMax (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (δ : ℝ) :
    mvfderiv I (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) x =
      ((1 + smoothedSign δ (f x - g x)) / 2) • mvfderiv I f x +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) • mvfderiv I g x :=
  -- For a real-valued function, `mvfderiv` is `mfderiv` followed by the identification of the
  -- tangent space of `ℝ` with `ℝ`, which is the identity by definition. Rewriting with
  -- `mvfderiv_apply_eq_mfderiv_apply` does not get through the scalar multiples, whose types
  -- name different tangent spaces of `ℝ`, so the statement is checked by unfolding.
  hf.mfderiv_smoothedMax hg δ

namespace SymplecticGeometry

open TauCeti

variable {δ : ℝ}

/-- For `δ > 0`, where `g x + δ ≤ f x` the derivative of the smoothed maximum of `f` and `g` is
that of `f`. -/
theorem mvfderiv_smoothedMax_eq_left (hδ : 0 < δ) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (h : g x + δ ≤ f x) :
    mvfderiv I (fun y ↦ smoothedMax δ (f y) (g y)) x = mvfderiv I f x := by
  rw [hf.mvfderiv_smoothedMax hg δ, smoothedSign_of_le hδ (by linarith)]
  norm_num

/-- For `δ > 0`, where `f x + δ ≤ g x` the derivative of the smoothed maximum of `f` and `g` is
that of `g`. -/
theorem mvfderiv_smoothedMax_eq_right (hδ : 0 < δ) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (h : f x + δ ≤ g x) :
    mvfderiv I (fun y ↦ smoothedMax δ (f y) (g y)) x = mvfderiv I g x := by
  rw [hf.mvfderiv_smoothedMax hg δ, smoothedSign_of_le_neg hδ (by linarith)]
  norm_num

/-- **Critical points of a smoothed maximum.** Let `δ > 0` and `f`, `g` be differentiable at a
critical point `x` of `y ↦ smoothedMax δ (f y) (g y)`. Then either `g x + δ ≤ f x` and `x` is a
critical point of `f`, or `f x + δ ≤ g x` and `x` is a critical point of `g`, or
`|f x - g x| < δ` and the differential of `g` at `x` is `-μ` times that of `f` for some `μ > 0`.
The last case includes the one where both differentials vanish. -/
theorem mem_criticalPoints_or_of_mem_criticalPoints_smoothedMax (hδ : 0 < δ)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hx : x ∈ criticalPoints I fun y ↦ smoothedMax δ (f y) (g y)) :
    (x ∈ criticalPoints I f ∧ g x + δ ≤ f x) ∨ (x ∈ criticalPoints I g ∧ f x + δ ≤ g x) ∨
      (|f x - g x| < δ ∧ ∃ μ : ℝ, 0 < μ ∧ mvfderiv I g x = -μ • mvfderiv I f x) := by
  rw [mem_criticalPoints] at hx
  by_cases h₁ : g x + δ ≤ f x
  · exact Or.inl ⟨mem_criticalPoints.2 ((mvfderiv_smoothedMax_eq_left hδ hf hg h₁).symm.trans hx),
      h₁⟩
  by_cases h₂ : f x + δ ≤ g x
  · exact Or.inr (Or.inl ⟨mem_criticalPoints.2
      ((mvfderiv_smoothedMax_eq_right hδ hf hg h₂).symm.trans hx), h₂⟩)
  have hfg : |f x - g x| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  have hs := abs_lt.1 (abs_smoothedSign_lt_one hfg)
  rw [hf.mvfderiv_smoothedMax hg δ] at hx
  set s := smoothedSign δ (f x - g x)
  refine Or.inr (Or.inr ⟨hfg, (1 + s) / (1 - s), div_pos (by linarith) (by linarith), ?_⟩)
  ext v
  have hv := DFunLike.congr_fun hx v
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hv ⊢
  have hs' : 1 - s ≠ 0 := by linarith
  field_simp
  linarith

/-- Let `φ` be `C^n` on an open set `D` and `S` be `C^n`, let `D'` be open with closure in
`D`, and suppose that `φ + δ < S` on the frontier of `D'`, with `δ > 0`. Then the function
equal to `smoothedMax δ φ S` on `D'` and to `S` off `D'` is `C^n`. -/
theorem contMDiff_piecewise_smoothedMax {φ S : M → ℝ} {D D' : Set M}
    [∀ y, Decidable (y ∈ D')] (hδ : 0 < δ) (hD : IsOpen D) (hD' : IsOpen D')
    (hDD' : closure D' ⊆ D) (hφ : ContMDiffOn I 𝓘(ℝ) n φ D) (hS : ContMDiff I 𝓘(ℝ) n S)
    (hfr : ∀ x ∈ frontier D', φ x + δ < S x) :
    ContMDiff I 𝓘(ℝ) n (D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S) := by
  intro x
  by_cases hx : x ∈ D'
  · exact ((hφ.contMDiffAt (hD.mem_nhds (hDD' (subset_closure hx)))).smoothedMax (hS x)
      δ).congr_of_eventuallyEq ((piecewise_eqOn _ _ _).eventuallyEq_of_mem (hD'.mem_nhds hx))
  · exact (hS x).congr_of_eventuallyEq (piecewise_smoothedMax_eventuallyEq_right hδ
      (fun y hy ↦ (hφ.continuousOn.continuousAt (hD.mem_nhds (hDD' hy.1))))
      (fun y _ ↦ (hS y).continuousAt) hfr hx)

/-- **Critical points of a piecewise smoothed maximum.** Let `φ` be differentiable on an open set
`D` and `S` be differentiable, let `D'` be open with closure in `D`, and suppose that
`φ + δ < S` on the frontier of `D'`, with `δ > 0`. Let `x` be a critical point of the function
equal to `smoothedMax δ φ S` on `D'` and to `S` off `D'`. Then either `x ∉ D'`, that function
equals `S` near `x`, and `x` is a critical point of `S`; or `x ∈ D'` and `x` is a critical point
of `φ` with `S x + δ ≤ φ x`, or one of `S` with `φ x + δ ≤ S x`, or a point with
`|φ x - S x| < δ` at which `dS = -μ • dφ` for some `μ > 0`. -/
theorem mem_criticalPoints_or_of_mem_criticalPoints_piecewise_smoothedMax {φ S : M → ℝ}
    {D D' : Set M} [∀ y, Decidable (y ∈ D')] (hδ : 0 < δ) (hD : IsOpen D) (hD' : IsOpen D')
    (hDD' : closure D' ⊆ D) (hφ : MDifferentiableOn I 𝓘(ℝ) φ D)
    (hS : MDifferentiable I 𝓘(ℝ) S) (hfr : ∀ x ∈ frontier D', φ x + δ < S x)
    (hx : x ∈ criticalPoints I (D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S)) :
    (x ∉ D' ∧ D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S =ᶠ[𝓝 x] S ∧
        x ∈ criticalPoints I S) ∨
      (x ∈ D' ∧ ((x ∈ criticalPoints I φ ∧ S x + δ ≤ φ x) ∨
        (x ∈ criticalPoints I S ∧ φ x + δ ≤ S x) ∨
        (|φ x - S x| < δ ∧ ∃ μ : ℝ, 0 < μ ∧ mvfderiv I S x = -μ • mvfderiv I φ x))) := by
  by_cases hxD' : x ∈ D'
  · have hxD := hD.mem_nhds (hDD' (subset_closure hxD'))
    refine Or.inr ⟨hxD', mem_criticalPoints_or_of_mem_criticalPoints_smoothedMax hδ
      ((hφ x (mem_of_mem_nhds hxD)).mdifferentiableAt hxD) (hS x) ?_⟩
    exact ((piecewise_eqOn _ _ _).eventuallyEq_of_mem
      (hD'.mem_nhds hxD')).mem_criticalPoints_iff.1 hx
  · have h := piecewise_smoothedMax_eventuallyEq_right hδ
      (fun y hy ↦ (hφ.continuousOn.continuousAt (hD.mem_nhds (hDD' hy.1))))
      (fun y _ ↦ (hS y).continuousAt) hfr hxD'
    exact Or.inl ⟨hxD', h, h.mem_criticalPoints_iff.1 hx⟩

end SymplecticGeometry

end ContMDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace TauCeti.IsManifoldStrictlyPlurisubharmonicAt

/-- **The smoothed maximum of strictly plurisubharmonic functions.** For `δ ≥ 0`, if `f` and `g`
are `C²` and strictly plurisubharmonic at `x`, then so is `y ↦ smoothedMax δ (f y) (g y)`. -/
theorem smoothedMax {f g : M → ℝ} {x : M} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : IsManifoldStrictlyPlurisubharmonicAt E f x)
    (hg : IsManifoldStrictlyPlurisubharmonicAt E g x)
    (hf' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) (hg' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 g x) :
    IsManifoldStrictlyPlurisubharmonicAt E
      (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) x := by
  have hfg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (f - g) x := hf'.sub hg'
  have hh : ContDiffAt ℝ 2 (smoothedAbs δ) ((f - g) x) :=
    (contDiff_smoothedAbs (n := 2) δ).contDiffAt
  have hF : (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) =
      (1 / 2 : ℝ) • (f + g + smoothedAbs δ ∘ (f - g)) := by
    funext y
    simp only [smoothedMax_def, Pi.smul_apply, Pi.add_apply, Function.comp_apply, Pi.sub_apply,
      smul_eq_mul]
    ring
  rw [isManifoldStrictlyPlurisubharmonicAt_iff] at hf hg ⊢
  intro v hv
  have hsub : (manifoldLeviForm E (f - g) x v v).re =
      (manifoldLeviForm E f x v v).re - (manifoldLeviForm E g x v v).re := by
    rw [sub_eq_add_neg f, manifoldLeviForm_add (g := -g) hf' hg'.neg, manifoldLeviForm_neg]
    simp [sub_eq_add_neg]
  have hL := le_re_manifoldLeviForm_scalar_comp_apply_self hh hfg
    (iteratedDeriv_two_smoothedAbs_nonneg hδ _) v
  rw [hsub] at hL
  rw [hF, manifoldLeviForm_smul, manifoldLeviForm_add (hf'.add hg')
    (hh.comp_contMDiffAt hfg), manifoldLeviForm_add hf' hg']
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]
  have hd := abs_le.1 (abs_deriv_smoothedAbs_le_one δ ((f - g) x))
  have ha := hf v hv
  have hb := hg v hv
  set d := deriv (smoothedAbs δ) ((f - g) x)
  rcases le_total 0 d with h | h
  · nlinarith [mul_nonneg h ha.le, mul_nonneg (sub_nonneg.2 hd.2) hb.le]
  · nlinarith [mul_nonneg (neg_nonneg.2 h) hb.le, mul_nonneg (neg_le_iff_add_nonneg.1 hd.1) ha.le]

end TauCeti.IsManifoldStrictlyPlurisubharmonicAt

namespace SymplecticGeometry

open TauCeti

/-- **Gluing strictly plurisubharmonic functions by a smoothed maximum.** Let `φ` be `C^n`
(`n ≥ 2`) and strictly plurisubharmonic on an open set `U`, and `ψ` on an open set `V`. Suppose
that every point of `U \ V` has a neighbourhood on whose points in `V` we have `ψ + δ ≤ φ`, and
every point of `V \ U` one on whose points in `U` we have `φ + δ ≤ ψ`, with `δ > 0`. Then there is
a function `F` equal to `φ` on `U \ V`, to `ψ` on `V \ U` and to `smoothedMax δ φ ψ` on `U ∩ V`
that is `C^n` and strictly plurisubharmonic at every point of `U ∪ V`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_glue {n : ℕ∞} (hn : 2 ≤ n) {φ ψ : M → ℝ}
    {U V : Set M} {δ : ℝ} (hδ : 0 < δ) (hU : IsOpen U) (hV : IsOpen V)
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) n φ U) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) n ψ V)
    (hφU : ∀ x ∈ U, IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hψV : ∀ x ∈ V, IsManifoldStrictlyPlurisubharmonicAt E ψ x)
    (hUV : ∀ x ∈ U \ V, ∀ᶠ y in 𝓝 x, y ∈ V → ψ y + δ ≤ φ y)
    (hVU : ∀ x ∈ V \ U, ∀ᶠ y in 𝓝 x, y ∈ U → φ y + δ ≤ ψ y) :
    ∃ F : M → ℝ, (∀ x ∈ U ∪ V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n F x ∧
        IsManifoldStrictlyPlurisubharmonicAt E F x) ∧
      EqOn F φ (U \ V) ∧ EqOn F ψ (V \ U) ∧ ∀ x ∈ U ∩ V, F x = smoothedMax δ (φ x) (ψ x) := by
  classical
  have hn' : (2 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.2 hn
  set F : M → ℝ := fun y ↦ if y ∈ U then (if y ∈ V then smoothedMax δ (φ y) (ψ y) else φ y)
    else ψ y
  refine ⟨F, fun x hx ↦ ?_, fun y hy ↦ by simp [F, hy.1, hy.2],
    fun y hy ↦ by simp [F, hy.2], fun y hy ↦ by simp [F, hy.1, hy.2]⟩
  by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V
  · -- Near a point of `U ∩ V`, `F` is the smoothed maximum.
    have hφx := hφ.contMDiffAt (hU.mem_nhds hxU)
    have hψx := hψ.contMDiffAt (hV.mem_nhds hxV)
    have hEq : F =ᶠ[𝓝 x] fun y ↦ smoothedMax δ (φ y) (ψ y) := by
      filter_upwards [hU.mem_nhds hxU, hV.mem_nhds hxV] with y hyU hyV
      simp [F, hyU, hyV]
    exact ⟨(hφx.smoothedMax hψx δ).congr_of_eventuallyEq hEq,
      ((hφU x hxU).smoothedMax hδ.le (hψV x hxV) (hφx.of_le hn')
        (hψx.of_le hn')).congr_of_eventuallyEq hEq⟩
  · -- Near a point of `U \ V`, `F` is `φ`.
    have hEq : F =ᶠ[𝓝 x] φ := by
      filter_upwards [hUV x ⟨hxU, hxV⟩, hU.mem_nhds hxU] with y hy hyU
      by_cases hyV : y ∈ V
      · simp [F, hyU, hyV, smoothedMax_eq_left hδ (hy hyV)]
      · simp [F, hyU, hyV]
    exact ⟨(hφ.contMDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq hEq,
      (hφU x hxU).congr_of_eventuallyEq hEq⟩
  · -- Near a point of `V \ U`, `F` is `ψ`.
    have hEq : F =ᶠ[𝓝 x] ψ := by
      filter_upwards [hVU x ⟨hxV, hxU⟩, hV.mem_nhds hxV] with y hy hyV
      by_cases hyU : y ∈ U
      · simp [F, hyU, hyV, smoothedMax_eq_right hδ (hy hyU)]
      · simp [F, hyU]
    exact ⟨(hψ.contMDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq hEq,
      (hψV x hxV).congr_of_eventuallyEq hEq⟩
  · exact absurd hx (by simp [hxU, hxV])

/-- **Gluing strictly plurisubharmonic functions on a complex normed space.** Let `φ : E → ℝ` be
`C^n` (`n ≥ 2`) and strictly plurisubharmonic everywhere, and `ψ` be `C^n` and strictly
plurisubharmonic on an open set `V`. Suppose that every point outside `V` has a neighbourhood on
whose points in `V` we have `ψ + δ ≤ φ`, with `δ > 0`. Then there is a function `F`, `C^n` and
strictly plurisubharmonic at every point, equal to `φ` outside `V` and to `smoothedMax δ φ ψ` on
`V`. -/
theorem exists_isStrictlyPlurisubharmonicAt_glue {n : ℕ∞} (hn : 2 ≤ n) {φ ψ : E → ℝ}
    {V : Set E} {δ : ℝ} (hδ : 0 < δ) (hV : IsOpen V) (hφ : ContDiff ℝ n φ)
    (hψ : ContDiffOn ℝ n ψ V) (hφs : ∀ x, IsStrictlyPlurisubharmonicAt φ x)
    (hψV : ∀ x ∈ V, IsStrictlyPlurisubharmonicAt ψ x)
    (hfr : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, y ∈ V → ψ y + δ ≤ φ y) :
    ∃ F : E → ℝ, (∀ x, ContDiffAt ℝ n F x ∧ IsStrictlyPlurisubharmonicAt F x) ∧
      (∀ x ∉ V, F x = φ x) ∧ ∀ x ∈ V, F x = smoothedMax δ (φ x) (ψ x) := by
  obtain ⟨F, hF, hFφ, -, hFV⟩ := exists_isManifoldStrictlyPlurisubharmonicAt_glue hn hδ
    isOpen_univ hV (contMDiffOn_iff_contDiffOn.2 hφ.contDiffOn)
    (contMDiffOn_iff_contDiffOn.2 hψ)
    (fun x _ ↦ isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.2 (hφs x))
    (fun x hx ↦ isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.2
      (hψV x hx))
    (fun x hx ↦ hfr x hx.2) fun x hx ↦ (hx.2 (mem_univ x)).elim
  refine ⟨F, fun x ↦ ?_, fun x hx ↦ hFφ ⟨mem_univ x, hx⟩, fun x hx ↦ hFV x ⟨mem_univ x, hx⟩⟩
  obtain ⟨h1, h2⟩ := hF x (Or.inl (mem_univ x))
  exact ⟨contMDiffAt_iff_contDiffAt.1 h1,
    isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.1 h2⟩


section Piecewise

/-! ### A smoothed maximum on an open set, glued to the second function outside it

Let `φ` be `C^n` on an open set `D`, `S` be `C^n` on `M`, and `D'` be open with closure in
`D`, and suppose that `φ + δ < S` on the frontier of `D'`. The function equal to
`smoothedMax δ φ S` on `D'` and to `S` off `D'` is `C^n`
(`SymplecticGeometry.contMDiff_piecewise_smoothedMax`), and equals `S` near every point outside
`D'` (`SymplecticGeometry.piecewise_smoothedMax_eventuallyEq_right`).
This section says where it is strictly plurisubharmonic. -/

variable {n : ℕ∞} {φ S : M → ℝ} {D D' : Set M} {δ : ℝ} [∀ y, Decidable (y ∈ D')]

/-- Let `φ` be `C^n` (`n ≥ 2`) on an open set `D` and `S` be `C^n`, let `D'` be open with
closure in `D`, let `φ` be strictly plurisubharmonic on `D'`, and suppose that `φ + δ < S` on
the frontier of `D'`, with `δ > 0`. Then the function equal to `smoothedMax δ φ S` on `D'`
and to `S` off `D'` is strictly plurisubharmonic at every point at which `S` is. -/
theorem isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax (hn : 2 ≤ n) (hδ : 0 < δ)
    (hD : IsOpen D) (hD' : IsOpen D') (hDD' : closure D' ⊆ D)
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) n φ D)
    (hφD : ∀ x ∈ D', IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n S) (hfr : ∀ x ∈ frontier D', φ x + δ < S x) {x : M}
    (hSx : IsManifoldStrictlyPlurisubharmonicAt E S x) :
    IsManifoldStrictlyPlurisubharmonicAt E
      (D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S) x := by
  have hn' : (2 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.2 hn
  by_cases hx : x ∈ D'
  · have hxD := hDD' (subset_closure hx)
    exact ((hφD x hx).smoothedMax hδ.le hSx
      ((hφ.contMDiffAt (hD.mem_nhds hxD)).of_le hn') ((hS x).of_le hn')).congr_of_eventuallyEq
      ((piecewise_eqOn _ _ _).eventuallyEq_of_mem (hD'.mem_nhds hx))
  · exact hSx.congr_of_eventuallyEq (piecewise_smoothedMax_eventuallyEq_right hδ
      (fun y hy ↦ (hφ.continuousOn.continuousAt (hD.mem_nhds (hDD' hy.1))))
      (fun y _ ↦ (hS y).continuousAt) hfr hx)

/-- Let `φ` be `C^n` (`n ≥ 2`) on an open set `D` and `S` be `C^n`, let `D'` be open with
closure in `D`, let `φ` be strictly plurisubharmonic on `D'`, and suppose that `φ + δ < S` on
the frontier of `D'`, with `δ > 0`. If `S` is strictly plurisubharmonic at every point where
`S ≤ c`, then the function equal to `smoothedMax δ φ S` on `D'` and to `S` off `D'` is strictly
plurisubharmonic at every point where it is at most `c`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_of_le (hn : 2 ≤ n)
    (hδ : 0 < δ) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : closure D' ⊆ D)
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) n φ D)
    (hφD : ∀ x ∈ D', IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n S) (hfr : ∀ x ∈ frontier D', φ x + δ < S x) {c : ℝ}
    (hSc : ∀ x, S x ≤ c → IsManifoldStrictlyPlurisubharmonicAt E S x) {x : M}
    (hx : D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S x ≤ c) :
    IsManifoldStrictlyPlurisubharmonicAt E
      (D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S) x :=
  isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax hn hδ hD hD' hDD' hφ hφD hS hfr
    (hSc x ((le_piecewise_smoothedMax_right hδ x).trans hx))

/-- Let `D'` be open and `δ > 0`, and let `x ∈ D'` be a point at which `φ` and `S` are
continuous, `φ` is strictly plurisubharmonic and `S x + δ < φ x`. Then the function equal to
`smoothedMax δ φ S` on `D'` and to `S` off `D'` is strictly plurisubharmonic at `x`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_of_lt (hδ : 0 < δ)
    (hD' : IsOpen D') {x : M} (hx : x ∈ D') (hφ : ContinuousAt φ x) (hS : ContinuousAt S x)
    (hφx : IsManifoldStrictlyPlurisubharmonicAt E φ x) (hlt : S x + δ < φ x) :
    IsManifoldStrictlyPlurisubharmonicAt E
      (D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S) x :=
  hφx.congr_of_eventuallyEq (((piecewise_eqOn _ _ _).eventuallyEq_of_mem
    (hD'.mem_nhds hx)).trans (smoothedMax_eventuallyEq_left_of_continuousAt hδ hφ hS hlt))

end Piecewise

end SymplecticGeometry

end
