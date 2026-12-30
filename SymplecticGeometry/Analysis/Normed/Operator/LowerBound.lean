/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# Lower bounds of continuous linear maps under small perturbations

A continuous linear map `T : E →L[𝕜] F` bounded below, `‖v‖ ≤ C * ‖T v‖`, stays bounded below,
with constant `2 * C`, after a perturbation `S` with `C * ‖S - T‖ ≤ 1 / 2`. Along a filter, a
family tending to `T` in operator norm is eventually bounded below in this way. Dually, the
transposes of onto maps between Banach spaces are locally uniformly bounded below. Bounds of
this kind on the ranges of a linear map `P` and of `1 - P` make small boxes around `0`, measured
by the two components, shrink into any neighbourhood of `0`. If `B` is invertible and `w` lies
within `δ * ‖y‖` of `B y`, then `‖w‖` is at least `(‖B⁻¹‖⁻¹ - δ) * ‖y‖`. Adding an operator
of norm at most `b` to one bounded below by `c` gives one bounded below by `c - b`. A family of
continuous linear maps that is continuous and invertible along `{x₀} × K`, with `K` compact, is
bounded below by one constant on a neighbourhood of `x₀` times `K`. No
finite-dimensionality is assumed.

## Main results

* `ContinuousLinearMap.norm_le_two_mul_mul_norm_apply_of_mul_norm_sub_le`: from
  `‖v‖ ≤ C * ‖T v‖` and `C * ‖S - T‖ ≤ 1 / 2`, `‖v‖ ≤ 2 * C * ‖S v‖`.
* `Filter.Tendsto.eventually_norm_le_mul_norm_apply`: if `L` tends to `T` along a filter `l`, a
  bound `‖v‖ ≤ C * ‖T v‖` gives `‖v‖ ≤ 2 * C * ‖L x v‖` eventually along `l`.
* `Filter.Tendsto.eventually_norm_le_mul_norm_apply_of_continuousLinearEquiv`: if `L` tends to
  a continuous linear equivalence `e₀`, then `‖v‖ ≤ 2 * ‖e₀⁻¹‖ * ‖L x v‖` eventually along `l`.
* `ContinuousWithinAt.exists_eventually_norm_le_mul_norm_comp`: if `L` is continuous at `x₀`
  and `L x₀` is onto, between Banach spaces, then for some `C > 0`,
  `‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖` for every linear form `ℓ` and every `x` near `x₀`.
* `LinearMap.exists_pos_forall_mem_of_norm_apply_le`: from `‖P v‖ ≤ C₁ * ‖f₁ (P v)‖` and
  `‖(1 - P) v‖ ≤ C₂ * ‖f₂ ((1 - P) v)‖`, every neighbourhood of `0` contains the boxes
  `{z | ‖f₁ (P z)‖ ≤ r, ‖f₂ ((1 - P) z)‖ ≤ r}` of small radius.
* `ContinuousLinearEquiv.mul_norm_le_norm_of_norm_sub_apply_le`: from `m + δ ≤ ‖B⁻¹‖⁻¹` and
  `‖w - B y‖ ≤ δ * ‖y‖`, `m * ‖y‖ ≤ ‖w‖`.
* `ContinuousLinearMap.sub_mul_norm_le_norm_add_apply`: for semilinear maps, from
  `c * ‖v‖ ≤ ‖A v‖` and `‖B‖ ≤ b`, `(c - b) * ‖v‖ ≤ ‖(A + B) v‖`.
* `IsCompact.exists_pos_eventually_forall_norm_le_mul_norm_apply`: continuous linear maps
  `A (x, y)`, continuous and invertible at `(x₀, y)` for `y` in a compact set `K`, are bounded
  below by one constant for all `y ∈ K` and all `x` near `x₀`.

## Implementation notes

`ContinuousLinearMap.norm_le_two_mul_mul_norm_apply_of_mul_norm_sub_le` states on its own the
perturbation step that Tau Ceti's `IsCompact.exists_forall_norm_le_mul_norm_apply` proves inside
its proof. Here it is derived from `ContinuousLinearMap.sub_mul_norm_le_norm_add_apply`, with the
lower bound `C⁻¹` and the perturbation bound `(2 * C)⁻¹`.

The dual bound at `x₀` comes from the open mapping theorem
(`ContinuousLinearMap.exists_preimage_norm_le`). It passes to nearby `x` by
`Filter.Tendsto.eventually_norm_le_mul_norm_apply`, applied to the family `ℓ ↦ ℓ.comp (L x)` of
maps on the dual.

The uniform bound near `{x₀} × K` is Tau Ceti's `IsCompact.exists_forall_norm_le_mul_norm_apply`,
one constant on the compact set `{x₀} × K`, carried to a neighbourhood of each of its points by
`Filter.Tendsto.eventually_norm_le_mul_norm_apply` and made uniform over `K` by
`IsCompact.eventually_forall_of_forall_eventually`.
-/

public section

open scoped NNReal Topology

section Seminormed

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- If `c * ‖v‖ ≤ ‖A v‖` at a vector `v` and `‖B‖ ≤ b`, then `(c - b) * ‖v‖ ≤ ‖(A + B) v‖`. So
adding an operator of norm at most `b` to one bounded below by `c` gives one bounded below by
`c - b`. -/
theorem ContinuousLinearMap.sub_mul_norm_le_norm_add_apply {A B : E →SL[σ₁₂] F} {c b : ℝ}
    {v : E} (hA : c * ‖v‖ ≤ ‖A v‖) (hB : ‖B‖ ≤ b) : (c - b) * ‖v‖ ≤ ‖(A + B) v‖ := by
  have hBv := B.le_of_opNorm_le hB v
  have := norm_sub_le_norm_add (A v) (B v)
  rw [add_apply]
  linarith

end Seminormed

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A lower bound survives small perturbations.** If `‖v‖ ≤ C * ‖T v‖` for every `v` and
`C * ‖S - T‖ ≤ 1 / 2`, then `‖v‖ ≤ 2 * C * ‖S v‖` for every `v`. -/
theorem ContinuousLinearMap.norm_le_two_mul_mul_norm_apply_of_mul_norm_sub_le
    {S T : E →L[𝕜] F} {C : ℝ} (hC : ∀ v, ‖v‖ ≤ C * ‖T v‖) (hST : C * ‖S - T‖ ≤ 1 / 2) (v : E) :
    ‖v‖ ≤ 2 * C * ‖S v‖ := by
  rcases le_or_gt C 0 with hC0 | hC0
  · -- Then `E` is trivial: every `v` has `‖v‖ ≤ 0`.
    have hv : v = 0 := norm_le_zero_iff.1 <| (hC v).trans <|
      mul_nonpos_of_nonpos_of_nonneg hC0 (norm_nonneg _)
    simp [hv]
  -- `T` is bounded below by `C⁻¹` and `‖S - T‖ ≤ (2 * C)⁻¹`, so `S = T + (S - T)` is bounded
  -- below by `C⁻¹ - (2 * C)⁻¹ = (2 * C)⁻¹`.
  have hT : C⁻¹ * ‖v‖ ≤ ‖T v‖ := by
    rw [inv_mul_le_iff₀ hC0]
    exact hC v
  have hST' : ‖S - T‖ ≤ (2 * C)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  have h := sub_mul_norm_le_norm_add_apply hT hST'
  rwa [add_sub_cancel, show C⁻¹ - (2 * C)⁻¹ = (2 * C)⁻¹ by field_simp; ring,
    inv_mul_le_iff₀ (by positivity)] at h

/-- **A lower bound survives small perturbations, along a filter.** If `L : X → E →L[𝕜] F` tends
to `T` along a filter `l` in operator norm and `‖v‖ ≤ C * ‖T v‖` for every `v`, then, eventually
along `l`, `‖v‖ ≤ 2 * C * ‖L x v‖` for every `v`. -/
theorem Filter.Tendsto.eventually_norm_le_mul_norm_apply {L : X → E →L[𝕜] F} {l : Filter X}
    {T : E →L[𝕜] F} {C : ℝ} (hL : Filter.Tendsto L l (𝓝 T)) (hC : ∀ v, ‖v‖ ≤ C * ‖T v‖) :
    ∀ᶠ x in l, ∀ v, ‖v‖ ≤ 2 * C * ‖L x v‖ := by
  have hlim : Filter.Tendsto (fun x ↦ C * ‖L x - T‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hL).const_mul C
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
  exact ContinuousLinearMap.norm_le_two_mul_mul_norm_apply_of_mul_norm_sub_le hC hx

/-- **Maps tending to an invertible map are eventually bounded below.** If `L : X → E →L[𝕜] F`
tends along `l` to a continuous linear equivalence `e₀`, then, eventually along `l`,
`‖v‖ ≤ 2 * ‖e₀⁻¹‖ * ‖L x v‖` for every `v`. -/
theorem Filter.Tendsto.eventually_norm_le_mul_norm_apply_of_continuousLinearEquiv
    {L : X → E →L[𝕜] F} {l : Filter X} {e₀ : E ≃L[𝕜] F}
    (hL : Filter.Tendsto L l (𝓝 (e₀ : E →L[𝕜] F))) :
    ∀ᶠ x in l, ∀ v, ‖v‖ ≤ 2 * ‖(e₀.symm : F →L[𝕜] E)‖ * ‖L x v‖ :=
  hL.eventually_norm_le_mul_norm_apply fun v ↦ by
    simpa using (e₀.symm : F →L[𝕜] E).le_opNorm (e₀ v)

/-- **A small perturbation of an invertible map is bounded below.** An invertible continuous
linear map `B` multiplies norms by at least `‖B⁻¹‖⁻¹`, so a vector `w` within `δ ‖y‖` of `B y` has
norm at least `m ‖y‖` when `m + δ ≤ ‖B⁻¹‖⁻¹`. -/
theorem ContinuousLinearEquiv.mul_norm_le_norm_of_norm_sub_apply_le (B : E ≃L[𝕜] F)
    {m δ : ℝ≥0} (hmδ : m + δ ≤ ‖(B.symm : F →L[𝕜] E)‖₊⁻¹) {y : E} {w : F}
    (h : ‖w - B y‖ ≤ δ * ‖y‖) : m * ‖y‖ ≤ ‖w‖ := by
  set c : ℝ := (‖(B.symm : F →L[𝕜] E)‖₊ : ℝ)⁻¹
  have hmδ' : (m : ℝ) + δ ≤ c := by exact_mod_cast hmδ
  -- `B` multiplies norms by at least `‖B⁻¹‖⁻¹`.
  have hB : c * ‖y‖ ≤ ‖B y‖ := by
    simpa [c, dist_eq_norm] using B.antilipschitzWith.mul_le_dist y 0
  have hsub := (norm_sub_norm_le (B y) w).trans_eq (norm_sub_rev _ _)
  calc (m : ℝ) * ‖y‖ ≤ (c - δ) * ‖y‖ := by gcongr; linarith
    _ ≤ ‖w‖ := by linarith

/-- **Surjective maps near a point have uniformly bounded duals.** Let `L : X → E →L[𝕜] F` be a
family of continuous linear maps between Banach spaces, continuous within `s` at `x₀` in operator
norm, with `L x₀` onto. Then there is `C > 0` such that `‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖` for every
continuous linear form `ℓ` on `F` and every `x ∈ s` near `x₀`. -/
theorem ContinuousWithinAt.exists_eventually_norm_le_mul_norm_comp [TopologicalSpace X]
    [CompleteSpace E] [CompleteSpace F] {L : X → E →L[𝕜] F} {s : Set X} {x₀ : X}
    (hL : ContinuousWithinAt L s x₀) (hsurj : Function.Surjective (L x₀)) :
    ∃ C > 0, ∀ᶠ x in 𝓝[s] x₀, ∀ ℓ : StrongDual 𝕜 F, ‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖ := by
  -- At `x₀`, the open mapping theorem gives preimages of controlled norm.
  obtain ⟨C, hC0, hC⟩ := (L x₀).exists_preimage_norm_le hsurj
  have h₀ (ℓ : StrongDual 𝕜 F) : ‖ℓ‖ ≤ C * ‖ℓ.comp (L x₀)‖ := by
    refine ℓ.opNorm_le_bound (by positivity) fun y ↦ ?_
    obtain ⟨v, rfl, hv⟩ := hC y
    calc ‖ℓ (L x₀ v)‖ = ‖ℓ.comp (L x₀) v‖ := rfl
      _ ≤ ‖ℓ.comp (L x₀)‖ * ‖v‖ := (ℓ.comp (L x₀)).le_opNorm v
      _ ≤ ‖ℓ.comp (L x₀)‖ * (C * ‖L x₀ v‖) := by gcongr
      _ = C * ‖ℓ.comp (L x₀)‖ * ‖L x₀ v‖ := by ring
  -- The maps `ℓ ↦ ℓ.comp (L x)` on the dual depend continuously on `x`.
  have hM : ContinuousWithinAt (fun x ↦ (ContinuousLinearMap.compL 𝕜 E F 𝕜).flip (L x)) s x₀ :=
    (ContinuousLinearMap.compL 𝕜 E F 𝕜).flip.continuous.continuousAt.comp_continuousWithinAt hL
  refine ⟨2 * C, by positivity, ?_⟩
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using
    hM.tendsto.eventually_norm_le_mul_norm_apply (C := C) (by
      simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using h₀)

/-- **Small boxes lie in a given neighbourhood of `0`.** Let `P` be a linear endomorphism of a
normed space `G`, and `f₁ : G → F₁`, `f₂ : G → F₂` maps with `‖P v‖ ≤ C₁ * ‖f₁ (P v)‖` and
`‖(1 - P) v‖ ≤ C₂ * ‖f₂ ((1 - P) v)‖` for every `v`. Then for every neighbourhood `S` of `0`
there is `r₀ > 0` such that `S` contains the box `{z | ‖f₁ (P z)‖ ≤ r, ‖f₂ ((1 - P) z)‖ ≤ r}`
for every `r ≤ r₀`. -/
theorem LinearMap.exists_pos_forall_mem_of_norm_apply_le {G F₁ F₂ : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₁ : G → F₁) (f₂ : G → F₂) (P : G →ₗ[𝕜] G) {C₁ C₂ : ℝ}
    (h₁ : ∀ v, ‖P v‖ ≤ C₁ * ‖f₁ (P v)‖) (h₂ : ∀ v, ‖(1 - P) v‖ ≤ C₂ * ‖f₂ ((1 - P) v)‖)
    {S : Set G} (hS : S ∈ 𝓝 0) :
    ∃ r₀ > 0, ∀ r ≤ r₀, ∀ z, ‖f₁ (P z)‖ ≤ r → ‖f₂ ((1 - P) z)‖ ≤ r → z ∈ S := by
  set D₁ := max C₁ 0
  set D₂ := max C₂ 0
  have hD₁ : 0 ≤ D₁ := le_max_right _ _
  have hD₂ : 0 ≤ D₂ := le_max_right _ _
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  have hr₀ : ε / (D₁ + D₂ + 1) * (D₁ + D₂ + 1) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε / (D₁ + D₂ + 1), by positivity, fun r hr z h1 h2 ↦ hεS (mem_ball_zero_iff.2 ?_)⟩
  have e1 : ‖P z‖ ≤ D₁ * (ε / (D₁ + D₂ + 1)) := (h₁ z).trans <|
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (h1.trans hr) hD₁)
  have e2 : ‖(1 - P) z‖ ≤ D₂ * (ε / (D₁ + D₂ + 1)) := (h₂ z).trans <|
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (h2.trans hr) hD₂)
  have e3 : ‖z‖ ≤ ‖P z‖ + ‖(1 - P) z‖ :=
    calc ‖z‖ = ‖P z + (1 - P) z‖ := by simp
      _ ≤ ‖P z‖ + ‖(1 - P) z‖ := norm_add_le _ _
  nlinarith

/-- **Uniform invertibility near a compact set.** Let `A (x, y) : E →L[𝕜] F` be continuous at
`(x₀, y)` and invertible there for every `y` in a compact set `K`. Then there is `C > 0` such
that, for `x` near `x₀`, every `A (x, y)`, `y ∈ K`, satisfies `‖v‖ ≤ C ‖A (x, y) v‖`. -/
theorem IsCompact.exists_pos_eventually_forall_norm_le_mul_norm_apply {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {A : X × Y → E →L[𝕜] F} {x₀ : X} (hA : ∀ y ∈ K, ContinuousAt A (x₀, y))
    (hinv : ∀ y ∈ K, (A (x₀, y)).IsInvertible) :
    ∃ C > 0, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, ∀ v, ‖v‖ ≤ C * ‖A (x, y) v‖ := by
  -- One constant on the compact set `{x₀} × K`, by Tau Ceti's uniform a priori estimate.
  obtain ⟨C, hC⟩ := (isCompact_singleton.prod hK).exists_forall_norm_le_mul_norm_apply
    (by rintro ⟨x, y⟩ ⟨rfl, hy⟩; exact (hA y hy).continuousWithinAt)
    (by
      rintro ⟨x, y⟩ ⟨rfl, hy⟩
      obtain ⟨e, he⟩ := hinv y hy
      exact ⟨‖(e.symm : F →L[𝕜] E)‖, fun v ↦ by
        simpa [← he] using (e.symm : F →L[𝕜] E).le_opNorm (e v)⟩)
  -- Doubled, it holds near each `(x₀, y)`, and then near `x₀` uniformly over `K`.
  refine ⟨2 * max C 1, by positivity, hK.eventually_forall_of_forall_eventually
    (P := fun x y ↦ ∀ v, ‖v‖ ≤ 2 * max C 1 * ‖A (x, y) v‖) fun y hy ↦ ?_⟩
  exact (hA y hy).tendsto.eventually_norm_le_mul_norm_apply
    fun v ↦ (hC (x₀, y) ⟨rfl, hy⟩ v).trans (by gcongr; exact le_max_left _ _)

end
