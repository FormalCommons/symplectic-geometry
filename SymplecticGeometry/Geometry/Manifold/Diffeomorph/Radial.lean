/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import SymplecticGeometry.Analysis.Calculus.FDeriv.Radial
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Radial rescalings `x ↦ τ x • x` as diffeomorphisms

Let `F` be a real normed space and `τ : F → ℝ` differentiable with `0 < τ x + dτ_x x` for every
`x`. The derivative of `s ↦ s * τ (s • u)` at `s` is `τ y + dτ_y y` for `y = s • u`, so this
function is strictly increasing on every line through `0`
(`SymplecticGeometry.strictMono_mul_apply_smul`). Hence `τ` is positive
(`SymplecticGeometry.pos_of_forall_add_fderiv_pos`), the map `σ x = τ x • x` sends each ray from
`0` into itself, and it is injective there. If `τ = 1` outside some ball, the intermediate value
theorem on each ray shows that `σ` is onto. Its differential `v ↦ τ x • v + dτ_x v • x` is
injective: a vector `v` in its kernel satisfies `dτ_x v * (τ x + dτ_x x) = 0`, so `dτ_x v = 0` and
then `v = 0`.

The differential itself is `SymplecticGeometry.hasFDerivAt_smul_self`, and
`SymplecticGeometry.mfderiv_radialSmulDiffeomorph_apply` states it for the diffeomorphism.

## Main results

* `SymplecticGeometry.injective_smul_self`, `SymplecticGeometry.surjective_smul_self`: `σ` is
  injective, and onto when `τ = 1` outside a ball.
* `SymplecticGeometry.strictMono_mul_apply_smul_of_injective`: if `τ` is only continuous, `σ`
  injective and `0 < τ u` for some `u ≠ 0`, then `s ↦ s * τ (s • u)` is strictly increasing,
  by the intermediate value theorem.
* `SymplecticGeometry.add_fderiv_apply_self_pos_of_injective`: conversely, if `σ` is injective,
  its differential at `x` is injective and `0 < τ x`, then `0 < τ x + dτ_x x`, since
  `s ↦ s * τ (s • x)` is increasing and the differential sends `x` to `(τ x + dτ_x x) • x`.
* `SymplecticGeometry.isLocalDiffeomorph_smul_self`: for `F` finite-dimensional and `τ` of class
  `C^n` with `1 ≤ n`, `σ` is a `C^n` local diffeomorphism, by Tau Ceti's inverse function theorem
  `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`.
* `SymplecticGeometry.radialSmulDiffeomorph`: `σ` as a `C^n` diffeomorphism of `F`, from Mathlib's
  `IsLocalDiffeomorph.diffeomorphOfBijective`, with `radialSmulDiffeomorph_apply`.
* `SymplecticGeometry.norm_smul_self_lt_iff` (and its `le` and `eq` versions): if `τ = 1` on the
  sphere of radius `r`, then `‖τ x • x‖ < r ↔ ‖x‖ < r`, so that `σ` maps the open ball, the
  closed ball and the sphere of radius `r` onto themselves
  (`SymplecticGeometry.image_radialSmulDiffeomorph_ball` and its neighbours).
* `SymplecticGeometry.range_smul_self_eq_ball`: if `s ↦ s * k s` is continuous on `[0, ∞)`,
  nonnegative for `s > 0`, below `R` on `[0, ∞)` and arbitrarily close to `R`, then
  `x ↦ k ‖x‖ • x` maps `F` onto `ball 0 R`, by the intermediate value theorem on each ray.
* `SymplecticGeometry.exists_isSmoothEmbedding_range_eq_ball_eqOn_id`: for `E` a
  finite-dimensional real inner product space and `r < R` with `0 < R`, a radial smooth embedding
  of `E` onto `ball 0 R` that is the identity on `ball 0 r`.

The last map is `x ↦ k (‖x‖ ^ 2) • x`, where `k` is `1` up to `r ^ 2` and is then joined by
Mathlib's `Real.smoothTransition` to `q ↦ R / √(q + c)`, which turns `x` into
`R • x / √(‖x‖ ^ 2 + c)`, a map onto `ball 0 R` like Mathlib's `OpenPartialHomeomorph.univBall`.
The constant `c` is chosen so that `R / √(q + c) ≥ 1` on the transition, which makes the
derivative of `s ↦ s * k (s ^ 2)` positive. Injectivity and the local diffeomorphism property
then come from the results above, and the range from `range_smul_self_eq_ball`.

This is the reparametrization of a ball along its rays in Step 2 of the proof of Theorem 8.5 of
[CieliebakEliashberg2012].

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 8.5.
-/

public section

namespace SymplecticGeometry

open Set Metric
open scoped Manifold ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : F → ℝ}

/-- If `0 < τ y + dτ_y y` for every `y`, then for each `u` the function `s ↦ s * τ (s • u)` is
strictly increasing: its derivative at `s` is `τ y + dτ_y y` with `y = s • u`. -/
theorem strictMono_mul_apply_smul (hτ : Differentiable ℝ τ)
    (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) (u : F) :
    StrictMono fun s : ℝ ↦ s * τ (s • u) := by
  have hder (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s * τ (s • u))
      (τ (s • u) + fderiv ℝ τ (s • u) (s • u)) s := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • u) u s := by
      simpa using (hasDerivAt_id s).smul_const u
    have h2 : HasDerivAt (fun s : ℝ ↦ τ (s • u)) (fderiv ℝ τ (s • u) u) s :=
      (hτ (s • u)).hasFDerivAt.comp_hasDerivAt s h1
    convert (hasDerivAt_id' s).mul h2 using 1
    simp [map_smul]
  exact strictMono_of_hasDerivAt_pos hder fun _ ↦ hd _

/-- If `τ` is differentiable and `0 < τ y + dτ_y y` for every `y`, then `τ` is positive. -/
theorem pos_of_forall_add_fderiv_pos (hτ : Differentiable ℝ τ)
    (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) (x : F) : 0 < τ x := by
  simpa using strictMono_mul_apply_smul hτ hd x zero_lt_one

/-- If `τ` is differentiable and `0 < τ y + dτ_y y` for every `y`, then `x ↦ τ x • x` is
injective. -/
theorem injective_smul_self (hτ : Differentiable ℝ τ) (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) :
    Function.Injective fun x : F ↦ τ x • x := by
  intro x y hxy
  simp only at hxy
  have hpos := pos_of_forall_add_fderiv_pos hτ hd
  have hy : y = (τ x / τ y) • x := by
    rw [div_eq_inv_mul, mul_smul, hxy, inv_smul_smul₀ (hpos y).ne']
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hy, smul_zero]
  set t := τ x / τ y
  have ht : t * τ (t • x) = 1 * τ ((1 : ℝ) • x) := by
    refine smul_left_injective ℝ hx ?_
    simp only [one_smul, one_mul]
    rw [hxy, hy, smul_smul, mul_comm]
  rw [hy, strictMono_mul_apply_smul hτ hd x |>.injective ht, one_smul]

/-- If `τ` is continuous, `x ↦ τ x • x` is injective and `0 < τ u` for some `u ≠ 0`, then
`s ↦ s * τ (s • u)` is strictly increasing. -/
theorem strictMono_mul_apply_smul_of_injective (hτ : Continuous τ)
    (hinj : Function.Injective fun x : F ↦ τ x • x) {u : F} (hu : u ≠ 0) (hpos : 0 < τ u) :
    StrictMono fun s : ℝ ↦ s * τ (s • u) := by
  have hi : Function.Injective fun s : ℝ ↦ s * τ (s • u) := fun s t hst ↦
    smul_left_injective ℝ hu (hinj (by
      simp only at hst ⊢
      rw [smul_smul, mul_comm, hst, mul_comm, ← smul_smul]))
  refine ((by fun_prop : Continuous fun s : ℝ ↦ s * τ (s • u)).strictMono_of_inj hi).resolve_right
    fun h ↦ ?_
  have := h zero_lt_one
  simp only [zero_smul, zero_mul, one_smul, one_mul] at this
  exact this.not_gt hpos

/-- If `τ` is continuous and `τ = 1` outside a ball, then `x ↦ τ x • x` is onto. -/
theorem surjective_smul_self (hτ : Continuous τ) {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → τ x = 1) :
    Function.Surjective fun x : F ↦ τ x • x := by
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  set S := max 1 (R / ‖y‖)
  have hS : 1 ≤ S := le_max_left _ _
  have hSy : τ (S • y) = 1 := hR _ <| by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (div_le_iff₀ (norm_pos_iff.2 hy)).1 (le_max_right _ _)
  have hcont : ContinuousOn (fun s : ℝ ↦ s * τ (s • y)) (Icc 0 S) := by fun_prop
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith) hcont
    (show (1 : ℝ) ∈ Icc (0 * τ ((0 : ℝ) • y)) (S * τ (S • y)) by simp [hSy, hS])
  exact ⟨s • y, by simp only [smul_smul, mul_comm, hs, one_smul]⟩

/-- Let `k : ℝ → ℝ` be such that `g s = s * k s` is continuous on `[0, ∞)`, nonnegative for
`s > 0`, stays below `R` on `[0, ∞)` and comes arbitrarily close to `R`. Then `x ↦ k ‖x‖ • x`
maps `F` onto `ball 0 R`. -/
theorem range_smul_self_eq_ball {k : ℝ → ℝ} {R : ℝ}
    (hc : ContinuousOn (fun s : ℝ ↦ s * k s) (Ici 0))
    (hpos : ∀ s, 0 < s → 0 ≤ s * k s) (hlt : ∀ s, 0 ≤ s → s * k s < R)
    (hy : ∀ y < R, ∃ s, 0 ≤ s ∧ y ≤ s * k s) :
    range (fun x : F ↦ k ‖x‖ • x) = ball 0 R := by
  refine Subset.antisymm ?_ fun y hyR ↦ ?_
  · rintro _ ⟨x, rfl⟩
    rw [mem_ball_zero_iff]
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using hlt 0 le_rfl
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mul_nonneg_right (hpos _ hx') hx'), mul_comm]
    exact hlt _ hx'.le
  rw [mem_ball_zero_iff] at hyR
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp⟩
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨S, hS, hSy⟩ := hy _ hyR
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hS (hc.mono Icc_subset_Ici_self) ⟨by simp, hSy⟩
  refine ⟨(s / ‖y‖) • y, ?_⟩
  have hn : ‖(s / ‖y‖) • y‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hy'.le), div_mul_cancel₀ _ hy'.ne']
  simp only [hn, smul_smul]
  simp only at hsy
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm (k _), hsy, mul_inv_cancel₀ hy'.ne', one_smul]

/-- If `τ` is differentiable at `x`, the differential of `y ↦ τ y • y` at `x` is
`v ↦ τ x • v + dτ_x v • x`. -/
theorem hasFDerivAt_smul_self {x : F} (hτ : DifferentiableAt ℝ τ x) :
    HasFDerivAt (fun y ↦ τ y • y)
      (τ x • ContinuousLinearMap.id ℝ F + (fderiv ℝ τ x).smulRight x) x :=
  hτ.hasFDerivAt.smul (hasFDerivAt_id x)

/-- If `τ` is differentiable at `x` with `0 < τ x + dτ_x x` and `τ x ≠ 0`, the differential
`v ↦ τ x • v + dτ_x v • x` of `x ↦ τ x • x` at `x` is injective. -/
theorem injective_fderiv_smul_self {x : F} (hτ : DifferentiableAt ℝ τ x) (hx : τ x ≠ 0)
    (hd : 0 < τ x + fderiv ℝ τ x x) : Function.Injective (fderiv ℝ (fun x ↦ τ x • x) x) := by
  rw [(hasFDerivAt_smul_self hτ).fderiv, injective_iff_map_eq_zero]
  intro v hv
  have hv' : τ x • v + fderiv ℝ τ x v • x = 0 := by simpa using hv
  have ha : fderiv ℝ τ x v = 0 := by
    have h := congrArg (fderiv ℝ τ x) hv'
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
    have h' : fderiv ℝ τ x v * (τ x + fderiv ℝ τ x x) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_right hd.ne'
  rw [ha, zero_smul, add_zero] at hv'
  exact (smul_eq_zero.1 hv').resolve_left hx

/-- A converse of `injective_fderiv_smul_self`: if `τ` is continuous and differentiable at `x`
with `0 < τ x`, the map `y ↦ τ y • y` is injective and its differential at `x` is injective, then
`0 < τ x + dτ_x x`. -/
theorem add_fderiv_apply_self_pos_of_injective {x : F} (hτ : Continuous τ)
    (hτx : DifferentiableAt ℝ τ x) (hinj : Function.Injective fun y : F ↦ τ y • y)
    (hdinj : Function.Injective (fderiv ℝ (fun y ↦ τ y • y) x)) (hpos : 0 < τ x) :
    0 < τ x + fderiv ℝ τ x x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hpos
  have hder : HasDerivAt (fun s : ℝ ↦ s * τ (s • x)) (τ x + fderiv ℝ τ x x) 1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ τ (s • x)) (fderiv ℝ τ x x) 1 :=
      (by simpa using hτx.hasFDerivAt : HasFDerivAt τ (fderiv ℝ τ x) ((1 : ℝ) • x))
        |>.comp_hasDerivAt (1 : ℝ) h1
    convert (hasDerivAt_id' (1 : ℝ)).mul h2 using 1; simp
  have hle : 0 ≤ τ x + fderiv ℝ τ x x := hder.deriv ▸
    (strictMono_mul_apply_smul_of_injective hτ hinj hx hpos).monotone.deriv_nonneg
  refine hle.lt_of_ne fun h ↦ hx (hdinj ?_)
  rw [(hasFDerivAt_smul_self hτx).fderiv, map_zero]
  simp [← add_smul, ← h]

/-- For `F` finite-dimensional, `1 ≤ n` and `τ` of class `C^n` with `0 < τ y + dτ_y y` for every
`y`, the map `x ↦ τ x • x` is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_smul_self [FiniteDimensional ℝ F] {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hτ : ContDiff ℝ n τ) (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) :
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) n fun x : F ↦ τ x • x := fun x ↦ by
  have hτ' : Differentiable ℝ τ := hτ.differentiable (by positivity)
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
    (hτ.smul contDiff_id).contMDiff.contMDiffOn isOpen_univ (mem_univ x)
    BoundarylessManifold.isInteriorPoint hn ?_ rfl
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (NormedSpace.fromTangentSpace _).symm.injective.comp
    ((injective_fderiv_smul_self (hτ' x) (pos_of_forall_add_fderiv_pos hτ' hd x).ne' (hd x)).comp
      (NormedSpace.fromTangentSpace x).injective)

/-- For `F` finite-dimensional, `1 ≤ n` and `τ : F → ℝ` of class `C^n` with `0 < τ y + dτ_y y`
for every `y` and `τ = 1` outside a ball, the map `x ↦ τ x • x` as a `C^n` diffeomorphism of `F`
(`radialSmulDiffeomorph_apply`). -/
noncomputable def radialSmulDiffeomorph [FiniteDimensional ℝ F] {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hτ : ContDiff ℝ n τ) (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) {R : ℝ}
    (hR : ∀ x, R ≤ ‖x‖ → τ x = 1) : F ≃ₘ^n⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F :=
  (isLocalDiffeomorph_smul_self hn hτ hd).diffeomorphOfBijective
    ⟨injective_smul_self (hτ.differentiable (by positivity)) hd,
      surjective_smul_self hτ.continuous hR⟩

section radialSmulDiffeomorph

variable [FiniteDimensional ℝ F] {n : WithTop ℕ∞} (hn : 1 ≤ n) (hτ : ContDiff ℝ n τ)
  (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → τ x = 1)

/-- The underlying map of `radialSmulDiffeomorph` is `x ↦ τ x • x`. -/
theorem coe_radialSmulDiffeomorph :
    ⇑(radialSmulDiffeomorph hn hτ hd hR) = fun x ↦ τ x • x := by
  unfold radialSmulDiffeomorph
  exact IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

@[simp]
theorem radialSmulDiffeomorph_apply (x : F) :
    radialSmulDiffeomorph hn hτ hd hR x = τ x • x := by
  rw [coe_radialSmulDiffeomorph]

/-- The differential of `radialSmulDiffeomorph` at `x` is `v ↦ τ x • v + dτ_x v • x`. -/
theorem mfderiv_radialSmulDiffeomorph_apply (x v : F) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (radialSmulDiffeomorph hn hτ hd hR) x v =
      τ x • v + fderiv ℝ τ x v • x := by
  rw [coe_radialSmulDiffeomorph,
    (hasFDerivAt_smul_self (hτ.differentiable (by positivity) x)).hasMFDerivAt.mfderiv]
  -- The goal applies the differential to `v` seen as a tangent vector, where `simp` does not
  -- rewrite; `e` states the same equality in `F`.
  have e : (τ x • ContinuousLinearMap.id ℝ F + (fderiv ℝ τ x).smulRight x) v =
      τ x • v + fderiv ℝ τ x v • x := by
    simp
  exact e

end radialSmulDiffeomorph

/-- If `τ = 1` on the sphere of radius `r ≥ 0`, then `‖τ x • x‖` is the value at `‖x‖` of a
strictly increasing function that fixes `r`. -/
private theorem exists_strictMono_norm_smul_self (hτ : Differentiable ℝ τ)
    (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ x : F, ‖x‖ = r → τ x = 1) (x : F) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ g ‖x‖ = ‖τ x • x‖ ∧ g r = r := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨id, strictMono_id, by simp, rfl⟩
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hx'.ne']
  refine ⟨fun s ↦ s * τ (s • u), strictMono_mul_apply_smul hτ hd u, ?_, ?_⟩
  · simp only [u, smul_smul, mul_inv_cancel₀ hx'.ne', one_smul, norm_smul,
      Real.norm_of_nonneg (pos_of_forall_add_fderiv_pos hτ hd x).le, mul_comm]
  · simp [hr (r • u) (by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr0])]

/-- If `τ = 1` on the sphere of radius `r`, then `x ↦ τ x • x` keeps the open ball of radius `r`:
`‖τ x • x‖ < r ↔ ‖x‖ < r`. -/
theorem norm_smul_self_lt_iff (hτ : Differentiable ℝ τ) (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x)
    {r : ℝ} (hr : ∀ x : F, ‖x‖ = r → τ x = 1) (x : F) : ‖τ x • x‖ < r ↔ ‖x‖ < r := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact iff_of_false (fun h ↦ ((norm_nonneg _).trans_lt h).not_ge hr0.le)
      (fun h ↦ ((norm_nonneg _).trans_lt h).not_ge hr0.le)
  obtain ⟨g, hg, hgx, hgr⟩ := exists_strictMono_norm_smul_self hτ hd hr0 hr x
  rw [← hgx]
  conv_lhs => rw [← hgr]
  exact hg.lt_iff_lt

/-- If `τ = 1` on the sphere of radius `r`, then `x ↦ τ x • x` keeps the closed ball of radius
`r`: `‖τ x • x‖ ≤ r ↔ ‖x‖ ≤ r`. -/
theorem norm_smul_self_le_iff (hτ : Differentiable ℝ τ) (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x)
    {r : ℝ} (hr : ∀ x : F, ‖x‖ = r → τ x = 1) (x : F) : ‖τ x • x‖ ≤ r ↔ ‖x‖ ≤ r := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact iff_of_false (fun h ↦ ((norm_nonneg _).trans h).not_gt hr0)
      (fun h ↦ ((norm_nonneg _).trans h).not_gt hr0)
  obtain ⟨g, hg, hgx, hgr⟩ := exists_strictMono_norm_smul_self hτ hd hr0 hr x
  rw [← hgx]
  conv_lhs => rw [← hgr]
  exact hg.le_iff_le

/-- If `τ = 1` on the sphere of radius `r`, then `x ↦ τ x • x` keeps that sphere:
`‖τ x • x‖ = r ↔ ‖x‖ = r`. -/
theorem norm_smul_self_eq_iff (hτ : Differentiable ℝ τ) (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x)
    {r : ℝ} (hr : ∀ x : F, ‖x‖ = r → τ x = 1) (x : F) : ‖τ x • x‖ = r ↔ ‖x‖ = r := by
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, norm_smul_self_le_iff hτ hd hr,
    norm_smul_self_lt_iff hτ hd hr]

section radialSmulDiffeomorph

variable [FiniteDimensional ℝ F] {n : WithTop ℕ∞} (hn : 1 ≤ n) (hτ : ContDiff ℝ n τ)
  (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → τ x = 1) {r : ℝ}
  (hr : ∀ x : F, ‖x‖ = r → τ x = 1)
include hr

/-- If `τ = 1` on the sphere of radius `r`, the preimage of `ball 0 r` under
`radialSmulDiffeomorph` is `ball 0 r`. -/
theorem preimage_radialSmulDiffeomorph_ball :
    radialSmulDiffeomorph hn hτ hd hR ⁻¹' ball 0 r = ball 0 r := by
  ext x
  simp [norm_smul_self_lt_iff (hτ.differentiable (by positivity)) hd hr]

/-- If `τ = 1` on the sphere of radius `r`, the preimage of `closedBall 0 r` under
`radialSmulDiffeomorph` is `closedBall 0 r`. -/
theorem preimage_radialSmulDiffeomorph_closedBall :
    radialSmulDiffeomorph hn hτ hd hR ⁻¹' closedBall 0 r = closedBall 0 r := by
  ext x
  simp [norm_smul_self_le_iff (hτ.differentiable (by positivity)) hd hr]

/-- If `τ = 1` on the sphere of radius `r`, the preimage of `sphere 0 r` under
`radialSmulDiffeomorph` is `sphere 0 r`. -/
theorem preimage_radialSmulDiffeomorph_sphere :
    radialSmulDiffeomorph hn hτ hd hR ⁻¹' sphere 0 r = sphere 0 r := by
  ext x
  simp [norm_smul_self_eq_iff (hτ.differentiable (by positivity)) hd hr]

/-- If `τ = 1` on the sphere of radius `r`, `radialSmulDiffeomorph` maps `ball 0 r` onto
itself. -/
theorem image_radialSmulDiffeomorph_ball :
    radialSmulDiffeomorph hn hτ hd hR '' ball 0 r = ball 0 r := by
  conv_lhs => rw [← preimage_radialSmulDiffeomorph_ball hn hτ hd hR hr]
  exact (radialSmulDiffeomorph hn hτ hd hR).toEquiv.surjective.image_preimage _

/-- If `τ = 1` on the sphere of radius `r`, `radialSmulDiffeomorph` maps `closedBall 0 r` onto
itself. -/
theorem image_radialSmulDiffeomorph_closedBall :
    radialSmulDiffeomorph hn hτ hd hR '' closedBall 0 r = closedBall 0 r := by
  conv_lhs => rw [← preimage_radialSmulDiffeomorph_closedBall hn hτ hd hR hr]
  exact (radialSmulDiffeomorph hn hτ hd hR).toEquiv.surjective.image_preimage _

/-- If `τ = 1` on the sphere of radius `r`, `radialSmulDiffeomorph` maps `sphere 0 r` onto
itself. -/
theorem image_radialSmulDiffeomorph_sphere :
    radialSmulDiffeomorph hn hτ hd hR '' sphere 0 r = sphere 0 r := by
  conv_lhs => rw [← preimage_radialSmulDiffeomorph_sphere hn hτ hd hR hr]
  exact (radialSmulDiffeomorph hn hτ hd hR).toEquiv.surjective.image_preimage _

end radialSmulDiffeomorph


section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of `q ↦ R / √(q + c)` where `q + c > 0`. -/
private theorem hasDerivAt_div_sqrt_add {R c q : ℝ} (h : 0 < q + c) :
    HasDerivAt (fun q ↦ R / √(q + c)) (-(R * (1 / (2 * √(q + c)))) / √(q + c) ^ 2) q := by
  convert (hasDerivAt_const q R).div (((hasDerivAt_id q).add_const c).sqrt h.ne')
    (Real.sqrt_pos.2 h).ne' using 1
  · ext x
    simp
  · simp

/-- For `m q = R / √(q + c)` with `R, c > 0`, `m + 2 q m'` is positive on `[0, ∞)`: it is
`R c / (q + c) ^ (3 / 2)`. -/
private theorem div_sqrt_add_two_mul_deriv_pos {R c q : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hq : 0 ≤ q) : 0 < R / √(q + c) + deriv (fun q ↦ R / √(q + c)) q * (2 * q) := by
  have hu : 0 < q + c := by linarith
  rw [(hasDerivAt_div_sqrt_add hu).deriv]
  have : R / √(q + c) + -(R * (1 / (2 * √(q + c)))) / √(q + c) ^ 2 * (2 * q) =
      R * c / (√(q + c) * (q + c)) := by
    field_simp
    rw [Real.sq_sqrt hu.le]
    ring
  rw [this]
  positivity

/-- For `R, c > 0` and `s ≥ 0`, `s * R / √(s ^ 2 + c) < R`. -/
private theorem mul_div_sqrt_add_lt {R c s : ℝ} (hR : 0 < R) (hc : 0 < c) (hs : 0 ≤ s) :
    s * (R / √(s ^ 2 + c)) < R := by
  have hlt : s < √(s ^ 2 + c) := by
    rw [Real.lt_sqrt hs]; linarith
  calc s * (R / √(s ^ 2 + c)) = R * (s / √(s ^ 2 + c)) := by ring
    _ < R * 1 := mul_lt_mul_of_pos_left ((div_lt_one (hs.trans_lt hlt)).2 hlt) hR
    _ = R := mul_one R

/-- For `R, c > 0`, `s * R / √(s ^ 2 + c)` is at least any given `y < R` for some `s ≥ t`. -/
private theorem exists_le_mul_div_sqrt_add {R c y : ℝ} (hR : 0 < R) (hc : 0 < c) (hy : y < R)
    {t : ℝ} (ht : 0 ≤ t) : ∃ s, t ≤ s ∧ y ≤ s * (R / √(s ^ 2 + c)) := by
  rcases le_or_gt y 0 with hy0 | hy0
  · exact ⟨t, le_rfl, hy0.trans (mul_nonneg ht (div_nonneg hR.le (Real.sqrt_nonneg _)))⟩
  set s := max t √(y ^ 2 * c / (R ^ 2 - y ^ 2))
  have hR2 : 0 < R ^ 2 - y ^ 2 := by nlinarith
  have hs : 0 ≤ s := ht.trans (le_max_left _ _)
  have hs2 : y ^ 2 * c / (R ^ 2 - y ^ 2) ≤ s ^ 2 := by
    rw [← Real.sqrt_le_left hs]
    exact le_max_right _ _
  refine ⟨s, le_max_left _ _, ?_⟩
  have hu : 0 < s ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg s) hc
  rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 hu)]
  have h1 : y ^ 2 * (s ^ 2 + c) ≤ (s * R) ^ 2 := by
    rw [div_le_iff₀ hR2] at hs2; nlinarith
  calc y * √(s ^ 2 + c) = √(y ^ 2 * (s ^ 2 + c)) := by
        rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy0.le]
    _ ≤ √((s * R) ^ 2) := Real.sqrt_le_sqrt h1
    _ = s * R := Real.sqrt_sq (mul_nonneg hs hR.le)

/-- Gluing a profile: if `φ` is a smooth antitone transition from `1` (up to `b`) to `0` (from
`a ≤ R ^ 2` on), and `m ≥ 1` on `[0, a]` has `m + 2 q m' > 0` and `s * m (s ^ 2)` below `R` and
close to `R` past `√a`, then `k = φ + (1 - φ) * m` has the properties of `exists_profile_ball`. -/
private theorem exists_profile_of_glue {φ m : ℝ → ℝ} {a b R : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ q, 0 ≤ φ q) (hφ1 : ∀ q, φ q ≤ 1) (hφm : Antitone φ) (hφb : ∀ q ≤ b, φ q = 1)
    (hφa : ∀ q, a ≤ q → φ q = 0) (hm : ∀ q, 0 ≤ q → ContDiffAt ℝ ∞ m q)
    (hm1 : ∀ q, 0 ≤ q → q ≤ a → 1 ≤ m q) (hmd : ∀ q, 0 ≤ q → 0 < m q + deriv m q * (2 * q))
    (haR : a ≤ R ^ 2) (hmR : ∀ s, 0 ≤ s → s * m (s ^ 2) < R)
    (hmy : ∀ y < R, ∃ s, 0 ≤ s ∧ a ≤ s ^ 2 ∧ y ≤ s * m (s ^ 2)) :
    ∃ k : ℝ → ℝ, (∀ q, 0 ≤ q → ContDiffAt ℝ ∞ k q) ∧ (∀ q ≤ b, k q = 1) ∧
      (∀ q, 0 ≤ q → 0 < k q + deriv k q * (2 * q)) ∧ (∀ s, 0 ≤ s → s * k (s ^ 2) < R) ∧
      ∀ y < R, ∃ s, 0 ≤ s ∧ y ≤ s * k (s ^ 2) := by
  have hR0 : 0 < R := by simpa using hmR 0 le_rfl
  refine ⟨fun q ↦ φ q + (1 - φ q) * m q,
    fun q hq ↦ hφ.contDiffAt.add ((contDiffAt_const.sub hφ.contDiffAt).mul (hm q hq)),
    fun q hq ↦ by simp [hφb q hq], fun q hq ↦ ?_, fun s hs ↦ ?_, fun y hy ↦ ?_⟩
  · have hφd := (hφ.differentiable (by simp) q).hasDerivAt
    have hk : HasDerivAt (fun q ↦ φ q + (1 - φ q) * m q) _ q :=
      hφd.add ((hφd.const_sub 1).mul ((hm q hq).differentiableAt (by simp)).hasDerivAt)
    rw [hk.deriv]
    -- `φ' * (1 - m) ≥ 0`: up to `a`, `m ≥ 1`; past `a`, `φ` is locally `0`.
    have hB : 0 ≤ 2 * q * (deriv φ q * (1 - m q)) := by
      refine mul_nonneg (by linarith) ?_
      rcases le_or_gt q a with hqa | hqa
      · exact mul_nonneg_of_nonpos_of_nonpos hφm.deriv_nonpos (sub_nonpos.2 (hm1 q hq hqa))
      · have : deriv φ q = 0 := by
          rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ))
            ((eventually_ge_nhds hqa).mono fun x hx ↦ hφa x hx)]
          simp
        simp [this]
    have hC : 0 < φ q + (1 - φ q) * (m q + deriv m q * (2 * q)) := by
      rcases (hφ0 q).eq_or_lt with h | h
      · rw [← h]; simpa using hmd q hq
      · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith [hφ1 q]) (hmd q hq).le)
    beta_reduce
    nlinarith
  · -- `s * m (s ^ 2) < R`, and `s < R` where `φ (s ^ 2) ≠ 0`.
    have hk : s * (φ (s ^ 2) + (1 - φ (s ^ 2)) * m (s ^ 2)) =
        φ (s ^ 2) * s + (1 - φ (s ^ 2)) * (s * m (s ^ 2)) := by ring
    beta_reduce
    rw [hk]
    rcases (hφ0 (s ^ 2)).eq_or_lt with h | h
    · rw [← h]; simpa using hmR s hs
    · have hsa : s ^ 2 < a := by
        by_contra! h'
        rw [hφa _ h'] at h
        exact h.false
      have hsR : s < R := lt_of_pow_lt_pow_left₀ 2 hR0.le (hsa.trans_le haR)
      nlinarith [hφ1 (s ^ 2), hmR s hs]
  · obtain ⟨s, hs, hsa, hsy⟩ := hmy y hy
    exact ⟨s, hs, by simpa [hφa _ hsa] using hsy⟩

/-- A profile for a radial map of `E` onto `ball 0 R` that fixes `ball 0 r`: a function `k` of
`q = ‖x‖ ^ 2`, smooth on `[0, ∞)`, equal to `1` up to `r ^ 2`, such that `s ↦ s * k (s ^ 2)` has
positive derivative and values below `R` that come arbitrarily close to `R`. It is
`k = φ + (1 - φ) * m`, where `m q = R / √(q + c)` and `φ` is a smooth transition from `1` to `0`
on `[r ^ 2, a]`, with `a + c = R ^ 2`. -/
private theorem exists_profile_ball {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ k : ℝ → ℝ, (∀ q, 0 ≤ q → ContDiffAt ℝ ∞ k q) ∧ (∀ q ≤ r ^ 2, k q = 1) ∧
      (∀ q, 0 ≤ q → 0 < k q + deriv k q * (2 * q)) ∧ (∀ s, 0 ≤ s → s * k (s ^ 2) < R) ∧
      ∀ y < R, ∃ s, 0 ≤ s ∧ y ≤ s * k (s ^ 2) := by
  set a := ((r + R) / 2) ^ 2
  have ha : r ^ 2 < a := by simp only [a]; gcongr; linarith
  have hR0 : 0 < R := hr.trans hrR
  have hc : 0 < R ^ 2 - a := by simp only [a]; nlinarith
  refine exists_profile_of_glue (φ := fun q ↦ Real.smoothTransition ((a - q) / (a - r ^ 2)))
    (m := fun q ↦ R / √(q + (R ^ 2 - a))) (a := a)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun _ ↦ Real.smoothTransition.nonneg _)
    (fun _ ↦ Real.smoothTransition.le_one _)
    (fun _ _ hxy ↦ Real.smoothTransition.monotone (by gcongr))
    (fun _ hq ↦ Real.smoothTransition.one_of_one_le ((one_le_div₀ (by linarith)).2 (by linarith)))
    (fun _ hq ↦ Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    (fun q hq ↦ ?_) (fun q hq hqa ↦ ?_) (fun q hq ↦ div_sqrt_add_two_mul_deriv_pos hR0 hc hq)
    (pow_le_pow_left₀ (by linarith) (by linarith) 2) (fun s hs ↦ mul_div_sqrt_add_lt hR0 hc hs)
    (fun y hy ↦ ?_)
  · have hu : 0 < q + (R ^ 2 - a) := by linarith
    exact contDiffAt_const.div ((Real.contDiffAt_sqrt hu.ne').comp q (by fun_prop))
      (Real.sqrt_pos.2 hu).ne'
  · rw [one_le_div₀ (Real.sqrt_pos.2 (by linarith)), Real.sqrt_le_left hR0.le]
    linarith
  · obtain ⟨s, hs, hsy⟩ := exists_le_mul_div_sqrt_add hR0 hc hy (t := (r + R) / 2) (by linarith)
    exact ⟨s, by linarith, pow_le_pow_left₀ (by linarith) hs 2, hsy⟩

/-- **A smooth embedding of `E` onto a ball that fixes a smaller ball.** For `E` a
finite-dimensional real inner product space and `r < R` with `0 < R`, there is a smooth embedding
`σ : E → E` with range `ball 0 R` that is the identity on `ball 0 r`. It is radial: there is a
strictly increasing `g : ℝ → ℝ` with `g 0 = 0` and `σ x = (g ‖x‖ / ‖x‖) • x` for every `x`, so
that `σ` sends each ray from `0` into itself, increasingly, and `‖σ x‖ = g ‖x‖`. -/
theorem exists_isSmoothEmbedding_range_eq_ball_eqOn_id [FiniteDimensional ℝ E] {r R : ℝ}
    (hR : 0 < R) (hrR : r < R) :
    ∃ σ : E → E, Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ ∧ range σ = ball 0 R ∧
      EqOn σ id (ball 0 r) ∧
      ∃ g : ℝ → ℝ, StrictMono g ∧ g 0 = 0 ∧ ∀ x, σ x = (g ‖x‖ / ‖x‖) • x := by
  -- Reduce to `0 < r`.
  wlog hr : 0 < r generalizing r
  · obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := this (r := R / 2) (by linarith) (by linarith)
    exact ⟨σ, h₁, h₂, h₃.mono (ball_subset_ball (by linarith)), h₄⟩
  obtain ⟨k, hk, hk1, hkd, hkR, hky⟩ := exists_profile_ball hr hrR
  set τ : E → ℝ := fun x ↦ k (‖x‖ ^ 2)
  have hτ : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun x ↦
    (hk _ (sq_nonneg _)).comp x (contDiff_norm_sq ℝ).contDiffAt
  have hτ' : Differentiable ℝ τ := hτ.differentiable (by simp)
  have hd (x : E) : 0 < τ x + fderiv ℝ τ x x := by
    have h := fderiv_comp_norm_sq_apply_self ((hk _ (sq_nonneg ‖x‖)).differentiableAt (by simp))
    simp only [τ, h, smul_eq_mul]
    linarith [hkd _ (sq_nonneg ‖x‖)]
  -- `g s = s * k (s ^ 2)` has derivative `k q + 2 q k' q`, `q = s ^ 2`.
  have hgd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s * k (s ^ 2))
      (k (s ^ 2) + deriv k (s ^ 2) * (2 * s ^ 2)) s := by
    have h := ((hk _ (sq_nonneg s)).differentiableAt (by simp)).hasDerivAt.comp
      (h := fun s : ℝ ↦ s ^ 2) s
      (hasDerivAt_pow 2 s)
    convert (hasDerivAt_id' s).mul h using 1
    · rfl
    · push_cast [Function.comp_apply]
      ring
  have hg : StrictMono fun s : ℝ ↦ s * k (s ^ 2) :=
    strictMono_of_hasDerivAt_pos hgd fun s ↦ hkd _ (sq_nonneg s)
  refine ⟨fun x ↦ τ x • x,
    (isLocalDiffeomorph_smul_self (n := ∞) (by simp) hτ hd).isSmoothEmbedding (by simp)
      (injective_smul_self hτ' hd),
    range_smul_self_eq_ball (k := fun s ↦ k (s ^ 2))
      (continuous_iff_continuousAt.2 fun s ↦ (hgd s).continuousAt).continuousOn
      (fun s hs ↦ by simpa using (hg hs).le) hkR hky, fun x hx ↦ ?_,
    ⟨fun s ↦ s * k (s ^ 2), hg, by simp, fun x ↦ ?_⟩⟩
  · have : ‖x‖ ^ 2 ≤ r ^ 2 := by
      have := mem_ball_zero_iff.1 hx
      gcongr
    simp [τ, hk1 _ this]
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    simp only [τ]
    rw [mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hx)]

end Ball

end SymplecticGeometry

end
