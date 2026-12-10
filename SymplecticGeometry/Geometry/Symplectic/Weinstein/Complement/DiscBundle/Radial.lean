/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Basic

/-!
# The radial time of the model disc bundle

For `k > 0` and `π k ε² < 1`, the radius `ρ = radialRadius k ε` of
`Complement/Liouville/Basic.lean` is a decreasing diffeomorphism from `(-∞, T)`, where
`T = -log (1 - π k ε²)`, onto the radii `r > 0` with `π k r² < 1`. This file gives its inverse,
the **radial time** `u(r) = log ((1 - π k r²) / (1 - π k ε²))`, and uses it to write the
punctured disc bundle of area `1/k` as `S × (-∞, T)`, where `S` is the bundle of unitary frames
of `PowerBundle Q k`. In this time coordinate the model primitive
`λ₀ = (r² / 2 - c) A_S`, `c = (2 π k)⁻¹`, is `e^u` times its value on the slice `r = ε`, since
`ρ(u)² / 2 - c = (ε² / 2 - c) e^u`.

## Main definitions

* `SymplecticGeometry.radialTime k ε`: the radial time `u(r)`.
* `SymplecticGeometry.PowerBundle.discBundleRadialPartialDiffeomorph IB Q hk hε`: the map
  `(φ, u) ↦ discBundlePolar (φ, ρ u)`, a partial diffeomorphism from the pairs with `u < T` onto
  the points of the disc bundle of area `1/k` whose vector is nonzero.

## Main results

* `SymplecticGeometry.exp_radialTime`, `SymplecticGeometry.radialTime_radialRadius`,
  `SymplecticGeometry.radialRadius_radialTime`: the radial time inverts the radius.
* `SymplecticGeometry.radialTime_lt_neg_log`: the radial time of a positive radius is below `T`;
  `SymplecticGeometry.radialTime_nonneg`: that of a radius `r ≤ ε` is nonnegative.
* `SymplecticGeometry.contDiffOn_radialTime`, `SymplecticGeometry.mdifferentiableAt_radialTime`:
  it is smooth, hence differentiable, where `π k r² < 1`.
* `SymplecticGeometry.PowerBundle.spherePrimitive_apply_mfderiv_radialRadius`: along
  `(φ, u) ↦ (φ, ρ u)`, for `u < T`, the model primitive pulls back to `e^u` times its pull-back to
  the slice `r = ε`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A,
  Corollary 8.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff Topology

/-- Tau Ceti's line `ℂ` on which the circle acts through the character `z ↦ zᵏ`. -/
local notation "𝕃[" k "]" => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

namespace SymplecticGeometry

/-! ### The radial time -/

section RadialTime

variable {k ε r t : ℝ}

/-- The **radial time** `u(r) = log ((1 - π k r²) / (1 - π k ε²))`. For `k > 0` and
`π k ε² < 1` it inverts the radius `radialRadius k ε` on the radii `r ≥ 0` with `π k r² < 1`
(`radialRadius_radialTime`, `radialTime_radialRadius`), and it vanishes at `r = ε`. -/
def radialTime (k ε r : ℝ) : ℝ :=
  log ((1 - π * k * r ^ 2) / (1 - π * k * ε ^ 2))

theorem radialTime_def (k ε r : ℝ) :
    radialTime k ε r = log ((1 - π * k * r ^ 2) / (1 - π * k * ε ^ 2)) :=
  (rfl)

/-- The exponential of the radial time is `(1 - π k r²) / (1 - π k ε²)`. -/
theorem exp_radialTime (hε : π * k * ε ^ 2 < 1) (hr : π * k * r ^ 2 < 1) :
    exp (radialTime k ε r) = (1 - π * k * r ^ 2) / (1 - π * k * ε ^ 2) := by
  rw [radialTime_def, exp_log (div_pos (by linarith) (by linarith))]

/-- The radial time of `ε` is `0`. -/
@[simp]
theorem radialTime_self (k ε : ℝ) : radialTime k ε ε = 0 := by
  by_cases h : 1 - π * k * ε ^ 2 = 0
  · rw [radialTime_def, h, div_zero, log_zero]
  · rw [radialTime_def, div_self h, log_one]

/-- The radial time of the radius at a time `t ≤ -log (1 - π k ε²)` is `t`. -/
theorem radialTime_radialRadius (hk : 0 < k) (hε : π * k * ε ^ 2 < 1)
    (ht : t ≤ -log (1 - π * k * ε ^ 2)) : radialTime k ε (radialRadius k ε t) = t := by
  rw [radialTime_def, mul_sq_radialRadius hk hε ht, sub_sub_cancel,
    mul_div_cancel_left₀ _ (by linarith), log_exp]

/-- The radius at the radial time of a radius `r ≥ 0` with `π k r² < 1` is `r`. -/
theorem radialRadius_radialTime (hk : 0 < k) (hε : π * k * ε ^ 2 < 1) (hr₀ : 0 ≤ r)
    (hr : π * k * r ^ 2 < 1) : radialRadius k ε (radialTime k ε r) = r := by
  have hA : 0 < 1 - π * k * ε ^ 2 := by linarith
  rw [radialRadius_def, exp_radialTime hε hr, mul_div_cancel₀ _ hA.ne', sub_sub_cancel,
    mul_div_cancel_left₀ _ (mul_pos pi_pos hk).ne', sqrt_sq hr₀]

/-- The radial time of a radius `r > 0` with `π k r² < 1` is below `-log (1 - π k ε²)`. -/
theorem radialTime_lt_neg_log (hk : 0 < k) (hε : π * k * ε ^ 2 < 1) (hr₀ : 0 < r)
    (hr : π * k * r ^ 2 < 1) : radialTime k ε r < -log (1 - π * k * ε ^ 2) := by
  have hA : 0 < 1 - π * k * ε ^ 2 := by linarith
  rw [radialTime_def, log_div (by linarith) hA.ne', sub_lt_iff_lt_add, neg_add_cancel,
    log_neg_iff (by linarith)]
  have : 0 < π * k * r ^ 2 := by positivity
  linarith

/-- The radial time of a radius `0 ≤ r ≤ ε` is nonnegative, for `k > 0` and `π k ε² < 1`. -/
theorem radialTime_nonneg (hk : 0 < k) (hε : π * k * ε ^ 2 < 1) (hr₀ : 0 ≤ r) (hrε : r ≤ ε) :
    0 ≤ radialTime k ε r := by
  have hA : 0 < 1 - π * k * ε ^ 2 := by linarith
  have : π * k * r ^ 2 ≤ π * k * ε ^ 2 := by
    have := hk.le
    gcongr
  rw [radialTime_def]
  exact log_nonneg ((one_le_div hA).2 (by linarith))

/-- The radial time is smooth on the radii with `π k r² < 1`. -/
theorem contDiffOn_radialTime (hε : π * k * ε ^ 2 < 1) :
    ContDiffOn ℝ ∞ (radialTime k ε) {r | π * k * r ^ 2 < 1} := by
  rw [funext (radialTime_def k ε)]
  refine ContDiffOn.log (by fun_prop) fun r hr ↦ ?_
  exact (div_pos (by simp only [mem_ofPred_eq] at hr; linarith) (by linarith)).ne'

/-- The radial time is differentiable at the radii with `π k r² < 1`. -/
theorem mdifferentiableAt_radialTime (hε : π * k * ε ^ 2 < 1) (hr : π * k * r ^ 2 < 1) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (radialTime k ε) r :=
  (((contDiffOn_radialTime hε).contDiffAt
    ((Continuous.continuousAt (by fun_prop)).eventually_lt_const hr)).differentiableAt
      (by simp)).mdifferentiableAt

end RadialTime

/-! ### The punctured disc bundle in radial time -/

namespace PowerBundle

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] {k : ℤ} {ε : ℝ}

variable (IB Q) in
/-- **The punctured disc bundle in radial time.** For `k > 0` and `π k ε² < 1`, the map
`(φ, u) ↦ discBundlePolar (φ, ρ u)`, with `ρ = radialRadius k ε`, restricted to the pairs with
`u < -log (1 - π k ε²)`, is a smooth diffeomorphism onto the points of the disc bundle of area
`1/k` whose vector is nonzero. Its inverse sends `v` to its normalized frame and the radial time
of `‖v‖`. -/
def discBundleRadialPartialDiffeomorph (hk : 0 < k) (hε : π * k * ε ^ 2 < 1) :
    PartialDiffeomorph ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, 𝕃[k]))
      (ManifoldTotalSpace Circle (Fiber ℂ (𝕃[k]) (PowerBundle Q k) ℂ) × ℝ)
      (discBundleOpens Q k) ∞ :=
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  let D := discBundlePolarPartialDiffeomorph IB Q k
  let s : Set (ManifoldTotalSpace Circle (Fiber ℂ (𝕃[k]) (PowerBundle Q k) ℂ) × ℝ) :=
    {p | p.2 < -log (1 - π * k * ε ^ 2)}
  have hD (p) (hp : p ∈ s) : (p.1, radialRadius k ε p.2) ∈ D.source := by
    rw [discBundlePolarPartialDiffeomorph_source]
    exact ⟨radialRadius_pos hk' hε hp, mul_sq_radialRadius_lt_one hk' hε hp⟩
  have hDs (y) (hy : y ∈ D.target) : D.symm y ∈ D.source := D.map_target hy
  have hDs' (y) (hy : y ∈ D.target) : 0 < (D.symm y).2 ∧ π * k * (D.symm y).2 ^ 2 < 1 := by
    have h := hDs y hy
    rw [discBundlePolarPartialDiffeomorph_source] at h
    exact h
  { toFun p := discBundlePolar Q k (p.1, radialRadius k ε p.2)
    invFun y := ((D.symm y).1, radialTime k ε (D.symm y).2)
    source := s
    target := D.target
    map_source' p hp := by
      rw [← coe_discBundlePolarPartialDiffeomorph IB Q k]
      exact D.map_source (hD p hp)
    map_target' y hy := radialTime_lt_neg_log hk' hε (hDs' y hy).1 (hDs' y hy).2
    left_inv' p hp := by
      have h : D.symm (D (p.1, radialRadius k ε p.2)) = (p.1, radialRadius k ε p.2) :=
        D.left_inv (hD p hp)
      rw [coe_discBundlePolarPartialDiffeomorph] at h
      rw [h, radialTime_radialRadius hk' hε (le_of_lt hp)]
    right_inv' y hy := by
      dsimp only
      rw [radialRadius_radialTime hk' hε (hDs' y hy).1.le (hDs' y hy).2, Prod.mk.eta,
        ← coe_discBundlePolarPartialDiffeomorph IB Q k]
      exact D.right_inv hy
    open_source := isOpen_lt continuous_snd continuous_const
    open_target := D.open_target
    contMDiffOn_toFun := by
      have hρ : ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun p : ManifoldTotalSpace Circle (Fiber ℂ (𝕃[k]) (PowerBundle Q k) ℂ) × ℝ ↦
            radialRadius k ε p.2) s :=
        (contDiffOn_radialRadius hk' hε).contMDiffOn.comp contMDiff_snd.contMDiffOn
          fun _ hp ↦ hp
      rw [← coe_discBundlePolarPartialDiffeomorph IB Q k]
      exact D.contMDiffOn.comp (contMDiff_fst.contMDiffOn.prodMk hρ) hD
    contMDiffOn_invFun := by
      have hu : ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ∞
          (fun q : ManifoldTotalSpace Circle (Fiber ℂ (𝕃[k]) (PowerBundle Q k) ℂ) × ℝ ↦
            (q.1, radialTime k ε q.2)) D.source :=
        contMDiff_fst.contMDiffOn.prodMk ((contDiffOn_radialTime hε).contMDiffOn.comp
          contMDiff_snd.contMDiffOn fun q hq ↦ by
            rw [discBundlePolarPartialDiffeomorph_source] at hq
            exact hq.2)
      exact hu.comp D.symm.contMDiffOn hDs }

section RadialPartialDiffeomorph

variable (IB Q)
variable (hk : 0 < k) (hε : π * k * ε ^ 2 < 1)

/-- The radial partial diffeomorphism is `(φ, u) ↦ discBundlePolar (φ, ρ u)`. -/
@[simp]
theorem coe_discBundleRadialPartialDiffeomorph :
    ⇑(discBundleRadialPartialDiffeomorph IB Q hk hε) =
      fun p ↦ discBundlePolar Q k (p.1, radialRadius k ε p.2) :=
  (rfl)

/-- The radial partial diffeomorphism is defined on the pairs `(φ, u)` with
`u < -log (1 - π k ε²)`. -/
@[simp]
theorem discBundleRadialPartialDiffeomorph_source :
    (discBundleRadialPartialDiffeomorph IB Q hk hε).source =
      {p | p.2 < -log (1 - π * k * ε ^ 2)} :=
  (rfl)

/-- The image of the radial partial diffeomorphism is the set of the points of the disc bundle
whose vector is nonzero, that of the polar coordinates. -/
@[simp]
theorem discBundleRadialPartialDiffeomorph_target :
    (discBundleRadialPartialDiffeomorph IB Q hk hε).target =
      (discBundlePolarPartialDiffeomorph IB Q k).target :=
  (rfl)

/-- A point of the disc bundle lies in the image of the radial partial diffeomorphism exactly when
its vector has positive norm. -/
theorem mem_discBundleRadialPartialDiffeomorph_target_iff {y : discBundleOpens Q k} :
    y ∈ (discBundleRadialPartialDiffeomorph IB Q hk hε).target ↔
      0 < ‖((ManifoldTotalSpace.homeomorph (𝕃[k]) (PowerBundle Q k)).symm y).snd‖ := by
  rw [discBundleRadialPartialDiffeomorph_target, mem_discBundlePolarPartialDiffeomorph_target_iff]

/-- At a point of the disc bundle whose vector is nonzero, the second coordinate of the inverse of
the radial partial diffeomorphism, the radial time, is less than `-log (1 - π k ε²)`. -/
theorem discBundleRadialPartialDiffeomorph_symm_apply_snd_lt {y : discBundleOpens Q k}
    (hy : 0 < ‖((ManifoldTotalSpace.homeomorph (𝕃[k]) (PowerBundle Q k)).symm y).snd‖) :
    ((discBundleRadialPartialDiffeomorph IB Q hk hε).toPartialEquiv.symm y).2 <
      -log (1 - π * k * ε ^ 2) := by
  have h := (discBundleRadialPartialDiffeomorph IB Q hk hε).map_target
    ((mem_discBundleRadialPartialDiffeomorph_target_iff IB Q hk hε).2 hy)
  rw [discBundleRadialPartialDiffeomorph_source, mem_ofPred_eq] at h
  exact h

/-- The inverse of the radial partial diffeomorphism is that of the polar coordinates, followed
by the radial time on the radius. -/
@[simp]
theorem discBundleRadialPartialDiffeomorph_symm_apply (y : discBundleOpens Q k) :
    (discBundleRadialPartialDiffeomorph IB Q hk hε).toPartialEquiv.symm y =
      (((discBundlePolarPartialDiffeomorph IB Q k).toPartialEquiv.symm y).1,
        radialTime k ε ((discBundlePolarPartialDiffeomorph IB Q k).toPartialEquiv.symm y).2) :=
  (rfl)

/-- At time `0` the radial partial diffeomorphism is the polar map on the slice `r = ε`. -/
theorem discBundleRadialPartialDiffeomorph_apply_zero (hε₀ : 0 ≤ ε)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (𝕃[k]) (PowerBundle Q k) ℂ)) :
    discBundleRadialPartialDiffeomorph IB Q hk hε (φ, 0) = discBundlePolar Q k (φ, ε) := by
  simp only [coe_discBundleRadialPartialDiffeomorph, radialRadius_zero (Int.cast_pos.2 hk) hε₀]

end RadialPartialDiffeomorph

/-! ### The model primitive in radial time -/

section Primitive

variable {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1}

/-- **The model primitive in radial time.** For `k > 0` and `π k ε² < 1`, let
`ρ = radialRadius k ε`. Along the map `(φ, u) ↦ (φ, ρ u)` of `S × ℝ`, at a point with
`u < -log (1 - π k ε²)`, the model primitive `spherePrimitive k hα` pulls back to `e^u` times its
pull-back to the slice `r = ε`, evaluated on the `S`-component of the tangent vector, since
`ρ(u)² / 2 - c = (ε² / 2 - c) e^u` for `c = (2 π k)⁻¹`. -/
theorem spherePrimitive_apply_mfderiv_radialRadius (hk : 0 < k) (hε : π * k * ε ^ 2 < 1)
    (hα : IsCircleConnectionForm α)
    {p : ManifoldTotalSpace Circle (Fiber ℂ (𝕃[k]) (PowerBundle Q k) ℂ) × ℝ}
    (hp : p.2 < -log (1 - π * k * ε ^ 2))
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    (spherePrimitive k hα).val (Prod.map id (radialRadius k ε) p)
        ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ))
          (Prod.map id (radialRadius k ε)) p v] =
      exp p.2 * (SmoothForm.mpullback (fun φ ↦ (φ, ε)) (contMDiff_id.prodMk contMDiff_const)
        (spherePrimitive k hα)).val p.1 ![v.1] := by
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  rw [spherePrimitive_apply, mfderiv_prodMap_apply_fst (mdifferentiableAt_radialRadius hk' hε hp),
    mfderiv_id, mpullback_prodMk_spherePrimitive]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, SetLike.val_smul, Pi.smul_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.coe_id']
  have hsq := mul_sq_radialRadius hk' hε hp.le
  rw [← mul_assoc]
  congr 1
  field_simp
  linear_combination hsq

end Primitive

end PowerBundle

end SymplecticGeometry
