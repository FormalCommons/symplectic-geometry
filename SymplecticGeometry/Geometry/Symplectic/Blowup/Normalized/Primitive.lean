/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Blowup.Normalized.Family
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Basic
import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Potential
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Symplectic.Complex.Radial
import SymplecticGeometry.Geometry.Symplectic.Moser.Stability

/-!
# Smooth compactly supported primitives along a family of normalized ball embeddings

Fix a weight `0 < l` and a radius `0 < c`. This file first builds one two-form `θ` on the model
blowup `BlowupModel n` that is `π^* ω₀` off `L(c) = closedNbhd n c`, for `π` the blowdown, and
shows that, along any smooth family of collars `ε t` with `c < l + ε t`, the forms
`ω̃_{l,ε t} - θ = profileForm n l (ε t) - θ` have primitives `α t` that form a smooth family in
`t` and vanish off `L(l + ε t)`. It then pushes these forward to the blowup of a manifold along
the lifts `ψ̃_t` of a family of normalized ball embeddings of weight `l` and widths `ε t`.

The form is `θ = ω̃_l - π^* ω_k`, for `ω̃_l = blowupForm n l` and `ω_k` the form of the potential
`k(|z|²)` on `E = ℂⁿ⁺¹`, where `k(s) = (1 - ρ(s)) l² log s` and `ρ` is a smooth bump function
(`ContDiffBump`) that is `1` near `0` and `0` on `[c², ∞)`. As `k` vanishes near `0`, it is smooth
on `ℝ`. Off the divisor, `θ - π^* ω₀` is the radial potential form of `ρ(s) l² log s`, which
vanishes for `|z| > c`.

The primitive `α t` is the pull-back by the blowdown of `(1/4) J^* d (g_t(|z|²))`, for
`g_t = k + q_t` and `q_t = profileCorrection l (blowupProfile l (ε t))`. Written as
`g_t'(|z|²) (1/4) J^* d |z|²`, its coefficient is jointly smooth in `(t, z)`
(`contMDiff_blowupProfile_sub_sub_div`), and it vanishes
for `|z| > l + ε t`, where `g_t' = 0`. This follows the proofs of `isSmoothFamily_profileForm`
and `exists_mextDeriv_eq_correctionForm_sub` in `Blowup/Profile.lean`.

On the blowup of the manifold, take `c` below every width. All lifts agree on a neighbourhood of
`L(c)` and are injective, so one two-form `Θ` is pulled back to `θ` by every lift and is the
pull-back of `σ` by the blowdown off the image of `L(c)`; this follows the proof of
`IsNormalizedBallEmbedding.normalizedBlowupForm_eq_of_eqOn`. Each `α t` is pushed forward along
`ψ̃_t` and extended by zero, as in the proof of
`IsNormalizedBallEmbedding.exists_mextDeriv_eq_normalizedBlowupForm_sub`, to a primitive `B t`
of `ω̃_{ψ_t,l,ε t} - Θ`. The family `B` is smooth by
`IsNormalizedBallEmbedding.isSmoothFamily_of_eq_on_ballLift`, with the zero form off the lifted
balls, and `β t = B t - B 0`.

For one normalized ball embedding `ψ` and `0 < ε' ≤ ε`, the constant family `ψ` with widths
`(1 - t) ε + t ε'` and one weight `l` has such primitives, so Moser's theorem along a family
(`TauCeti.SmoothTwoForm.exists_diffeotopy_mpullback_eq_of_isSmoothFamily`) relates the forms of
width `ε` and `ε'` by a compactly supported diffeotopy of the blowup.

## Main results

* `SymplecticGeometry.BlowupModel.exists_isSmoothFamily_mextDeriv_eq_profileForm_sub`: the form
  `θ` and, for every smooth family of collars, the primitives `α t`.
* `IsNormalizedBallEmbedding.exists_isSmoothFamily_mextDeriv_eq_normalizedBlowupForm_sub`:
  along a family of normalized ball embeddings of one weight and smooth widths, the differences
  `ω̃_{ψ_t,l,ε t} - ω̃_{ψ_0,l,ε 0}` have primitives that form a smooth family and vanish off one
  compact set.
* `IsNormalizedBallEmbedding.exists_diffeotopy_normalizedBlowupForm_of_width_le`: shrinking the
  width of a normalized ball embedding changes its form only by a compactly supported diffeotopy.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.1,
  Theorem 7.1.21, and the proofs of Theorem 7.1.21 (v) and Theorem 7.1.23.
-/

public section

open Set TauCeti SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry.BlowupModel

variable (n : ℕ)

section Potential

variable (l : ℝ) (ρ : ContDiffBump (0 : ℝ))

/-- The potential `k(s) = (1 - ρ(s)) l² log s`, for a bump function `ρ` around `0`: it vanishes
near `0`, and is `l² log s` for `s ≥ ρ.rOut`. -/
private noncomputable def logPotential (s : ℝ) : ℝ := (1 - ρ s) * (l ^ 2 * Real.log s)

private theorem contDiff_logPotential : ContDiff ℝ ∞ (logPotential l ρ) := by
  refine contDiff_iff_contDiffAt.2 fun s ↦ ?_
  rcases eq_or_ne s 0 with rfl | hs
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) ρ.rIn_pos] with x hx
    simp [logPotential, ρ.one_of_mem_closedBall hx]
  · exact (contDiffAt_const.sub ρ.contDiffAt).mul
      (contDiffAt_const.mul (Real.contDiffAt_log.2 hs))

variable {l ρ}

/-- For `s > ρ.rOut`, `k = l² log` near `s`, so `k'(s) = l² / s`. -/
private theorem deriv_logPotential_of_lt {s : ℝ} (hs : ρ.rOut < s) :
    deriv (logPotential l ρ) s = l ^ 2 / s := by
  have hs0 : 0 < s := ρ.rOut_pos.trans hs
  have he : logPotential l ρ =ᶠ[nhds s] fun x ↦ l ^ 2 * Real.log x := by
    filter_upwards [ρ.eventuallyEq_zero_of_rOut_lt_dist <| by
      rw [Real.dist_0_eq_abs]; exact hs.trans_le (le_abs_self _)] with x hx
    simp [logPotential, hx]
  rw [he.deriv_eq, deriv_const_mul _ (Real.differentiableAt_log hs0.ne'), Real.deriv_log,
    div_eq_mul_inv]

end Potential

/-- The form `ω_k` on `E` of the potential `k(|z|²)`, for `k = logPotential l ρ`. -/
private noncomputable def logForm (l : ℝ) (ρ : ContDiffBump (0 : ℝ)) :
    SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ) :=
  (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)).potentialForm
    (SmoothForm.ofFunction (radialFunction (contDiff_logPotential l ρ)))

private theorem logForm_def (l : ℝ) (ρ : ContDiffBump (0 : ℝ)) :
    logForm n l ρ = (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)).potentialForm
      (SmoothForm.ofFunction (radialFunction (contDiff_logPotential l ρ))) :=
  (rfl)

/-- Off `L(c)`, for `ρ.rOut ≤ c²`, the form `ω̃_l - π^* ω_k` is `π^* ω₀`: off the divisor, the
difference is the radial potential form of `ρ(s) l² log s`, which vanishes for `s > c²`. -/
private theorem blowupForm_sub_logForm_apply_eq {l c : ℝ} {ρ : ContDiffBump (0 : ℝ)}
    (hc : 0 < c) (hρ : ρ.rOut ≤ c ^ 2) {y : BlowupModel n} (hy : y ∉ closedNbhd n c) :
    (blowupForm n l - SmoothForm.mpullback blowdown
        ((contMDiff_blowdown ∞).restrictScalars' ℝ) (logForm n l ρ)).val y =
      (SmoothForm.mpullback blowdown ((contMDiff_blowdown ∞).restrictScalars' ℝ)
        (ω₀E n)).val y := by
  have hk := contDiff_logPotential l ρ
  have hρl : ContDiffOn ℝ ∞ (fun s ↦ ρ s * (l ^ 2 * Real.log s)) (Ioi 0) :=
    ρ.contDiff.contDiffOn.mul
      (contDiffOn_const.mul (Real.contDiffOn_log.mono fun _ hs ↦ ne_of_gt hs))
  have hU : y ∈ offDivisorOpens n := mem_offDivisorOpens.2 fun h0 ↦
    hy (exceptionalDivisor_subset_closedNbhd hc h0)
  rw [← sub_eq_zero, ← Pi.sub_apply, ← Submodule.coe_sub]
  refine SmoothForm.apply_eq_of_mpullback_symm_mpullback_subtypeVal_apply_eq (τ := 0)
    (blowdownPuncturedDiffeomorph n) ⟨y, hU⟩ ?_
  have hθ : SmoothForm.mpullback (blowdownPuncturedDiffeomorph n).symm
      (blowdownPuncturedDiffeomorph n).symm.contMDiff
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
        (blowupForm n l - SmoothForm.mpullback blowdown
            ((contMDiff_blowdown ∞).restrictScalars' ℝ) (logForm n l ρ) -
          SmoothForm.mpullback blowdown ((contMDiff_blowdown ∞).restrictScalars' ℝ)
            (ω₀E n))) =
      radialPotentialForm (Fin (n + 1)) _ hρl := by
    rw [map_sub, map_sub, map_sub, map_sub, mpullback_blowdownDiffeomorph_symm_blowupForm,
      SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ contMDiff_subtypeVal
        blowdown_comp_subtypeVal_comp_blowdownPuncturedDiffeomorph_symm,
      SmoothForm.mpullback_congr _ contMDiff_subtypeVal
        blowdown_comp_subtypeVal_comp_blowdownPuncturedDiffeomorph_symm,
      logForm_def, mpullback_subtypeVal_potentialForm_radialFunction, ω₀E_def,
      ← radialPotentialForm_id contDiffOn_id,
      radialPotentialForm_congr (contDiffOn_add_mul_log l)
        (contDiffOn_id.add (hρl.add hk.contDiffOn)) fun s _ ↦ by
          simp only [logPotential, id]; ring,
      radialPotentialForm_add contDiffOn_id (hρl.add hk.contDiffOn),
      radialPotentialForm_add hρl hk.contDiffOn]
    abel
  have hy' : c < ‖complexToRealEuclidean (Fin (n + 1)) y.blowdown‖ :=
    notMem_closedNbhd_iff.1 hy
  have hx : ρ.rOut < ∑ i, ‖((blowdownPuncturedDiffeomorph n ⟨y, hU⟩ : puncturedSpace _) :
      Fin (n + 1) → ℂ) i‖ ^ 2 := by
    simp only [coe_blowdownPuncturedDiffeomorph_apply, ← norm_sq_complexToRealEuclidean]
    exact hρ.trans_lt (pow_lt_pow_left₀ hy' hc.le two_ne_zero)
  rw [hθ, map_zero, map_zero, radialPotentialForm_apply_eq_zero _ (c := 0) <| by
    filter_upwards [ρ.eventuallyEq_zero_of_rOut_lt_dist <| by
      rw [Real.dist_0_eq_abs]; exact hx.trans_le (le_abs_self _)] with s hs
    simp [hs]]
  rw [Submodule.coe_zero, Pi.zero_apply]

/-- For a smooth family of collars `ε t` with `ρ.rOut < (l + ε t)²`, the forms
`ω̃_{l,ε t} - (ω̃_l - π^* ω_k)` are `d α t` for a smooth family `α t` of one-forms that vanish
off `L(l + ε t)`: the pull-back by the blowdown of `(1/4) J^* d (g_t(|z|²))`, for
`g_t = k + profileCorrection l (blowupProfile l (ε t))`, whose derivative vanishes on
`[(l + ε t)², ∞)`. -/
private theorem exists_isSmoothFamily_mextDeriv_eq_profileForm_sub_logForm {l : ℝ}
    {ρ : ContDiffBump (0 : ℝ)} (hl : 0 < l) {ε : unitInterval → ℝ}
    (hε : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ ε) (hε0 : ∀ t, 0 < ε t) (hρε : ∀ t, ρ.rOut < (l + ε t) ^ 2) :
    ∃ α : unitInterval → SmoothForm 𝓘(ℝ, Fin (n + 1) → ℂ) (BlowupModel n) ℝ 1,
      IsSmoothFamily (𝓡∂ 1) α ∧
      (∀ t, mextDeriv (α t).val = (profileForm n l (ε t) - (blowupForm n l -
        SmoothForm.mpullback blowdown ((contMDiff_blowdown ∞).restrictScalars' ℝ)
          (logForm n l ρ))).val) ∧
      ∀ t, ∀ y ∉ closedNbhd n (l + ε t), (α t).val y = 0 := by
  set J := ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)
  have hπ := (contMDiff_blowdown (n := n) ∞).restrictScalars' ℝ
  have hk := contDiff_logPotential l ρ
  have hb (t : unitInterval) := isBlowupProfile_blowupProfile hl (hε0 t)
  set s := radialFunction (ι := Fin (n + 1)) contDiff_id
  have hk' : ContDiff ℝ ∞ (deriv (logPotential l ρ)) := (contDiff_infty_iff_deriv.1 hk).2
  -- The coefficient `g_t'(|z|²)`, jointly smooth in the parameter and the point.
  have ha : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Fin (n + 1) → ℂ)) 𝓘(ℝ) ∞
      fun p : unitInterval × (Fin (n + 1) → ℂ) ↦ deriv (logPotential l ρ) (s p.2) +
        (blowupProfile l (ε p.1) (s p.2) - s p.2 - l ^ 2) / s p.2 :=
    ((hk'.contMDiff.comp s.contMDiff).comp contMDiff_snd).add <|
      contMDiff_blowupProfile_sub_sub_div contMDiff_const (hε.comp contMDiff_fst)
        (s.contMDiff.comp contMDiff_snd) (fun _ ↦ hl) fun p ↦ hε0 p.1
  let a : unitInterval → C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), Fin (n + 1) → ℂ; ℝ⟯ := fun t ↦
    ⟨_, ha.comp (f := fun z ↦ (t, z)) (contMDiff_const.prodMk contMDiff_id)⟩
  have ha_apply (t : unitInterval) (z : Fin (n + 1) → ℂ) : a t z =
      deriv (logPotential l ρ) (s z) +
        (blowupProfile l (ε t) (s z) - s z - l ^ 2) / s z := (rfl)
  set ds := J.covectorComplexStructure (mextDerivₗ 𝓘(ℝ, Fin (n + 1) → ℂ) 0
    (SmoothForm.ofFunction s))
  refine ⟨fun t ↦ SmoothForm.mpullback blowdown hπ ((4 : ℝ)⁻¹ • SmoothForm.funSMulₗ (a t) ds),
    (((isSmoothFamily_const ds).funSMul_family a ha).smul _).mpullback _ _, fun t ↦ ?_,
    fun t y hy ↦ ?_⟩
  · -- The potential `g_t(|z|²)`, for `g_t = k + q_t`.
    have hg := hk.add (contDiff_profileCorrection (hb t))
    have hG : radialFunction hg = radialFunction hk + correctionPotential n l (ε t) :=
      ContMDiffMap.ext fun z ↦ by simp [correctionPotential_apply n (hb t)]
    have hd : J.covectorComplexStructure (mextDerivₗ 𝓘(ℝ, Fin (n + 1) → ℂ) 0
        (SmoothForm.ofFunction (radialFunction hg))) = SmoothForm.funSMulₗ (a t) ds :=
      covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt
        (g := fun x ↦ logPotential l ρ x + profileCorrection l (blowupProfile l (ε t)) x)
        (fun z ↦ by rw [radialFunction_apply, radialFunction_apply, id_eq]) fun z ↦ by
          rw [ha_apply]
          exact (hk.differentiable (by simp) _).hasDerivAt.add
            (hasDerivAt_profileCorrection (hb t) _)
    have h : mextDerivₗ 𝓘(ℝ, Fin (n + 1) → ℂ) 1 (SmoothForm.mpullback blowdown hπ
        ((4 : ℝ)⁻¹ • SmoothForm.funSMulₗ (a t) ds)) =
        profileForm n l (ε t) - (blowupForm n l - SmoothForm.mpullback blowdown hπ
          (logForm n l ρ)) := by
      rw [SmoothForm.mextDerivₗ_mpullback, ← hd, map_smul, ← potentialForm_def, hG,
        SmoothForm.ofFunction_add, map_add, profileForm_def, correctionForm_def, logForm_def,
        map_add]
      abel
    exact (mextDerivₗ_apply _ _ _).symm.trans (congrArg Subtype.val h)
  · -- Off `L(l + ε t)`, the coefficient `g_t'(|z|²)` vanishes.
    have hy' : l + ε t < ‖complexToRealEuclidean (Fin (n + 1)) y.blowdown‖ :=
      notMem_closedNbhd_iff.1 hy
    have hlε : 0 < l + ε t := add_pos hl (hε0 t)
    have hs : (l + ε t) ^ 2 < s y.blowdown := by
      rw [radialFunction_apply, id_eq]
      exact pow_lt_pow_left₀ hy' hlε.le two_ne_zero
    have hs0 : 0 < s y.blowdown := (by positivity : 0 < (l + ε t) ^ 2).trans hs
    have h0 : a t y.blowdown = 0 := by
      rw [ha_apply, deriv_logPotential_of_lt ((hρε t).trans hs),
        blowupProfile_of_ge hl (hε0 t) hs.le]
      field_simp
      ring
    ext v
    have h0y : ((a t).comp ⟨blowdown, hπ⟩) y = 0 := (ContMDiffMap.comp_apply _ _ _).trans h0
    simp [h0y]

/-- **Smooth compactly supported primitives of the model forms `ω̃_{l,ε t}`.** Fix `0 < l` and
`0 < c`. There is a two-form `θ` on the model blowup that is `π^* ω₀` off `L(c)`, for `π` the
blowdown, such that for every smooth family of collars `ε : unitInterval → ℝ` with `0 < ε t` and
`c < l + ε t`, the differences `ω̃_{l,ε t} - θ` are the exterior derivatives of a smooth family of
one-forms `α t`, each vanishing off `L(l + ε t)`. -/
theorem exists_isSmoothFamily_mextDeriv_eq_profileForm_sub {l c : ℝ} (hl : 0 < l) (hc : 0 < c) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) (BlowupModel n),
      (∀ y ∉ closedNbhd n c, θ.val y =
        (SmoothForm.mpullback blowdown ((contMDiff_blowdown ∞).restrictScalars' ℝ)
          (ω₀E n)).val y) ∧
      ∀ ε : unitInterval → ℝ, ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ ε → (∀ t, 0 < ε t) →
        (∀ t, c < l + ε t) →
        ∃ α : unitInterval → SmoothForm 𝓘(ℝ, Fin (n + 1) → ℂ) (BlowupModel n) ℝ 1,
          IsSmoothFamily (𝓡∂ 1) α ∧
          (∀ t, mextDeriv (α t).val = (profileForm n l (ε t) - θ).val) ∧
          ∀ t, ∀ y ∉ closedNbhd n (l + ε t), (α t).val y = 0 := by
  have hc2 : 0 < c ^ 2 := by positivity
  let ρ : ContDiffBump (0 : ℝ) := ⟨c ^ 2 / 2, c ^ 2, by positivity, by linarith⟩
  refine ⟨_, fun y hy ↦ blowupForm_sub_logForm_apply_eq n (ρ := ρ) hc le_rfl hy,
    fun ε hε hε0 hcε ↦ exists_isSmoothFamily_mextDeriv_eq_profileForm_sub_logForm n hl hε hε0
      fun t ↦ pow_lt_pow_left₀ (hcε t) hc.le two_ne_zero⟩

end SymplecticGeometry.BlowupModel

/-! ### Primitives along a family of normalized ball embeddings -/

namespace SymplecticGeometry.IsNormalizedBallEmbedding

open BlowupModel Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin (n + 1) → ℂ) M} {p₀ : M} {δ : ℝ}
  {ψ₀ : StdSpace (Fin (n + 1)) → M} {hN : IsNormalizedAt σ J p₀ δ ψ₀}
  {ψ : unitInterval × StdSpace (Fin (n + 1)) → M} {r l : ℝ} {ε : unitInterval → ℝ}

/-- Let `θ` be a two-form on the model that is `π^* ω₀` off `L(c)`, for `c < a` and `a` at most
every width `ε t`. Then one two-form `Θ` on the blowup is pulled back to `θ` by every lift `ψ̃_t`
on `openNbhd n r`, and is the pull-back of `σ` by the blowdown off the image of `L(c)` under
every lift: all lifts agree on `openNbhd n a ⊇ L(c)`, and are injective. -/
private theorem exists_eq_on_ballLift_family
    (hψ : ∀ t, IsNormalizedBallEmbedding hN (fun z ↦ ψ (t, z)) r l (ε t)) {a c : ℝ}
    (hca : c < a) (haε : ∀ t, a ≤ ε t)
    {θ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) (BlowupModel n)}
    (hθ : ∀ y ∉ closedNbhd n c, θ.val y =
      (SmoothForm.mpullback blowdown ((contMDiff_blowdown ∞).restrictScalars' ℝ) (ω₀E n)).val y) :
    ∃ Θ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart),
      (∀ t, ∀ y ∈ openNbhd n r, TauCeti.mpullback 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ)
        (hψ t).ballLiftPartialDiffeomorph Θ.val y = θ.val y) ∧
      ∀ t, ∀ x ∉ (hψ t).ballLiftPartialDiffeomorph '' closedNbhd n c, Θ.val x =
        (SmoothForm.mpullback (Blowup.blowdown hN.blowupChart)
          (Blowup.contMDiff_blowdown_real _) σ).val x := by
  have hK : closedNbhd n c ⊆ openNbhd n a := closedNbhd_subset_openNbhd hca
  have har : a < r := (haε 0).trans_lt (hψ 0).width_lt_radius
  have hcr : c < r := hca.trans har
  have hagree (t s : unitInterval) : EqOn (hψ t).ballLiftPartialDiffeomorph
      (hψ s).ballLiftPartialDiffeomorph (openNbhd n a) := fun y hy ↦ by
    rw [(hψ t).ballLiftPartialDiffeomorph_of_mem_openNbhd (openNbhd_mono (haε t) hy),
      (hψ s).ballLiftPartialDiffeomorph_of_mem_openNbhd (openNbhd_mono (haε s) hy)]
  have himage (t : unitInterval) : (hψ t).ballLiftPartialDiffeomorph '' closedNbhd n c =
      (hψ 0).ballLiftPartialDiffeomorph '' closedNbhd n c :=
    ((hagree t 0).mono hK).image_eq
  obtain ⟨Θ, hΘ, hΘK⟩ := PartialDiffeomorph.exists_smoothForm_mpullback_eq_and_eq_of_notMem
    (hψ 0).ballLiftPartialDiffeomorph
    ((hψ 0).isCompact_ballLiftPartialDiffeomorph_image_closedNbhd hcr).isClosed
    (image_subset_iff.2 fun _ hy ↦ (hψ 0).ballLiftPartialDiffeomorph.map_source
      (by simpa using closedNbhd_subset_openNbhd hcr hy))
    (SmoothForm.mpullback (Blowup.blowdown hN.blowupChart) (Blowup.contMDiff_blowdown_real _) σ)
    θ fun y hy hyK ↦ by
      rw [ballLiftPartialDiffeomorph_source] at hy
      rw [(hψ 0).mpullback_ballLiftPartialDiffeomorph_mpullback_blowdown hy]
      exact hθ y fun hyL ↦ hyK ⟨y, hyL, rfl⟩
  refine ⟨Θ, fun t y hy ↦ ?_, fun t x hx ↦ hΘK x (himage t ▸ hx)⟩
  by_cases hya : y ∈ openNbhd n a
  · -- Near `y`, the lifts `ψ̃_t` and `ψ̃_0` agree.
    have hev : ((hψ t).ballLiftPartialDiffeomorph : BlowupModel n → Blowup hN.blowupChart)
        =ᶠ[𝓝 y] (hψ 0).ballLiftPartialDiffeomorph :=
      Filter.eventuallyEq_of_mem ((isOpen_openNbhd a).mem_nhds hya) (hagree t 0)
    rw [hev.mpullback_eq]
    exact hΘ y (by simpa using openNbhd_mono har.le hya)
  · -- Off `openNbhd n a`, the lift `ψ̃_t` avoids the image of `L(c)`.
    have hyK : y ∉ closedNbhd n c := fun h ↦ hya (hK h)
    have hx : (hψ t).ballLiftPartialDiffeomorph y ∉
        (hψ 0).ballLiftPartialDiffeomorph '' closedNbhd n c := by
      rw [← himage t]
      rintro ⟨z, hz, hzy⟩
      exact hyK ((hψ t).ballLiftPartialDiffeomorph.injOn
        (by simpa using closedNbhd_subset_openNbhd hcr hz) (by simpa using hy) hzy ▸ hz)
    rw [mpullback_apply_congr (hΘK _ hx),
      (hψ t).mpullback_ballLiftPartialDiffeomorph_mpullback_blowdown hy, hθ y hyK]

/-- **Smooth compactly supported primitives along a family of normalized ball embeddings.** Let
`M` be Hausdorff, and `ψ` a smooth family of symplectic ball embeddings of radius `r` whose
slices `ψ (t, ·)` are normalized ball embeddings of one weight `l` and width `ε t`, for a smooth
`ε`. Then the differences `ω̃_{ψ_t,l,ε t} - ω̃_{ψ_0,l,ε 0}` of the forms of the blowup are the
exterior derivatives `d (β t)` of a smooth family of one-forms `β t` that all vanish off one
compact set. -/
theorem exists_isSmoothFamily_mextDeriv_eq_normalizedBlowupForm_sub
    (hψ : ∀ t, IsNormalizedBallEmbedding hN (fun z ↦ ψ (t, z)) r l (ε t))
    (hψf : IsSymplecticBallFamily σ r ψ) (hε : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ ε) :
    ∃ β : unitInterval → SmoothForm 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart) ℝ 1,
      IsSmoothFamily (𝓡∂ 1) β ∧
      (∀ t, mextDeriv (β t).val =
        ((hψ t).normalizedBlowupForm - (hψ 0).normalizedBlowupForm).val) ∧
      ∃ K : Set (Blowup hN.blowupChart), IsCompact K ∧ ∀ t, ∀ x ∉ K, (β t).val x = 0 := by
  have hl : 0 < l := (hψ 0).weight_pos
  -- A width `a ≤ ε t` for all `t`, and the model primitives for `c = a / 2`.
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hε.continuous.continuousOn
  have ha : 0 < ε t₀ := (hψ t₀).width_pos
  have haε (t : unitInterval) : ε t₀ ≤ ε t := ht₀ (mem_univ t)
  obtain ⟨θ, hθ, hθα⟩ := exists_isSmoothFamily_mextDeriv_eq_profileForm_sub n hl (half_pos ha)
  obtain ⟨α, hα, hdα, hα0⟩ := hθα ε hε (fun t ↦ (hψ t).width_pos) fun t ↦ by
    linarith [haε t]
  obtain ⟨Θ, hΘ, hΘK⟩ := exists_eq_on_ballLift_family hψ (half_lt_self ha) haε hθ
  -- For every `t`, push `α t` forward along `ψ̃_t`, extended by zero.
  have hB (t : unitInterval) := PartialDiffeomorph.exists_smoothForm_mpullback_eq_and_mextDeriv_eq
    (τ := ((hψ t).normalizedBlowupForm - Θ).val) (hψ t).ballLiftPartialDiffeomorph
    ((hψ t).isCompact_ballLiftPartialDiffeomorph_image_closedNbhd
      (hψ t).weight_add_width_lt).isClosed
    (image_subset_iff.2 fun _ hy ↦ (hψ t).ballLiftPartialDiffeomorph.map_source
      (by simpa using closedNbhd_subset_openNbhd (hψ t).weight_add_width_lt hy))
    (α t) (fun y _ hyK ↦ hα0 t y fun hyL ↦ hyK ⟨y, hyL, rfl⟩)
    (fun y hy ↦ by
      rw [ballLiftPartialDiffeomorph_source] at hy
      rw [hdα t, Submodule.coe_sub, Submodule.coe_sub, mpullback_sub, Pi.sub_apply, Pi.sub_apply,
        (hψ t).normalizedBlowupForm_eq_on_ballLift
          (isBlowupProfile_blowupProfile hl (hψ t).width_pos) y hy, hΘ t y hy])
    fun x hx ↦ by
      have hxc : x ∉ (hψ t).ballLiftPartialDiffeomorph '' closedNbhd n (ε t₀ / 2) := fun h ↦
        hx (image_mono (closedNbhd_mono (by linarith [haε t])) h)
      rw [Submodule.coe_sub, Pi.sub_apply, (hψ t).normalizedBlowupForm_eq_on_compl x hx,
        hΘK t x hxc, sub_self]
  choose B hBΦ hB0 hdB using hB
  -- The family `B` is smooth, and vanishes off the image of a compact set.
  have hBs : IsSmoothFamily (𝓡∂ 1) B :=
    isSmoothFamily_of_eq_on_ballLift (l := fun _ ↦ l) hψ hψf hε.continuous hα
      (continuous_const.add hε.continuous) (fun t ↦ (hψ t).weight_add_width_lt) 0
      (fun t y hy ↦ hBΦ t y (by simpa using hy)) hB0
  set C : Set (unitInterval × openNbhdOpens n r) :=
    {q | (q.2 : BlowupModel n) ∈ closedNbhd n (l + ε q.1)}
  have hC : IsCompact C := isCompact_setOf_mem_closedNbhd_openNbhdOpens
    (continuous_const.add hε.continuous) fun t ↦ (hψ t).weight_add_width_lt
  have he := contMDiff_ballLift_family hψ hψf hε.continuous
  refine ⟨fun t ↦ B t - B 0, hBs.sub (isSmoothFamily_const _), fun t ↦ ?_,
    (fun q ↦ (hψ q.1).ballLift ⟨q.2, mem_openNbhdOpens_iff.1 q.2.property⟩) '' C,
    hC.image he.continuous, fun t x hx ↦ ?_⟩
  · rw [← mextDerivₗ_apply, map_sub, Submodule.coe_sub, mextDerivₗ_apply, mextDerivₗ_apply,
      hdB t, hdB 0]
    simp only [Submodule.coe_sub]
    abel
  · have h (s : unitInterval) : (B s).val x = 0 := hB0 s x <| by
      rintro ⟨y, hy, rfl⟩
      have hy' := closedNbhd_subset_openNbhd (hψ s).weight_add_width_lt hy
      exact hx ⟨(s, ⟨y, mem_openNbhdOpens_iff.2 hy'⟩), hy,
        ((hψ s).ballLiftPartialDiffeomorph_apply ⟨y, hy'⟩).symm⟩
    rw [Submodule.coe_sub, Pi.sub_apply, h, h, sub_zero]

/-! ### Changing the width -/

/-- **The form of a normalized ball embedding does not depend on its width, up to isotopy.** Let
`M` be Hausdorff, `σ` symplectic, and `ψ` a normalized ball embedding of radius `r`, weight `l`
and width `ε`. For `0 < ε' ≤ ε`, let `ψ'` be `ψ` read as a normalized ball embedding of weight `l`
and width `ε'`. Then there is a diffeotopy `Φ` of the blowup that fixes, at all times, every point
off a compact set, and whose final map pulls `ω̃_{ψ',l,ε'}` back to `ω̃_{ψ,l,ε}`. -/
theorem exists_diffeotopy_normalizedBlowupForm_of_width_le {ψ : StdSpace (Fin (n + 1)) → M}
    {ε : ℝ} (hψ : IsNormalizedBallEmbedding hN ψ r l ε) (hσ : σ.IsSymplectic) {ε' : ℝ}
    (hε' : 0 < ε') (hε'ε : ε' ≤ ε) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (Blowup hN.blowupChart),
      (∃ K : Set (Blowup hN.blowupChart), IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      SmoothForm.mpullback Φ.final Φ.final.contMDiff
          (hψ.of_width_le hψ.weight_pos hε' hε'ε
            (by linarith [hψ.weight_add_width_lt])).normalizedBlowupForm =
        hψ.normalizedBlowupForm := by
  have hl := hψ.weight_pos
  -- The constant family `ψ`, with widths moving linearly from `ε` to `ε'`.
  have hψt (t : unitInterval) : IsNormalizedBallEmbedding hN (fun z ↦ ψ ((t, z) : unitInterval ×
      StdSpace (Fin (n + 1))).2) r l ((1 - (t : ℝ)) * ε + (t : ℝ) * ε') := by
    have h₀ := unitInterval.nonneg t
    have h₁ := unitInterval.le_one t
    refine hψ.of_width_le hl ?_ ?_ ?_
    · nlinarith
    · nlinarith
    · nlinarith [hψ.weight_add_width_lt]
  have hsmooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : unitInterval ↦ (1 - (t : ℝ)) * ε + t * ε' :=
    ((contMDiff_const.sub contMDiff_subtypeVal_Icc).mul contMDiff_const).add
      (contMDiff_subtypeVal_Icc.mul contMDiff_const)
  obtain ⟨β, hβ, hdβ, K, hK, hβK⟩ := exists_isSmoothFamily_mextDeriv_eq_normalizedBlowupForm_sub
    hψt (isSymplecticBallFamily_const hψ.isSymplecticBallEmbedding) hsmooth
  obtain ⟨Φ, hΦK, hΦ⟩ := SmoothTwoForm.exists_diffeotopy_mpullback_eq_of_isSmoothFamily
    (fun t ↦ (hψt t).isSymplectic_normalizedBlowupForm
      (isBlowupProfile_blowupProfile hl (hψt t).width_pos) hσ) hβ hdβ hK hβK
  -- The form depends only on the weight and the width.
  have hcongr {ε₁ ε₂ : ℝ} (h₁ : IsNormalizedBallEmbedding hN ψ r l ε₁)
      (h₂ : IsNormalizedBallEmbedding hN ψ r l ε₂) (hε : ε₁ = ε₂) :
      h₁.normalizedBlowupForm = h₂.normalizedBlowupForm := by
    subst hε
    rfl
  refine ⟨Φ, ⟨K, hK, hΦK⟩, ?_⟩
  have h := hΦ 1
  rw [hcongr (hψt 1) (hψ.of_width_le hl hε' hε'ε (by linarith [hψ.weight_add_width_lt]))
    (by simp), hcongr (hψt 0) hψ (by simp)] at h
  rwa [Diffeotopy.final_def]

end SymplecticGeometry.IsNormalizedBallEmbedding

end
