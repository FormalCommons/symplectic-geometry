/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.Diffeomorph
public import SymplecticGeometry.Geometry.Symplectic.Blowup.Normalized.Basic
import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Comp

/-!
# Lifts of symplectomorphisms and the forms `ω̃_{ψ,l,ε}`

Let `hN : IsNormalizedAt σ J p₀ δ ψ₀` be a normalization, and `Φ` a diffeomorphism of `M` with
`Φ^* σ = σ`. If `Φ ∘ ψ₀ = ψ₀` on a ball around `0`, then `Φ` is the identity near `p₀`, since
`ψ₀` is the inverse of a chart at `p₀`; so `Φ` lifts to a diffeomorphism `Φ̃` of the blowup
`Blowup hN.blowupChart` (`Blowup.liftDiffeomorph`).

If `ψ` is a normalized ball embedding and `Φ ∘ ψ = ψ₀` on the closed ball `B(ε)` of its width,
then `Φ ∘ ψ` is again a normalized ball embedding, with the same radius, weight and width, and its
lift is `Φ̃ ∘ ψ̃`. Hence `Φ̃` pulls the form `ω̃_{Φ∘ψ,l,ε}` back to `ω̃_{ψ,l,ε}`: the pull-back
satisfies the two properties that determine `ω̃_{ψ,l,ε}`
(`IsNormalizedBallEmbedding.eq_normalizedBlowupForm`). Near the divisor the lift `ψ̃` pulls it
back as `Φ̃ ∘ ψ̃` does the form of `Φ ∘ ψ`, to the profile form; away from the divisor it is the
pull-back of `Φ^* σ = σ` by the blowdown, since `π ∘ Φ̃ = Φ ∘ π`.

So for two normalized ball embeddings `ψ₁`, `ψ₂` with the same weight and width, and `Φ ∘ ψ₁ = ψ₂`
on a ball `B(a)` with `l + ε < a`, the lift pulls `ω̃_{ψ₂,l,ε}` back to `ω̃_{ψ₁,l,ε}`, by
`IsNormalizedBallEmbedding.normalizedBlowupForm_eq_of_eqOn`. This is the step of McDuff–Salamon,
proof of Theorem 7.1.23, that carries a blowup form along the lift of a symplectomorphism that
moves one ball embedding to another.

## Main results

* `SymplecticGeometry.IsNormalizedAt.eventually_apply_eq_self`: a map with `Φ ∘ ψ₀ = ψ₀` on a ball
  around `0` is the identity near `p₀`; `IsNormalizedBallEmbedding.eventually_apply_eq_self`
  gives the same for `Φ ∘ ψ = ψ'`, for normalized ball embeddings `ψ`, `ψ'`.
* `SymplecticGeometry.IsNormalizedBallEmbedding.comp`,
  `SymplecticGeometry.IsNormalizedBallEmbedding.comp_diffeomorph`: `Φ ∘ ψ` is a normalized ball
  embedding.
* `SymplecticGeometry.IsNormalizedBallEmbedding.liftDiffeomorph_ballLift`: its lift is `Φ̃ ∘ ψ̃`.
* `SymplecticGeometry.Blowup.mpullback_liftDiffeomorph_mpullback_blowdown`: the lift pulls the
  pull-back by the blowdown of a `Φ`-invariant form back to itself.
* `IsNormalizedBallEmbedding.mpullback_liftDiffeomorph_normalizedBlowupForm_comp`:
  `Φ̃` pulls `ω̃_{Φ∘ψ,l,ε}` back to `ω̃_{ψ,l,ε}`.
* `SymplecticGeometry.IsNormalizedBallEmbedding.mpullback_liftDiffeomorph_normalizedBlowupForm`:
  `Φ̃` pulls `ω̃_{ψ₂,l,ε}` back to `ω̃_{ψ₁,l,ε}` when `Φ ∘ ψ₁ = ψ₂` on `B(a)`, `l + ε < a`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1, proof of Theorem 7.1.23.
-/

public section

open Set Metric Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

open TauCeti

attribute [local instance high] IsManifold.instOfNatWithTopENat_1

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M]

namespace Blowup

variable {p₀ : M} (c : BlowupChart (n := n) M p₀)
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M)]
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, Fin (n + 1) → ℂ)⟯ M) (hΦ : ∀ᶠ x in 𝓝 p₀, Φ x = x)

/-- The lift `Φ̃` of a diffeomorphism `Φ` that is the identity near the centre pulls the
pull-back `π^* α` of a `Φ`-invariant form `α` by the blowdown back to `π^* α`. -/
theorem mpullback_liftDiffeomorph_mpullback_blowdown {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm 𝓘(ℝ, Fin (n + 1) → ℂ) M F k}
    (hα : SmoothForm.mpullback Φ Φ.contMDiff α = α) :
    SmoothForm.mpullback (liftDiffeomorph c Φ hΦ) (liftDiffeomorph c Φ hΦ).contMDiff
        (SmoothForm.mpullback (blowdown c) (contMDiff_blowdown_real c) α) =
      SmoothForm.mpullback (blowdown c) (contMDiff_blowdown_real c) α := by
  rw [SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (Φ.contMDiff.comp (contMDiff_blowdown_real c))
      (blowdown_comp_liftDiffeomorph c Φ hΦ),
    ← SmoothForm.mpullback_mpullback _ _ (contMDiff_blowdown_real c) Φ.contMDiff, hα]

end Blowup

variable {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin (n + 1) → ℂ) M} {p₀ : M} {δ : ℝ}
  {ψ₀ : StdSpace (Fin (n + 1)) → M}

/-- If `Φ ∘ ψ₀ = ψ₀` on a ball `B(a)` with `0 < a`, for a normalization `ψ₀` at `p₀`, then `Φ` is
the identity on a neighbourhood of `p₀`. -/
theorem IsNormalizedAt.eventually_apply_eq_self (hN : IsNormalizedAt σ J p₀ δ ψ₀) {Φ : M → M}
    {a : ℝ} (ha : 0 < a) (h : EqOn (Φ ∘ ψ₀) ψ₀ (ball 0 a)) : ∀ᶠ x in 𝓝 p₀, Φ x = x := by
  set c := hN.blowupChart
  have hV : complexToRealEuclidean (Fin (n + 1)) ⁻¹' ball 0 a ∈ 𝓝 (c p₀) := by
    rw [c.map_center]
    exact ((complexToRealEuclidean (Fin (n + 1))).continuous.isOpen_preimage _ isOpen_ball).mem_nhds
      (by simpa using ha)
  filter_upwards [c.open_source.mem_nhds c.mem_source, c.continuousAt c.mem_source hV]
    with x hx hxV
  have hx' : ψ₀ (complexToRealEuclidean (Fin (n + 1)) (c x)) = x := by
    rw [← Function.comp_apply (f := ψ₀), ← hN.coe_blowupChart_symm]
    exact c.left_inv hx
  rw [← hx']
  exact h hxV

namespace IsNormalizedBallEmbedding

open BlowupModel

open GluedAlong (inl inr)

variable {hN : IsNormalizedAt σ J p₀ δ ψ₀} {ψ : StdSpace (Fin (n + 1)) → M} {r l ε : ℝ}
  (hψ : IsNormalizedBallEmbedding hN ψ r l ε)

include hψ

/-- If `Φ ∘ ψ = ψ'` on a ball `B(a)` with `0 < a`, for normalized ball embeddings `ψ` and `ψ'` of
the same normalization at `p₀`, then `Φ` is the identity on a neighbourhood of `p₀`. -/
theorem eventually_apply_eq_self {ψ' : StdSpace (Fin (n + 1)) → M} {r' l' ε' : ℝ}
    (hψ' : IsNormalizedBallEmbedding hN ψ' r' l' ε') {Φ : M → M} {a : ℝ} (ha : 0 < a)
    (h : EqOn (Φ ∘ ψ) ψ' (ball 0 a)) : ∀ᶠ x in 𝓝 p₀, Φ x = x := by
  refine hN.eventually_apply_eq_self (a := min a (min ε ε'))
    (lt_min ha (lt_min hψ.width_pos hψ'.width_pos)) fun z hz ↦ ?_
  have hz' := mem_ball_zero_iff.1 hz
  have hzε : z ∈ closedBall 0 ε :=
    mem_closedBall_zero_iff.2 (hz'.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzε' : z ∈ closedBall 0 ε' :=
    mem_closedBall_zero_iff.2 (hz'.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hza : z ∈ ball 0 a := mem_ball_zero_iff.2 (hz'.trans_le (min_le_left _ _))
  calc Φ (ψ₀ z) = Φ (ψ z) := by rw [hψ.eqOn hzε]
    _ = ψ' z := h hza
    _ = ψ₀ z := hψ'.eqOn hzε'

/-- If `Φ` is smooth, injective and preserves `σ`, and `Φ ∘ ψ = ψ₀` on the closed ball `B(ε)`,
then `Φ ∘ ψ` is a normalized ball embedding with the same radius, weight and width as `ψ`. -/
theorem comp {Φ : M → M} (hΦ : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ Φ)
    (hΦi : Function.Injective Φ)
    (hΦσ : mpullback 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) Φ σ.val = σ.val)
    (h : EqOn (Φ ∘ ψ) ψ₀ (closedBall 0 ε)) : IsNormalizedBallEmbedding hN (Φ ∘ ψ) r l ε :=
  isNormalizedBallEmbedding_def.2 ⟨hψ.isSymplecticBallEmbedding.comp hΦ hΦi hΦσ, hψ.weight_pos,
    hψ.width_pos, hψ.width_lt_one,
    hψ.weight_add_width_lt, hψ.width_lt, h⟩

/-- If `Φ` is a diffeomorphism with `Φ^* σ = σ` and `Φ ∘ ψ = ψ₀` on the closed ball `B(ε)`, then
`Φ ∘ ψ` is a normalized ball embedding with the same radius, weight and width as `ψ`. -/
theorem comp_diffeomorph (Φ : M ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, Fin (n + 1) → ℂ)⟯ M)
    (hΦσ : SmoothForm.mpullback Φ Φ.contMDiff σ = σ) (h : EqOn (Φ ∘ ψ) ψ₀ (closedBall 0 ε)) :
    IsNormalizedBallEmbedding hN (Φ ∘ ψ) r l ε :=
  hψ.comp Φ.contMDiff Φ.injective (by rw [← SmoothForm.coe_mpullback _ Φ.contMDiff, hΦσ]) h

variable (Φ : M ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, Fin (n + 1) → ℂ)⟯ M)
  (hΦ : ∀ᶠ x in 𝓝 p₀, Φ x = x) (hΦσ : SmoothForm.mpullback Φ Φ.contMDiff σ = σ)
  (h : EqOn (Φ ∘ ψ) ψ₀ (closedBall 0 ε))

/-- The lift of `Φ ∘ ψ` is `Φ̃ ∘ ψ̃`, for the lift `Φ̃` of `Φ` to the blowup. -/
theorem liftDiffeomorph_ballLift (y : openNbhd n r) :
    Blowup.liftDiffeomorph hN.blowupChart Φ hΦ (hψ.ballLift y) =
      (hψ.comp_diffeomorph Φ hΦσ h).ballLift y := by
  by_cases h0 : (y : BlowupModel n).blowdown = 0
  · have hy : (y : BlowupModel n) ∈ openNbhd n ε :=
      exceptionalDivisor_subset_openNbhd hψ.width_pos (mem_exceptionalDivisor_iff.2 h0)
    rw [Blowup.liftDiffeomorph_apply_eq_self, hψ.ballLift_of_mem_openNbhd y hy,
      (hψ.comp_diffeomorph Φ hΦσ h).ballLift_of_mem_openNbhd y hy]
    have h0' : complexToRealEuclidean (Fin (n + 1)) (y : BlowupModel n).blowdown ∈
        closedBall 0 ε := by
      rw [h0, _root_.map_zero]
      exact mem_closedBall_self hψ.width_pos.le
    rw [hψ.blowdown_ballLift]
    exact (h h0').trans (hψ.eqOn h0').symm
  · rw [hψ.ballLift_of_blowdown_ne_zero y h0,
      (hψ.comp_diffeomorph Φ hΦσ h).ballLift_of_blowdown_ne_zero y h0,
      Blowup.liftDiffeomorph_inl]
    simp only [Function.comp_apply]

/-- The partial diffeomorphism of the lift of `Φ ∘ ψ` is `Φ̃ ∘ ψ̃` on `openNbhd n r`. -/
private theorem eqOn_ballLiftPartialDiffeomorph_comp :
    EqOn (Blowup.liftDiffeomorph hN.blowupChart Φ hΦ ∘ hψ.ballLiftPartialDiffeomorph)
      (hψ.comp_diffeomorph Φ hΦσ h).ballLiftPartialDiffeomorph (openNbhd n r) := fun y hy ↦ by
  rw [Function.comp_apply, hψ.ballLiftPartialDiffeomorph_apply ⟨y, hy⟩,
    (hψ.comp_diffeomorph Φ hΦσ h).ballLiftPartialDiffeomorph_apply ⟨y, hy⟩,
    hψ.liftDiffeomorph_ballLift Φ hΦ hΦσ h]

variable [T2Space M]

/-- **Naturality of `ω̃_{ψ,l,ε}`.** Let `Φ` be a diffeomorphism of `M` with `Φ^* σ = σ` that is
the identity near `p₀`, and `Φ ∘ ψ = ψ₀` on the closed ball `B(ε)`. Then the lift `Φ̃` of `Φ` to
the blowup pulls the form of the normalized ball embedding `Φ ∘ ψ` back to that of `ψ`, for every
`k`. -/
theorem mpullback_liftDiffeomorph_normalizedBlowupForm_comp (k : ℝ → ℝ) :
    SmoothForm.mpullback (Blowup.liftDiffeomorph hN.blowupChart Φ hΦ)
        (Blowup.liftDiffeomorph hN.blowupChart Φ hΦ).contMDiff
        ((hψ.comp_diffeomorph Φ hΦσ h).normalizedBlowupForm k) =
      hψ.normalizedBlowupForm k := by
  set Φ' := Blowup.liftDiffeomorph hN.blowupChart Φ hΦ
  set hψ' := hψ.comp_diffeomorph Φ hΦσ h
  have hσ' := Blowup.mpullback_liftDiffeomorph_mpullback_blowdown hN.blowupChart Φ hΦ hΦσ
  by_cases hk : IsBlowupProfile l ε k
  swap
  · rw [hψ.normalizedBlowupForm_of_not hk, hψ'.normalizedBlowupForm_of_not hk, hσ']
  refine (hψ.eq_normalizedBlowupForm hk
    (α := SmoothForm.mpullback Φ' Φ'.contMDiff (hψ'.normalizedBlowupForm k))
    (fun y hy ↦ ?_) fun x hx ↦ ?_)
  · -- On `openNbhd n r`, `ψ̃` pulls the form back as the lift `Φ̃ ∘ ψ̃` of `Φ ∘ ψ` does.
    have hyS : y ∈ hψ.ballLiftPartialDiffeomorph.source := by
      rwa [ballLiftPartialDiffeomorph_source]
    have hev : (Φ' ∘ hψ.ballLiftPartialDiffeomorph) =ᶠ[𝓝 y] hψ'.ballLiftPartialDiffeomorph :=
      Filter.eventuallyEq_of_mem ((isOpen_openNbhd r).mem_nhds hy)
        (hψ.eqOn_ballLiftPartialDiffeomorph_comp Φ hΦ hΦσ h)
    rw [SmoothForm.coe_mpullback, ← mpullback_comp_at
      (hψ.ballLiftPartialDiffeomorph.mdifferentiableAt (by simp) hyS)
      (Φ'.contMDiff.mdifferentiableAt (by simp)), hev.mpullback_eq]
    exact hψ'.normalizedBlowupForm_eq_on_ballLift hk y hy
  · -- Off the image of `L(l + ε)` under `ψ̃`, the lift `Φ̃` avoids its image under `ψ̃'`.
    have hx' : Φ' x ∉ hψ'.ballLiftPartialDiffeomorph '' closedNbhd n (l + ε) := by
      rintro ⟨y, hy, hyx⟩
      have hyr : y ∈ openNbhd n r := closedNbhd_subset_openNbhd hψ.weight_add_width_lt hy
      rw [← hψ.eqOn_ballLiftPartialDiffeomorph_comp Φ hΦ hΦσ h hyr, Function.comp_apply] at hyx
      exact hx ⟨y, hy, Φ'.injective hyx⟩
    rw [SmoothForm.coe_mpullback, mpullback_apply_congr
      (hψ'.normalizedBlowupForm_eq_on_compl (Φ' x) hx'),
      ← SmoothForm.coe_mpullback _ Φ'.contMDiff, hσ']

omit hψ in
/-- **The lift of a symplectomorphism carries one blowup form to another.** Let `ψ₁` and `ψ₂` be
normalized ball embeddings for the same normalization, with the same weight `l` and width `ε`,
and `Φ` a diffeomorphism of `M` with `Φ^* σ = σ`, identity near `p₀`, such that `Φ ∘ ψ₁ = ψ₂` on a
ball `B(a)` with `l + ε < a`. Then the lift `Φ̃` of `Φ` to the blowup pulls
`ω̃_{ψ₂,l,ε}` back to `ω̃_{ψ₁,l,ε}`, for every `k`. The hypothesis that `Φ` is the identity near
`p₀` follows from the others (`eventually_apply_eq_self`). -/
theorem mpullback_liftDiffeomorph_normalizedBlowupForm {ψ₁ ψ₂ : StdSpace (Fin (n + 1)) → M}
    {r₁ r₂ : ℝ} (hΦσ : SmoothForm.mpullback Φ Φ.contMDiff σ = σ)
    (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l ε)
    (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l ε) {a : ℝ} (ha : l + ε < a)
    (h : EqOn (Φ ∘ ψ₁) ψ₂ (ball 0 a)) (k : ℝ → ℝ) :
    SmoothForm.mpullback (Blowup.liftDiffeomorph hN.blowupChart Φ hΦ)
        (Blowup.liftDiffeomorph hN.blowupChart Φ hΦ).contMDiff (hψ₂.normalizedBlowupForm k) =
      hψ₁.normalizedBlowupForm k := by
  have hε : closedBall (0 : StdSpace (Fin (n + 1))) ε ⊆ ball 0 a :=
    closedBall_subset_ball (by linarith [hψ₁.weight_pos])
  have h₀ : EqOn (Φ ∘ ψ₁) ψ₀ (closedBall 0 ε) := fun z hz ↦ (h (hε hz)).trans (hψ₂.eqOn hz)
  rw [← (hψ₁.comp_diffeomorph Φ hΦσ h₀).normalizedBlowupForm_eq_of_eqOn hψ₂ h ha k]
  exact hψ₁.mpullback_liftDiffeomorph_normalizedBlowupForm_comp Φ hΦ hΦσ h₀ k

end IsNormalizedBallEmbedding

end SymplecticGeometry

end
