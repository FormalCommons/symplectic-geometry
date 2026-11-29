/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.QuotientDel.BadParameters
public import SymplecticGeometry.Analysis.InnerProductSpace.SymmetricKernel
import SymplecticGeometry.Analysis.Complex.QuotientDel.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bad parameters at a point lie near an image of the left inverse of the jet map

Let `g` and `h` be `C³` on the unit ball of `EuclideanSpace ℂ σ`, with `3`-jet norms at most
`A ≥ 1` and `‖h‖ ≥ A⁻¹`. For a parameter `w` of `quadraticPerturbation`, let
`u = quotientDel (g - quadraticPerturbation w) h`. Write `U z = quotientDelJet g h z`,
`M z = quotientDelJetMap h z` and `L z = (M z).leftInverseAlong symmetrizedJetProj`.

If at a point `z` of a fixed small ball both `u z` and the Wirtinger derivative of `u` at `z`
along some `v ≠ 0` are small, of size `θ`, then `w` lies within `C * θ` of
`L z (U z - (0, S'))` for a value `S'` of one of the charts `symmKernelChart a` of the complex
symmetric matrices with a null vector, at bounded coordinates. Here `r₀`, the bound `B` on the
coordinates and `C` depend only on `A` and `σ`.

The proof: the jet `(u z, wirtingerDeriv u z)` is `U z - M z w`
(`quotientDelJet_sub_quadraticPerturbation`); its second component is a symmetric matrix `S`
(`quotientDelJet_snd_apply_single_apply_comm`) with `‖S v‖ ≤ θ ‖v‖`, so it lies within a
constant times `θ` of a chart value `S'` (`exists_norm_toEuclideanCLM_sub_symmKernelChart_le`),
at coordinates bounded by `max 1 ‖S‖`, which `exists_forall_norm_quotientDelJet_le` and
`exists_norm_quotientDelJetMap_le` bound. Since `L z` is a left inverse of `M z` of bounded
norm (`exists_leftInverseAlong_quotientDelJetMap_comp_self`),
`w - L z (U z - (0, S')) = -L z ((u z, S - S'))` is small.

This is the pointwise part of the estimate on the bad parameters in the quantitative
transversality argument for the derivative of a quotient in Donaldson's construction of
Lefschetz pencils [Donaldson1999], [Auroux2000, Proposition 2].

## Main results

* `SymplecticGeometry.exists_norm_sub_leftInverseAlong_quotientDelJet_sub_symmKernelChart_le`:
  the estimate above.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of CP²*][Auroux2000], Proposition 2.
-/

public section

open TauCeti Metric ContinuousLinearMap

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **A bad parameter at a point lies near an image of the left inverse of the jet map.** For
`1 ≤ A` there are `0 < r₀ < 1`, `1 ≤ B` and `C`, depending only on `A` and `σ`, with the
following property. Let `g` and `h` be `C³` on the unit ball with `3`-jet norms at most `A` and
`‖h‖ ≥ A⁻¹` there, let `z ∈ closedBall 0 r₀` and `‖w‖ ≤ 1`, and let
`u = quotientDel (g - quadraticPerturbation w) h`. If `‖u z‖ ≤ θ` and
`‖wirtingerDeriv u z v‖ ≤ θ * ‖v‖` for some `v ≠ 0`, then for some index `a` and some point `y`
of the chart `symmKernelChart a` with coordinates of norm at most `B`, `w` is within `C * θ` of
`L z (quotientDelJet g h z - (0, symmKernelChart a y))`, where `L z` is the left inverse
`leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj`. -/
theorem exists_norm_sub_leftInverseAlong_quotientDelJet_sub_symmKernelChart_le {A : ℝ}
    (hA : 1 ≤ A) :
    ∃ r₀, 0 < r₀ ∧ r₀ < 1 ∧ ∃ B, 1 ≤ B ∧ ∃ C, ∀ g h : EuclideanSpace ℂ σ → ℂ,
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 g z ∧ ContDiffAt ℝ 3 h z ∧
        jetNormAt ℝ 3 g z ≤ A ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
      ∀ z ∈ closedBall 0 r₀, ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ 1 → ∀ θ : ℝ,
        ‖quotientDel (fun y ↦ g y - quadraticPerturbation w y) h z‖ ≤ θ →
        ∀ v : EuclideanSpace ℂ σ, v ≠ 0 →
        ‖wirtingerDeriv (quotientDel (fun y ↦ g y - quadraticPerturbation w y) h) z v‖ ≤
          θ * ‖v‖ →
        ∃ (a : σ) (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})),
          (∀ i, ‖y i‖ ≤ B) ∧
          ‖w - leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj
              (quotientDelJet g h z -
                (0, Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a y)))‖ ≤
            C * θ := by
  obtain ⟨r₀, hr₀, hr₁, CL, hCL⟩ := exists_leftInverseAlong_quotientDelJetMap_comp_self (σ := σ) hA
  obtain ⟨CU, hCU⟩ := exists_forall_norm_quotientDelJet_le (σ := σ) hA
  obtain ⟨CM, hCM⟩ := exists_norm_quotientDelJetMap_le (σ := σ) hA
  set K : ℝ := (2 + √(Fintype.card σ)) * √(Fintype.card σ)
  refine ⟨r₀, hr₀, hr₁, max 1 (CU + CM), le_max_left _ _, CL * (1 + K),
    fun g h hgh z hz w hw θ hu v hv hv' ↦ ?_⟩
  have hz₁ : z ∈ ball (0 : EuclideanSpace ℂ σ) 1 :=
    closedBall_subset_ball hr₁ hz
  obtain ⟨hg, hh, hgA, hhA, hhz⟩ := hgh z hz₁
  have hz₀ : h z ≠ 0 :=
    norm_pos_iff.1 <| (inv_pos.2 (zero_lt_one.trans_le hA)).trans_le hhz
  set u := quotientDel (fun y ↦ g y - quadraticPerturbation w y) h
  set M := quotientDelJetMap h z
  set L := leftInverseAlong M symmetrizedJetProj
  -- the jet `J` of `u` at `z` is `U z - M z w`
  set J := quotientDelJet (fun y ↦ g y - quadraticPerturbation w y) h z
  have hJ : J = quotientDelJet g h z - M w :=
    quotientDelJet_sub_quadraticPerturbation (hg.of_le (by norm_num))
      (hh.of_le (by norm_num)) hz₀ w
  have hJ₁ : J.1 = u z := quotientDelJet_fst _ _ _
  have hJ₂ : J.2 = wirtingerDeriv u z := quotientDelJet_snd _ _ _
  -- the matrix `S` of its second component is symmetric, with `‖S v‖ ≤ θ ‖v‖`
  set S : Matrix σ σ ℂ := (Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm J.2
  have hS : Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) S = J.2 := StarAlgEquiv.apply_symm_apply _ _
  have hgw : ContDiffAt ℝ 2 (fun y ↦ g y - quadraticPerturbation w y) z :=
    (hg.of_le (by norm_num)).sub
      ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt
  have hSs : S.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simpa only [S, ContinuousLinearMap.toEuclideanCLM_symm_apply_single] using
      quotientDelJet_snd_apply_single_apply_comm hgw (hh.of_le (by norm_num)) hz₀ j i
  have hSv : ‖Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) S v‖ ≤ θ * ‖v‖ := by
    rwa [hS, hJ₂]
  have : Nonempty σ := by
    obtain ⟨j, -⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h0
      exact hv (by ext j; simp [h0])
    exact ⟨j⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun j ↦ ‖v j‖
  obtain ⟨y, -, -, hyB, hyS⟩ := exists_norm_toEuclideanCLM_sub_symmKernelChart_le hSs hv ha hSv
  set S' := Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a y)
  -- the coordinates of `y` are bounded
  have hh' : ∀ z ∈ ball (0 : EuclideanSpace ℂ σ) 1,
      ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖ :=
    fun z hz ↦ ⟨(hgh z hz).2.1, (hgh z hz).2.2.2.1, (hgh z hz).2.2.2.2⟩
  have hM := (hCM h hh' z hz₁).1
  obtain ⟨hLM, hL⟩ := hCL h hh' z hz
  -- the coordinates of `y` are bounded
  have hJn : ‖J.2‖ ≤ CU + CM := by
    refine (norm_snd_le J).trans ?_
    rw [hJ]
    refine (norm_sub_le _ _).trans (add_le_add (hCU hg hh hgA hhA hhz).2.1 ?_)
    calc ‖M w‖ ≤ ‖M‖ * ‖w‖ := M.le_opNorm w
      _ ≤ CM * 1 := by gcongr; exact (norm_nonneg M).trans hM
      _ = CM := mul_one _
  refine ⟨a, y, fun i ↦ (hyB i).trans ?_, ?_⟩
  · rw [hS]
    exact max_le_max le_rfl hJn
  -- `w - L z (U z - (0, S')) = -L z (u z, S - S')`
  have hθ : 0 ≤ θ := (norm_nonneg _).trans hu
  have hK : 0 ≤ K := by positivity
  have hw : w - L (quotientDelJet g h z - (0, S')) = -L (J - (0, S')) := by
    have hLMw : L (M w) = w := by
      simpa using congrArg (· w) hLM
    rw [hJ, map_sub, map_sub, map_sub, hLMw]
    abel
  have hd : ‖J - (0, S')‖ ≤ (1 + K) * θ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [Prod.fst_sub, sub_zero, hJ₁]
      nlinarith
    · simp only [Prod.snd_sub]
      rw [← hS]
      nlinarith
  rw [hw, norm_neg]
  calc ‖L (J - (0, S'))‖ ≤ ‖L‖ * ‖J - (0, S')‖ := L.le_opNorm _
    _ ≤ CL * ((1 + K) * θ) := by gcongr; exact (norm_nonneg L).trans hL
    _ = CL * (1 + K) * θ := by ring

end SymplecticGeometry

end
