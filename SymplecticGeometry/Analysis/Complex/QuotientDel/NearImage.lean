/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.QuotientDel.BadParameters
public import SymplecticGeometry.Analysis.InnerProductSpace.SymmetricKernel
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.QuotientDel.ApproxHolomorphic
import SymplecticGeometry.Analysis.Complex.QuotientDel.Bounds
import SymplecticGeometry.Analysis.Complex.Wirtinger.Coordinates
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.Topology.MetricSpace.Thickening

/-!
# Bad parameters lie near the images of approximately holomorphic maps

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
(`quotientDelJet_sub_quadraticPerturbation`), of norm bounded in terms of `A` and `σ`
(`exists_norm_quotientDelJet_sub_quadraticPerturbation_le`, from
`exists_forall_norm_quotientDelJet_le` and `exists_norm_quotientDelJetMap_le`). Its second
component is a symmetric matrix `S` (`isSymm_toEuclideanCLM_symm_quotientDelJet_snd`) with
`‖S v‖ ≤ θ ‖v‖`, so it lies within a constant times `θ` of a chart value `S'`
(`exists_norm_toEuclideanCLM_sub_symmKernelChart_le`), at coordinates bounded by `max 1 ‖S‖`.
Since `L z` is a left inverse of `M z` of bounded norm
(`exists_leftInverseAlong_quotientDelJetMap_comp_self`),
`w - L z (U z - (0, S')) = -L z ((u z, S - S'))` is small.

The map `badParameterMap g h a` sends `(z, y)` to `L z (U z - (0, symmKernelChart a y))`. It is
`C¹` where `z` lies in a fixed small ball (`contDiffAt_leftInverseAlong_quotientDelJetMap`,
`contDiffAt_quotientDelJet`), holomorphic in `y` (`contDiff_toEuclideanCLM_symmKernelChart`),
and approximately holomorphic in `z`: its conjugate Wirtinger derivative is bounded by the size
`ε` of the conjugate Wirtinger derivatives of `g` and `h`, by the Leibniz rule
`TauCeti.conjWirtingerDeriv_clm_apply_apply` and the bounds
`exists_norm_conjWirtingerDeriv_leftInverseAlong_quotientDelJetMap_le` and
`exists_forall_norm_conjWirtingerDeriv_quotientDelJet_le`. Read on `EuclideanSpace ℂ ρ` through
an equivalence `ρ ≃ σ ⊕ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})`, for each `a : σ`, these are
finitely many maps on a domain of one complex dimension fewer than the parameters, with compact
sets whose images hold all bad parameters, in the form that the avoidance estimate
`exists_infDist_iUnion_image_ge` takes.

The pointwise estimate and the covering by the images of these maps together make up the
estimate on the bad parameters in the quantitative transversality argument for the derivative
of a quotient in Donaldson's construction of Lefschetz pencils
[Donaldson1999], [Auroux2000, Proposition 2].

## Main results

* `SymplecticGeometry.exists_norm_quotientDelJet_sub_quadraticPerturbation_le`: a bound on the
  jet `U z - M z w` for `z` in the unit ball and `‖w‖ ≤ 1`, depending only on `A` and `σ`.
* `SymplecticGeometry.exists_norm_sub_leftInverseAlong_quotientDelJet_sub_symmKernelChart_le`:
  the estimate above.
* `SymplecticGeometry.badParameterMap`: the map `(z, y) ↦ L z (U z - (0, symmKernelChart a y))`.
* `SymplecticGeometry.exists_norm_conjWirtingerDeriv_badParameterMap_le`: it is `C¹`, bounded,
  with conjugate Wirtinger derivative at most `C * ε`, where `z` lies in a fixed small ball and
  the coordinates of `y` are bounded.
* `SymplecticGeometry.exists_norm_sub_badParameterMap_le_and_norm_conjWirtingerDeriv_le`: the
  bad parameters lie within `C * θ` of the images of compact sets `S a` of `EuclideanSpace ℂ ρ`
  under the maps `badParameterMap g h a` read through the equivalences, and these maps are
  approximately holomorphic on a thickening of `S a` of a fixed radius.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of CP²*][Auroux2000], Proposition 2.
-/

public section

open TauCeti Metric ContinuousLinearMap

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- For `1 ≤ A` there is `C`, depending only on `A` and `σ`, with the following property. Let `g`
and `h` be `C³` on the unit ball with `3`-jet norms at most `A` and `‖h‖ ≥ A⁻¹` there. Then for
`z` in the unit ball and `‖w‖ ≤ 1`, `‖quotientDelJet (g - quadraticPerturbation w) h z‖ ≤ C`. -/
theorem exists_norm_quotientDelJet_sub_quadraticPerturbation_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C, ∀ g h : EuclideanSpace ℂ σ → ℂ,
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 g z ∧ ContDiffAt ℝ 3 h z ∧
        jetNormAt ℝ 3 g z ≤ A ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
      ∀ z ∈ ball 0 1, ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ 1 →
        ‖quotientDelJet (fun y ↦ g y - quadraticPerturbation w y) h z‖ ≤ C := by
  obtain ⟨CU, hCU⟩ := exists_forall_norm_quotientDelJet_le (σ := σ) hA
  obtain ⟨CM, hCM⟩ := exists_norm_quotientDelJetMap_le (σ := σ) hA
  refine ⟨CU + CM, fun g h hgh z hz w hw ↦ ?_⟩
  obtain ⟨hg, hh, hgA, hhA, hhz⟩ := hgh z hz
  have hz₀ : h z ≠ 0 :=
    norm_pos_iff.1 <| (inv_pos.2 (zero_lt_one.trans_le hA)).trans_le hhz
  have hM := (hCM h (fun z hz ↦ ⟨(hgh z hz).2.1, (hgh z hz).2.2.2⟩) z hz).1
  rw [quotientDelJet_sub_quadraticPerturbation (hg.of_le (by norm_num))
    (hh.of_le (by norm_num)) hz₀ w]
  exact (norm_sub_le _ _).trans (add_le_add (hCU hg hh hgA hhA hhz).2.1
    (by simpa using (quotientDelJetMap h z).le_of_opNorm_le_of_le hM hw))

/-- **A bad parameter at a point lies near an image of the left inverse of the jet map.** For
`1 ≤ A` there are `0 < r₀ < 1`, `1 ≤ B` and `C`, depending only on `A` and `σ`, with the
following property. Let `g` and `h` be `C³` on the unit ball with `3`-jet norms at most `A` and
`‖h‖ ≥ A⁻¹` there, let `z ∈ closedBall 0 r₀` and `‖w‖ ≤ 1`, and let
`u = quotientDel (g - quadraticPerturbation w) h`. If `‖u z‖ ≤ θ` and
`‖wirtingerDeriv u z v‖ ≤ θ * ‖v‖` for some `v ≠ 0`, then for some index `a` and some point `y`
of the chart `symmKernelChart a` with coordinates of norm at most `B`, `w` is within `C * θ` of
`L z (quotientDelJet g h z - (0, toEuclideanCLM (symmKernelChart a y)))`, where `L z` is the
left inverse `leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj`. -/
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
  obtain ⟨CJ, hCJ⟩ := exists_norm_quotientDelJet_sub_quadraticPerturbation_le (σ := σ) hA
  set K : ℝ := (2 + √(Fintype.card σ)) * √(Fintype.card σ)
  refine ⟨r₀, hr₀, hr₁, max 1 CJ, le_max_left _ _, CL * (1 + K),
    fun g h hgh z hz w hw θ hu v hv hv' ↦ ?_⟩
  have hz₁ : z ∈ ball (0 : EuclideanSpace ℂ σ) 1 := closedBall_subset_ball hr₁ hz
  obtain ⟨hg, hh, -, -, hhz⟩ := hgh z hz₁
  have hz₀ : h z ≠ 0 :=
    norm_pos_iff.1 <| (inv_pos.2 (zero_lt_one.trans_le hA)).trans_le hhz
  set M := quotientDelJetMap h z
  set L := leftInverseAlong M symmetrizedJetProj
  -- the jet `J` of `u` at `z` is `U z - M z w`
  set J := quotientDelJet (fun y ↦ g y - quadraticPerturbation w y) h z
  have hJ : J = quotientDelJet g h z - M w :=
    quotientDelJet_sub_quadraticPerturbation (hg.of_le (by norm_num))
      (hh.of_le (by norm_num)) hz₀ w
  -- the matrix `S` of its second component is symmetric, with `‖S v‖ ≤ θ ‖v‖`
  set S : Matrix σ σ ℂ := (Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm J.2
  have hS : Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) S = J.2 := StarAlgEquiv.apply_symm_apply _ _
  have hSs : S.IsSymm := isSymm_toEuclideanCLM_symm_quotientDelJet_snd
    ((hg.of_le (by norm_num)).sub
      ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt)
    (hh.of_le (by norm_num)) hz₀
  have hSv : ‖Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) S v‖ ≤ θ * ‖v‖ := by
    rwa [hS, quotientDelJet_snd]
  obtain ⟨a, ha, -⟩ := EuclideanSpace.exists_forall_norm_apply_le_and_eq_smul hv
  obtain ⟨y, -, -, hyB, hyS⟩ := exists_norm_toEuclideanCLM_sub_symmKernelChart_le hSs hv ha hSv
  set S' := Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a y)
  -- the coordinates of `y` are bounded
  refine ⟨a, y, fun i ↦ (hyB i).trans ?_, ?_⟩
  · rw [hS]
    exact max_le_max le_rfl ((norm_snd_le J).trans (hCJ g h hgh z hz₁ w hw))
  -- `w - L z (U z - (0, S')) = -L z (u z, S - S')`
  obtain ⟨hLM, hL⟩ := hCL h (fun z hz ↦ ⟨(hgh z hz).2.1, (hgh z hz).2.2.2⟩) z hz
  have hθ : 0 ≤ θ := (norm_nonneg _).trans hu
  have hK : 0 ≤ K := by positivity
  have hw : w - L (quotientDelJet g h z - (0, S')) = -L (J - (0, S')) := by
    have hLMw : L (M w) = w := by simpa using congrArg (· w) hLM
    rw [hJ, map_sub, map_sub, map_sub, hLMw]
    abel
  have hd : ‖J - (0, S')‖ ≤ (1 + K) * θ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [Prod.fst_sub, sub_zero, show J.1 = _ from quotientDelJet_fst _ _ _]
      nlinarith
    · rw [Prod.snd_sub, ← hS]
      nlinarith
  rw [hw, norm_neg]
  exact (L.le_of_opNorm_le_of_le hL hd).trans_eq (by ring)

/-! ### The approximately holomorphic maps -/

section Map

/-- The map whose images hold the bad parameters: for `a : σ`, it sends a point `z` of
`EuclideanSpace ℂ σ` and a point `y` of the chart `symmKernelChart a` to
`L z (U z - (0, symmKernelChart a y))`, where `U z = quotientDelJet g h z` and `L z` is the left
inverse `leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj`. -/
noncomputable def badParameterMap (g h : EuclideanSpace ℂ σ → ℂ) (a : σ)
    (p : EuclideanSpace ℂ σ × EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) :
    EuclideanSpace ℂ (σ ⊕ Sym2 σ) :=
  (quotientDelJetMap h p.1).leftInverseAlong symmetrizedJetProj
    (quotientDelJet g h p.1 - (0, Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a p.2)))

/-- The defining formula of `badParameterMap`. -/
theorem badParameterMap_def (g h : EuclideanSpace ℂ σ → ℂ) (a : σ)
    (p : EuclideanSpace ℂ σ × EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) :
    badParameterMap g h a p = (quotientDelJetMap h p.1).leftInverseAlong symmetrizedJetProj
      (quotientDelJet g h p.1 -
        (0, Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a p.2))) :=
  (rfl)

/-- **Approximate holomorphy of `badParameterMap`.** For `1 ≤ A` and `1 ≤ B` there are
`0 < r₀ < 1` and `C`, depending only on `A`, `B` and `σ`, with the following property. Let `g`
and `h` be `C³` on the unit ball with `3`-jet norms at most `A` and `‖h‖ ≥ A⁻¹` there, and let
`0 ≤ ε` bound the `2`-jet norms there of the functions `y ↦ \bar∂g(y) eⱼ` and
`y ↦ \bar∂h(y) eⱼ`. Then at every point `p = (z, y)` with `z ∈ closedBall 0 r₀` and coordinates
of `y` of norm at most `B`, the map `badParameterMap g h a` is `C¹`, of norm at most `C`, and its
conjugate Wirtinger derivative has norm at most `C * ε`. -/
theorem exists_norm_conjWirtingerDeriv_badParameterMap_le {A : ℝ} (hA : 1 ≤ A) {B : ℝ}
    (hB : 1 ≤ B) :
    ∃ r₀, 0 < r₀ ∧ r₀ < 1 ∧ ∃ C, ∀ (g h : EuclideanSpace ℂ σ → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 g z ∧ ContDiffAt ℝ 3 h z ∧
        jetNormAt ℝ 3 g z ≤ A ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
      (∀ z ∈ ball 0 1, ∀ j,
        jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv g y (EuclideanSpace.single j 1)) z ≤ ε ∧
          jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤ ε) →
      ∀ (a : σ) (p : EuclideanSpace ℂ σ × EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})),
        p.1 ∈ closedBall 0 r₀ → (∀ i, ‖p.2 i‖ ≤ B) →
        ContDiffAt ℝ 1 (badParameterMap g h a) p ∧ ‖badParameterMap g h a p‖ ≤ C ∧
          ‖conjWirtingerDeriv (badParameterMap g h a) p‖ ≤ C * ε := by
  obtain ⟨rI, hrI, hrI1, _, hCI⟩ :=
    exists_isInvertible_symmetrizedJetProj_comp_quotientDelJetMap (σ := σ) hA
  obtain ⟨rL, hrL, -, CL, hCL⟩ :=
    exists_norm_conjWirtingerDeriv_leftInverseAlong_quotientDelJetMap_le (σ := σ) hA
  obtain ⟨CU, hCU⟩ := exists_forall_norm_quotientDelJet_le (σ := σ) hA
  obtain ⟨CD, hCD⟩ :=
    exists_forall_norm_conjWirtingerDeriv_quotientDelJet_le (σ := σ) (zero_lt_one.trans_le hA)
  set K : ℝ := (1 + √(Fintype.card σ) * B) ^ 2 * (Fintype.card σ ^ 2 * B)
  have hK : 0 ≤ K := by positivity
  set C₁ := max CL 0
  set C₂ := max CU 0 + K
  set C₃ := max CD 0
  refine ⟨min rI rL, lt_min hrI hrL, (min_le_left _ _).trans_lt hrI1, C₁ * (C₂ + C₃),
    fun g h ε hε hgh hb a p hp hpB ↦ ?_⟩
  have hz₁ : p.1 ∈ ball (0 : EuclideanSpace ℂ σ) 1 :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt hrI1) hp
  obtain ⟨hg, hh, hgA, hhA, hhz⟩ := hgh p.1 hz₁
  have hz₀ : h p.1 ≠ 0 :=
    norm_pos_iff.1 <| (inv_pos.2 (zero_lt_one.trans_le hA)).trans_le hhz
  have hh' (z) (hz : z ∈ ball (0 : EuclideanSpace ℂ σ) 1) :
      ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖ :=
    ⟨(hgh z hz).2.1, (hgh z hz).2.2.2⟩
  obtain ⟨hinv, -⟩ := hCI h hh' p.1 (closedBall_subset_closedBall (min_le_left _ _) hp)
  obtain ⟨-, hLn, hLd, -, hLc⟩ := hCL h ε hε hh' (fun z hz j ↦ (hb z hz j).2) p.1
    (closedBall_subset_closedBall (min_le_right _ _) hp)
  obtain ⟨hUd, hUn, -⟩ := hCU hg hh hgA hhA hhz
  have hUc := hCD hg hh ((jetNormAt_mono g p.1 (by norm_num)).trans hgA)
    ((jetNormAt_mono h p.1 (by norm_num)).trans hhA) hhz (fun j ↦ (hb _ hz₁ j).1)
    (fun j ↦ (hb _ hz₁ j).2)
  set L := fun y : EuclideanSpace ℂ σ ↦ (quotientDelJetMap h y).leftInverseAlong symmetrizedJetProj
  set T := fun y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
    Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a y)
  set V := fun q : EuclideanSpace ℂ σ × EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
    quotientDelJet g h q.1 - ((0 : EuclideanSpace ℂ σ), T q.2)
  have hF : badParameterMap g h a = fun q ↦ L q.1 (V q) :=
    funext fun q ↦ badParameterMap_def g h a q
  -- regularity of the two factors
  have hT : ContDiff ℂ 1 T := contDiff_toEuclideanCLM_symmKernelChart a
  have hL₁ : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℂ σ × _ ↦ L q.1) p :=
    (contDiffAt_leftInverseAlong_quotientDelJetMap hh hz₀ (by norm_num) hinv).comp p
      contDiffAt_fst
  have hTc : DifferentiableAt ℂ
      (fun q : EuclideanSpace ℂ σ × _ ↦ ((0 : EuclideanSpace ℂ σ), T q.2)) p :=
    (differentiableAt_const _).prodMk
      ((hT.differentiable one_ne_zero).differentiableAt.comp p differentiableAt_snd)
  have hV₁ : ContDiffAt ℝ 1 V p :=
    ((contDiffAt_quotientDelJet hg hh hz₀ (by norm_num)).comp p contDiffAt_fst).sub
      (contDiffAt_const.prodMk ((hT.restrict_scalars ℝ).contDiffAt.comp p contDiffAt_snd))
  -- their conjugate Wirtinger derivatives only see the `z`-variable
  set P := ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ σ)
    (EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}))
  have hP : DifferentiableAt ℝ (quotientDelJet g h ∘ P) p := by
    rw [ContinuousLinearMap.coe_fst']
    exact hUd.comp p differentiableAt_fst
  have hVc : conjWirtingerDeriv V p = (conjWirtingerDeriv (quotientDelJet g h) p.1).comp P := by
    rw [show V = fun q ↦ (quotientDelJet g h ∘ P) q - ((0 : EuclideanSpace ℂ σ), T q.2) by
        rw [ContinuousLinearMap.coe_fst']; rfl,
      conjWirtingerDeriv_fun_sub hP (hTc.restrictScalars ℝ), hTc.conjWirtingerDeriv_eq_zero,
      sub_zero]
    exact P.conjWirtingerDeriv_comp_right hUd
  have hLc' : conjWirtingerDeriv (fun q : EuclideanSpace ℂ σ × _ ↦ L q.1) p =
      (conjWirtingerDeriv L p.1).comp P := by
    rw [show (fun q : EuclideanSpace ℂ σ × _ ↦ L q.1) = L ∘ P by
      rw [ContinuousLinearMap.coe_fst']; rfl]
    exact P.conjWirtingerDeriv_comp_right hLd
  -- the bounds
  have hC₁ : ‖L p.1‖ ≤ C₁ := hLn.trans (le_max_left _ _)
  have hVn : ‖V p‖ ≤ C₂ := by
    refine (norm_sub_le _ _).trans (add_le_add (hUn.trans (le_max_left _ _)) ?_)
    rw [Prod.norm_def, norm_zero]
    exact max_le hK (norm_toEuclideanCLM_symmKernelChart_le hB hpB)
  have hF₁ : ContDiffAt ℝ 1 (fun q ↦ L q.1 (V q)) p := by
    have h := ((ContinuousLinearMap.restrictScalarsL ℂ
      (EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ))
      (EuclideanSpace ℂ (σ ⊕ Sym2 σ)) ℝ ℝ).contDiff.contDiffAt.comp p hL₁).clm_apply hV₁
    simpa only [Function.comp_apply, ContinuousLinearMap.coe_restrict_scalarsL',
      ContinuousLinearMap.coe_restrictScalars'] using h
  refine ⟨hF ▸ hF₁, ?_, ?_⟩
  · rw [hF]
    calc _ ≤ C₁ * C₂ := (L p.1).le_of_opNorm_le_of_le hC₁ hVn
      _ ≤ C₁ * (C₂ + C₃) := by
        gcongr
        exact le_add_of_nonneg_right (le_max_right _ _)
  rw [hF]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [conjWirtingerDeriv_clm_apply_apply (hL₁.differentiableAt one_ne_zero)
    (hV₁.differentiableAt one_ne_zero), hVc, hLc']
  simp only [ContinuousLinearMap.comp_apply]
  have hv : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h₁ : ‖conjWirtingerDeriv (quotientDelJet g h) p.1 v.1‖ ≤ C₃ * ε * ‖v‖ :=
    ((conjWirtingerDeriv (quotientDelJet g h) p.1).le_opNorm _).trans
      (mul_le_mul (hUc.trans (by gcongr; exact le_max_left _ _)) hv (norm_nonneg _)
        (by positivity))
  have h₂ : ‖conjWirtingerDeriv L p.1 v.1‖ ≤ C₁ * ε * ‖v‖ :=
    ((conjWirtingerDeriv L p.1).le_opNorm _).trans
      (mul_le_mul (hLc.trans (by gcongr; exact le_max_left _ _)) hv (norm_nonneg _)
        (by positivity))
  calc _ ≤ ‖L p.1‖ * ‖conjWirtingerDeriv (quotientDelJet g h) p.1 v.1‖ +
        ‖conjWirtingerDeriv L p.1 v.1‖ * ‖V p‖ :=
        (norm_add_le _ _).trans (add_le_add ((L p.1).le_opNorm _)
          ((conjWirtingerDeriv L p.1 v.1).le_opNorm _))
    _ ≤ C₁ * (C₃ * ε * ‖v‖) + C₁ * ε * ‖v‖ * C₂ := by gcongr
    _ = C₁ * (C₂ + C₃) * ε * ‖v‖ := by ring

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- **Bad parameters lie near the images of finitely many approximately holomorphic maps.** For
`1 ≤ A` there are `r₀ > 0`, `B ≥ 1`, `C` and `r > 0`, depending only on `A`, `σ` and `ρ`, with
the following property. Fix, for each `a : σ`, an equivalence `e a` of `ρ` with
`σ ⊕ (τ ⊕ Sym2 τ)`, `τ = {i // i ≠ a}`, and split `x : EuclideanSpace ℂ ρ` along it into
`Φ a x = (z, y)`. Let `S a` be the set of the `x` with `‖z‖ ≤ r₀` and coordinates of `y` of norm
at most `B`, and `G a = badParameterMap g h a ∘ Φ a`. Then each `S a` is compact, and for `g` and
`h` that are `C³` on the unit ball with `3`-jet norms at most `A` and `‖h‖ ≥ A⁻¹` there:
* if at `z ∈ closedBall 0 r₀` the function `u = quotientDel (g - quadraticPerturbation w) h`,
  for `‖w‖ ≤ 1`, has `‖u z‖ ≤ θ` and `‖wirtingerDeriv u z v‖ ≤ θ * ‖v‖` for some `v ≠ 0`, then
  `w` is within `C * θ` of `G a x` for some `a` and some `x ∈ S a`;
* if `0 ≤ ε` bounds the `2`-jet norms on the unit ball of the functions `y ↦ \bar∂g(y) eⱼ` and
  `y ↦ \bar∂h(y) eⱼ`, then on `thickening r (S a)` each `G a` is `C¹`, of norm at most `C`, with
  conjugate Wirtinger derivatives at most `C * ε` along the coordinate vectors. -/
theorem exists_norm_sub_badParameterMap_le_and_norm_conjWirtingerDeriv_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ r₀, 0 < r₀ ∧ ∃ B, 1 ≤ B ∧ ∃ C, ∃ r, 0 < r ∧
      ∀ e : ∀ a : σ, ρ ≃ σ ⊕ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}),
      let Φ a := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (e a)).toContinuousLinearEquiv.trans
        EuclideanSpace.sumEquivProd
      let S a := {x : EuclideanSpace ℂ ρ | ‖(Φ a x).1‖ ≤ r₀ ∧ ∀ i, ‖(Φ a x).2 i‖ ≤ B}
      (∀ a, IsCompact (S a)) ∧
      ∀ g h : EuclideanSpace ℂ σ → ℂ,
        (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 g z ∧ ContDiffAt ℝ 3 h z ∧
          jetNormAt ℝ 3 g z ≤ A ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
        (∀ z ∈ closedBall 0 r₀, ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ 1 → ∀ θ : ℝ,
          ‖quotientDel (fun y ↦ g y - quadraticPerturbation w y) h z‖ ≤ θ →
          ∀ v : EuclideanSpace ℂ σ, v ≠ 0 →
          ‖wirtingerDeriv (quotientDel (fun y ↦ g y - quadraticPerturbation w y) h) z v‖ ≤
            θ * ‖v‖ →
          ∃ a, ∃ x ∈ S a, ‖w - badParameterMap g h a (Φ a x)‖ ≤ C * θ) ∧
        ∀ ε : ℝ, 0 ≤ ε →
          (∀ z ∈ ball 0 1, ∀ j,
            jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv g y (EuclideanSpace.single j 1)) z ≤ ε ∧
              jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤
                ε) →
          ∀ a, ∀ x ∈ thickening r (S a),
            ContDiffAt ℝ 1 (fun x ↦ badParameterMap g h a (Φ a x)) x ∧
              ‖badParameterMap g h a (Φ a x)‖ ≤ C ∧
              ∀ j, ‖conjWirtingerDeriv (fun x ↦ badParameterMap g h a (Φ a x)) x
                (EuclideanSpace.single j 1)‖ ≤ C * ε := by
  obtain ⟨rN, hrN, -, B, hB, CN, hCN⟩ :=
    exists_norm_sub_leftInverseAlong_quotientDelJet_sub_symmKernelChart_le (σ := σ) hA
  obtain ⟨rR, hrR, -, CR, hCR⟩ :=
    exists_norm_conjWirtingerDeriv_badParameterMap_le (σ := σ) hA (B := B + 1) (by linarith)
  set r₀ := min rN (rR / 2)
  have hr₀ : 0 < r₀ := lt_min hrN (by positivity)
  refine ⟨r₀, hr₀, B, hB, max CN (max CR 0), min 1 (rR / 2), lt_min one_pos (by positivity),
    fun e ↦ ?_⟩
  intro Φ S
  -- both parts of `Φ a v` have norm at most `‖v‖`
  have hΦ (a : σ) (v : EuclideanSpace ℂ ρ) : ‖(Φ a v).1‖ ≤ ‖v‖ ∧ ‖(Φ a v).2‖ ≤ ‖v‖ := by
    have h₁ := EuclideanSpace.norm_sumEquivProd_fst_le
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (e a) v)
    have h₂ := EuclideanSpace.norm_sumEquivProd_snd_le
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (e a) v)
    rw [LinearIsometryEquiv.norm_map] at h₁ h₂
    -- `Φ a v` is `sumEquivProd (piLpCongrLeft (e a) v)`, by the `let` that defines `Φ`
    exact ⟨h₁, h₂⟩
  refine ⟨fun a ↦ ?_, fun g h hgh ↦ ⟨fun z hz w hw θ hu v hv hv' ↦ ?_, fun ε hε hb a x hx ↦ ?_⟩⟩
  · -- `S a` is the preimage under `Φ a` of a product of compact sets
    have hS : S a = Φ a ⁻¹' (closedBall 0 r₀ ×ˢ
        {y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) | ∀ i, ‖y i‖ ≤ B}) := by
      ext x
      simp [S]
    rw [hS]
    exact (Φ a).toHomeomorph.isCompact_preimage.2
      ((isCompact_closedBall 0 r₀).prod (PiLp.isCompact_setOf_forall_norm_apply_le B))
  · -- the bad parameters
    obtain ⟨a, y, hyB, hwy⟩ := hCN g h hgh z (closedBall_subset_closedBall (min_le_left _ _) hz)
      w hw θ hu v hv hv'
    have hθ : 0 ≤ θ := (norm_nonneg _).trans hu
    refine ⟨a, (Φ a).symm (z, y), ?_, ?_⟩
    · simp only [S, Set.mem_ofPred_eq, ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨mem_closedBall_zero_iff.1 hz, hyB⟩
    · rw [ContinuousLinearEquiv.apply_symm_apply, badParameterMap_def]
      exact hwy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hθ)
  · -- regularity on the thickening: both parts of `Φ a` are `1`-Lipschitz
    have hL₁ : LipschitzWith 1 fun y ↦ (Φ a y).1 :=
      AddMonoidHomClass.lipschitz_of_bound_nnNorm
        ((ContinuousLinearMap.fst ℂ _ _).comp (Φ a).toContinuousLinearMap) 1 fun v ↦ by
          simpa [← NNReal.coe_le_coe] using (hΦ a v).1
    have hL₂ : LipschitzWith 1 fun y ↦ (Φ a y).2 :=
      AddMonoidHomClass.lipschitz_of_bound_nnNorm
        ((ContinuousLinearMap.snd ℂ _ _).comp (Φ a).toContinuousLinearMap) 1 fun v ↦ by
          simpa [← NNReal.coe_le_coe] using (hΦ a v).2
    have hp₁ : (Φ a x).1 ∈ closedBall (0 : EuclideanSpace ℂ σ) rR :=
      mem_closedBall_zero_iff.2 ((hL₁.norm_lt_of_mem_thickening (s := S a) (fun _ hy ↦ hy.1)
        hx).le.trans (by linarith [min_le_right rN (rR / 2), min_le_right 1 (rR / 2)]))
    have hp₂ (i) : ‖(Φ a x).2 i‖ ≤ B + 1 := by
      have hL : LipschitzWith 1 fun y ↦ (Φ a y).2 i := by
        simpa [Function.comp_def] using (PiLp.lipschitzWith_apply i).comp hL₂
      exact (hL.norm_lt_of_mem_thickening (s := S a) (fun _ hy ↦ hy.2 i) hx).le.trans
        (by linarith [min_le_left 1 (rR / 2)])
    obtain ⟨hc, hn, hd'⟩ := hCR g h ε hε hgh hb a (Φ a x) hp₁ hp₂
    refine ⟨hc.comp x ((Φ a).contDiff.restrict_scalars ℝ).contDiffAt,
      hn.trans ((le_max_left _ _).trans
      (le_max_right _ _)), fun j ↦ ?_⟩
    have hj : ‖Φ a (EuclideanSpace.single j 1)‖ ≤ 1 := by
      rw [Prod.norm_def]
      have := hΦ a (EuclideanSpace.single j 1)
      rw [show ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 by simp] at this
      exact max_le this.1 this.2
    rw [show (fun x ↦ badParameterMap g h a (Φ a x)) = badParameterMap g h a ∘ Φ a from rfl,
      conjWirtingerDeriv_comp_continuousLinearEquiv, ContinuousLinearMap.comp_apply]
    calc _ ≤ CR * ε * 1 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd' hj
          (norm_nonneg _) ((norm_nonneg _).trans hd'))
      _ ≤ max CN (max CR 0) * ε := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε

end Map

end SymplecticGeometry

end
