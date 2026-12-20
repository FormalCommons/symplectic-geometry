/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Analysis.Normed.Algebra.Exponential
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeS
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic

/-!
# How far the short-time maps of the negative gradient flow move a point of the box

Let `c` be a critical point of a `C²` function `f` on a compact manifold with a Riemannian metric
`g`, and `B` a box chart at `c` (`SymplecticGeometry.NegGradientBoxChart`), with chart `q`. Read
the negative gradient flow `φ` on `Eₛ × Eᵤ`, with `Eₛ = B.stable` and `Eᵤ = B.unstable`, as by
`SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm`. This file shows that
there is a constant `K` such that on every small box, for `h ∈ [0, 1]`, the time-`h` map moves a
point `p = (x, y)` by at most `K * h` in the unstable factor, and by at most `K * h * ‖x‖` in the
stable factor. These are the hypotheses on the semiflow of
`SymplecticGeometry.exists_forall_norm_sub_le_mul_abs_sub_of_mem_boxGluingPairs` and
`SymplecticGeometry.norm_sub_le_of_image_closedBall_eq`.

The proof does not integrate the field. On every small box, the time-`h` map is close to the
product of the restrictions of `exp (h • A)` to the two factors, up to an error `h` times the
distance (`SymplecticGeometry.exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm`),
and `‖exp (h • A) - 1‖ ≤ |h| * (Real.exp ‖A‖ - 1)` for `|h| ≤ 1` (`norm_exp_smul_sub_one_le`).
For the unstable factor, compare `p` with `0`, which the time maps fix. For the stable factor,
compare `(x, y)` with `(0, y)`, whose images stay on the unstable axis
(`Flow.eventually_forall_comp_comp_symm_mem_of_nonpos`).

## Main results

* `SymplecticGeometry.exists_norm_sub_le_comp_negGradientFlow_comp_symm`: the bounds on the
  displacement by the short-time maps, for every map of `Eₛ × Eᵤ` whose time-`h` maps agree on the
  box with those of the flow read in the chart.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma, in whose box this file reads the flow).
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The short-time maps of the negative gradient flow move points of the box by `O(h)`, and by
`O(h ‖x‖)` in the stable factor.** Let `c` be a critical point of a `C²` function `f`, and `B` a
box chart at `c` (`SymplecticGeometry.NegGradientBoxChart`), with chart `q = B.q`. Let
`ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` read a vector of `E` in the tangent space at `c`,
which has the norm of the metric at `c`, and let `Eₛ = B.stable` and `Eᵤ = B.unstable`.

Then there are `K` and `r₁ > 0` such that for every `r ≤ r₁` and every
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`h` maps, `h ∈ [0, 1]`, agree on the box of radius `r`
with the time-`h` map `ι ∘ q ∘ φ h ∘ q.symm ∘ ι⁻¹` read through `(x, y) ↦ x + y`, every point `p`
of that box and every `h ∈ [0, 1]` satisfy `‖(Φ h p).2 - p.2‖ ≤ K * h` and
`‖(Φ h p).1 - p.1‖ ≤ K * h * ‖p.1‖`. The constant `K` depends neither on `r` nor on `Φ`. The map
`Φ` of `SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm` satisfies the
hypothesis on every small enough box. -/
theorem exists_norm_sub_le_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ K : ℝ≥0, ∃ r₁ > 0, ∀ r ≤ r₁, ∀ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable,
      (∀ h ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
        ((Φ h p).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ h p).2 =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((B.q ∘ negGradientFlow g hf h ∘ B.q.symm)
            (tangentSpaceCastModel 𝓘(ℝ, E) c ((p.1 : TangentSpace 𝓘(ℝ, E) c) + p.2)))) →
      (∀ p ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r, ∀ h ∈ Icc (0 : ℝ) 1,
        ‖(Φ h p).2 - p.2‖ ≤ K * h) ∧
      ∀ p ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r, ∀ h ∈ Icc (0 : ℝ) 1,
        ‖(Φ h p).1 - p.1‖ ≤ K * h * ‖p.1‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let V := TangentSpace 𝓘(ℝ, E) c
  let κ : V ≃L[ℝ] E := tangentSpaceCastModel 𝓘(ℝ, E) c
  have hE := B.isCompl_stable_unstable
  set φ := negGradientFlow g hf
  -- The time maps approximate their linear part with error `h`, on the box of radius `r₁`.
  obtain ⟨r₁, hr₁, happ⟩ := exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm g
    hf hc B.coe_A B.isIdempotentElem_P B.commute_A_P B.mem_maximalAtlas B.mem_source B.apply_self
    B.hasFDerivAt _ _ B.stable_def B.unstable_def 1 one_pos
  -- The time maps keep the unstable axis near `0`.
  obtain ⟨ρ, hρ, R, hR, hPq⟩ := B.exists_negGradientFlow_mem_iff
  have hax := φ.eventually_forall_comp_comp_symm_mem_of_nonpos (B := {z | B.P z = 0})
    (negGradientFlow_eq_self g hf hc) B.mem_source B.apply_self hρ hR (fun z hz ↦ (hPq z hz).2)
    isCompact_Icc (K := Icc 0 1)
  obtain ⟨ε, hε, hεax⟩ := Metric.eventually_nhds_iff.1
    ((κ.continuous.tendsto' 0 0 (map_zero _)).eventually hax)
  -- The bound on `exp (h • A) - 1`, read in `V`.
  set a := ‖(κ.symm : E →L[ℝ] V)‖ * ‖(κ : V →L[ℝ] E)‖ * (Real.exp ‖B.A‖ - 1) with ha
  have ha0 : 0 ≤ a := mul_nonneg (by positivity)
    (sub_nonneg.2 (Real.one_le_exp (norm_nonneg _)))
  have hexp {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (v : V) :
      ‖κ.symm (exp (h • B.A) (κ v)) - v‖ ≤ a * h * ‖v‖ := by
    have hv : κ.symm (exp (h • B.A) (κ v)) - v = κ.symm ((exp (h • B.A) - 1) (κ v)) := by
      simp [map_sub]
    rw [hv]
    calc ‖κ.symm ((exp (h • B.A) - 1) (κ v))‖
        ≤ ‖(κ.symm : E →L[ℝ] V)‖ * (‖exp (h • B.A) - 1‖ * (‖(κ : V →L[ℝ] E)‖ * ‖v‖)) := by
          refine ((κ.symm : E →L[ℝ] V).le_opNorm _).trans ?_
          gcongr
          exact ((exp (h • B.A) - 1).le_opNorm _).trans
            (by gcongr; exact (κ : V →L[ℝ] E).le_opNorm v)
      _ ≤ ‖(κ.symm : E →L[ℝ] V)‖ * (h * (Real.exp ‖B.A‖ - 1) * (‖(κ : V →L[ℝ] E)‖ * ‖v‖)) := by
          gcongr
          simpa [abs_of_nonneg hh.1] using
            norm_exp_smul_sub_one_le B.A (abs_le.2 ⟨by linarith [hh.1], hh.2⟩)
      _ = a * h * ‖v‖ := by rw [ha]; ring
  refine ⟨⟨2 + a, by positivity⟩, min (min r₁ (ε / 2)) 1,
    lt_min (lt_min hr₁ (half_pos hε)) one_pos, fun r hr Φ hΦ ↦ ?_⟩
  have hr₁' : r ≤ r₁ := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrε : r < ε := hr.trans_lt ((min_le_left _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hε)))
  have hr1 : r ≤ 1 := hr.trans (min_le_right _ _)
  -- Two points of `Eₛ × Eᵤ` with the same sum are equal.
  have hinj {u v : B.stable × B.unstable} (huv : (u.1 : V) + u.2 = (v.1 : V) + v.2) : u = v :=
    (Submodule.prodEquivOfIsCompl B.stable B.unstable hE).injective (by
      rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']; exact huv)
  -- The norm of a difference in a factor is that in `V`, which `hexp` bounds.
  have hexp' {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {W : Submodule ℝ V} {L : W →L[ℝ] W}
      (hL : ∀ w : W, (L w : V) = κ.symm (exp (h • B.A) (κ w))) (w : W) :
      ‖L w - w‖ ≤ a * h * ‖w‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sub, hL, ← Submodule.norm_coe]
    exact hexp hh w
  have hq0 : B.q.symm 0 = c := by rw [← B.apply_self, B.q.left_inv B.mem_source]
  have hmemᵤ (v : V) : v ∈ B.unstable ↔ B.P (κ v) = 0 := by simp [B.unstable_def, κ]
  suffices H : ∀ p ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
      ∀ h ∈ Icc (0 : ℝ) 1,
        ‖(Φ h p).2 - p.2‖ ≤ (2 + a) * h ∧ ‖(Φ h p).1 - p.1‖ ≤ (2 + a) * h * ‖p.1‖ from
    ⟨fun p hp h hh ↦ (H p hp h hh).1, fun p hp h hh ↦ (H p hp h hh).2⟩
  intro p hp h hh
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hp.1)
  have h0box : (0 : B.stable × B.unstable) ∈
      closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r :=
    ⟨mem_closedBall_self hr0, mem_closedBall_self hr0⟩
  obtain ⟨S, T, hS, -, hT, -, happ'⟩ := happ h ⟨by linarith [hh.1], hh.2⟩
  have hF := happ' r hr₁' (Φ h) (hΦ h hh)
  have hcF : ((1 * Real.toNNReal |h| : ℝ≥0) : ℝ) = h := by
    simp [abs_of_nonneg hh.1, hh.1]
  have hS' := hexp' hh (L := (S : B.stable →L[ℝ] B.stable)) hS
  have hT' := hexp' hh (L := (T : B.unstable →L[ℝ] B.unstable)) hT
  -- The time maps fix `0`.
  have hΦ0 : Φ h 0 = 0 := hinj (by
    rw [hΦ h hh 0 h0box]
    simp [hq0, φ, negGradientFlow_eq_self g hf hc, B.apply_self])
  -- The time maps keep the unstable axis.
  have hΦax : (Φ h (0, p.2)).1 = 0 := by
    have hw := hεax (y := (p.2 : V)) (by
      rw [dist_zero_right, Submodule.norm_coe]
      exact (mem_closedBall_zero_iff.1 hp.2).trans_lt hrε) h hh ((hmemᵤ _).1 p.2.property)
    have hmem : ((Φ h (0, p.2)).1 : V) ∈ B.unstable := by
      have hsum := hΦ h hh (0, p.2) ⟨mem_closedBall_self hr0, hp.2⟩
      rw [← eq_sub_iff_add_eq] at hsum
      rw [hsum]
      refine B.unstable.sub_mem ((hmemᵤ _).2 ?_) (Φ h (0, p.2)).2.property
      simpa [κ] using hw
    exact Subtype.ext (Submodule.disjoint_def.1 hE.disjoint _ (Φ h (0, p.2)).1.property hmem)
  refine ⟨?_, ?_⟩
  · -- Compare `p` with `0`, and the linear part with the identity.
    have h1 := ApproximatesLinearOn.norm_snd_sub_sub_le hF hp h0box
    simp only [hΦ0, hcF, Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
    have hp1 : ‖p.1‖ ≤ 1 := (mem_closedBall_zero_iff.1 hp.1).trans hr1
    have hp2 : ‖p.2‖ ≤ 1 := (mem_closedBall_zero_iff.1 hp.2).trans hr1
    calc ‖(Φ h p).2 - p.2‖ ≤ ‖(Φ h p).2 - T p.2‖ + ‖T p.2 - p.2‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ h * (1 + 1) + a * h * 1 := add_le_add (h1.trans (by gcongr; exact hh.1))
          ((by simpa using hT' p.2 : ‖T p.2 - p.2‖ ≤ a * h * ‖p.2‖).trans
            (by gcongr; exact mul_nonneg ha0 hh.1))
      _ = (2 + a) * h := by ring
  · -- Compare `p` with `(0, p.2)`, and the linear part with the identity.
    have h1 := (norm_fst_le _).trans
      (ApproximatesLinearOn.norm_sub_sub_prodMap_le hF hp (q := ((0 : B.stable), p.2))
        ⟨mem_closedBall_self hr0, hp.2⟩)
    simp only [hΦax, hcF, Prod.fst_sub, sub_zero, sub_self, norm_zero, add_zero,
      ContinuousLinearMap.coe_prodMap'] at h1
    calc ‖(Φ h p).1 - p.1‖ ≤ ‖(Φ h p).1 - S p.1‖ + ‖S p.1 - p.1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ h * ‖p.1‖ + a * h * ‖p.1‖ := add_le_add (by simpa using h1) (by simpa using hS' p.1)
      _ ≤ (2 + a) * h * ‖p.1‖ := by nlinarith [norm_nonneg p.1, hh.1]

end SymplecticGeometry

end
