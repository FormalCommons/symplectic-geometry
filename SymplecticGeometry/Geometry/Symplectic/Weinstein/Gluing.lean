/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# A Weinstein domain from a height near the boundary

Let `(W, σ, Y)` be a compact Liouville domain (`SymplecticGeometry.IsStrongFilling σ univ Y`),
with a smooth height `H : W → ℝ` that is `T > 0` on `∂W`, less than `T` on the interior, and
satisfies `dH(Y) = 1` wherever `H ≥ 0`. Let `φ` be a function on `W` whose restriction to the
interior is generalized Morse, with `Y` gradient-like for it; nothing is asked of `φ` on `∂W`.
This file glues `φ` to the height into a Weinstein domain structure on `W`.

## Main results

* `SymplecticGeometry.IsStrongFilling.exists_isWeinsteinDomain_of_height`: there are `f` and `c`
  with `IsWeinsteinDomain σ Y f c`, and `f = φ` on `{H < a}` for some `a > 0`.

## Implementation notes

For `w = T / 3` and the cutoff `χ = TauCeti.linearCutoff (.id ℝ ℝ) w⁻¹ w`, which is `0` on
`(-∞, w]`, `1` on `[2w, ∞)` and nondecreasing, the function is
`f = φ + (χ ∘ H) (A + H - φ) = (1 - χ ∘ H) φ + (χ ∘ H) (A + H)` and `c = A + T`, where `A` bounds
`φ` above on the compact set `{H ≤ 2w}`, which lies in the interior. On `{H > 2w}`, which contains
`∂W`, `f = A + H`; on `{H < w}`, `f = φ`. Where `H ≥ w`, the field `Y` does not vanish since
`dH(Y) = 1`, so `dφ(Y) > 0` by the gradient-like condition, and
`df(Y) = (1 - χ) dφ(Y) + χ + χ'(H) (A + H - φ) > 0`, since `A + H - φ > 0` where `χ' ≠ 0`. So `f`
has no critical point there, and `isGradientLikeAt_of_mvfderiv_apply_pos` gives the
gradient-like condition near such points; near the others it is that of `φ`
(`IsGradientLikeAt.congr_of_eventuallyEq`), and so are the critical points
(`IsGeneralizedMorse.of_forall_eventuallyEq`). The first of these needs the field to be
continuous on the interior, which `IsLocalDiffeomorph.contMDiff_mpullback` gives for the
inclusion of the interior, whose differential is the identity; the passage from local to global
gradient-like fields (`isGradientLike_of_forall_isGradientLikeAt`) needs the interior to be
Hausdorff, which is a hypothesis, and σ-compact, which it is as the union of the compact sets
`{H ≤ T - 1 / (k + 1)}`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B, the proof
  of Proposition 13
-/

public section

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]
  {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

/-- A step of `exists_isWeinsteinDomain_of_height`: at a point of the interior where `H ≥ 0`, so
that `dH(Y) = 1`, the function `φ + χ(H) (A + H - φ)` increases along `Y`, for `0 ≤ χ ≤ 1` and
`χ'(H) (A + H - φ) ≥ 0` at that point. -/
private theorem mvfderiv_add_mul_apply_pos {H φ : W → ℝ} (hH : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ H)
    (hHY : ∀ x, 0 ≤ H x → mvfderiv (𝓡∂ (n + 1)) H x (Y x) = 1)
    (hφ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ fun x : (𝓡∂ (n + 1)).interior W ↦ φ x)
    (hφY : IsGradientLike (fun x : (𝓡∂ (n + 1)).interior W ↦ φ x)
      fun x ↦ (Y x : EuclideanSpace ℝ (Fin (n + 1))))
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1) {A : ℝ}
    {x : (𝓡∂ (n + 1)).interior W} (hx : 0 ≤ H x)
    (hK : 0 ≤ deriv χ (H x) * (A + H x - φ x)) :
    0 < mvfderiv (𝓡 (n + 1))
      (fun y : (𝓡∂ (n + 1)).interior W ↦ φ y + χ (H y) * (A + H y - φ y)) x (Y x) := by
  set p : (𝓡∂ (n + 1)).interior W → ℝ := fun x ↦ φ x
  set h : (𝓡∂ (n + 1)).interior W → ℝ := fun x ↦ H x
  have hpd : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) p x := (hφ x).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val x :=
    ((𝓡∂ (n + 1)).contMDiff_subtypeVal_interior (n := 1) x).mdifferentiableAt one_ne_zero
  have hHd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) H x := (hH x).mdifferentiableAt (by simp)
  have hhd : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) h x := hHd.comp x hval
  -- `dh(Y) = 1`, so `Y x ≠ 0` and `dφ(Y) > 0`.
  have hdh : mvfderiv (𝓡 (n + 1)) h x (Y x) = 1 := by
    have := mvfderiv_comp_apply (f := Subtype.val) (g := H) x hHd hval (Y x)
    rw [ModelWithCorners.mfderiv_subtypeVal_interior] at this
    exact this.trans (hHY x hx)
  have hY0 : (Y x : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h0 ↦
    one_ne_zero (hdh.symm.trans (congrArg _ h0) |>.trans (map_zero _))
  have hdp : 0 < mvfderiv (𝓡 (n + 1)) p x (Y x) :=
    hφY.mvfderiv_apply_pos fun hc ↦ hY0 (hφY.eq_zero_iff.2 hc)
  have hud : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) (fun y ↦ χ (h y)) x :=
    (hχ _).mdifferentiableAt.comp x hhd
  have hdu : mvfderiv (𝓡 (n + 1)) (fun y ↦ χ (h y)) x =
      deriv χ (h x) • mvfderiv (𝓡 (n + 1)) h x :=
    mvfderiv_scalar_comp hhd (hχ _)
  have hq : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) (fun y ↦ A + h y - p y) x :=
    (mdifferentiableAt_const.add hhd).sub hpd
  -- The computation, for a vector `v` of the tangent space of the interior.
  suffices key : ∀ v : TangentSpace (𝓡 (n + 1)) x, mvfderiv (𝓡 (n + 1)) h x v = 1 →
      0 < mvfderiv (𝓡 (n + 1)) p x v →
        0 < mvfderiv (𝓡 (n + 1)) (fun y ↦ p y + χ (h y) * (A + h y - p y)) x v from
    key _ hdh hdp
  intro v hdh hdp
  rw [mvfderiv_fun_add (g' := fun y ↦ χ (h y) * (A + h y - p y)) hpd (hud.mul hq),
    mvfderiv_fun_mul hud hq,
    mvfderiv_fun_sub (g := fun y ↦ A + h y) (mdifferentiableAt_const.add hhd) hpd,
    mvfderiv_const_add, hdu]
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, hdh]
  -- `df(v) = (1 - u) dφ(v) + u + χ'(H) (A + H - φ)`, with `u = χ (H x)`.
  rcases (hχ0 (h x)).eq_or_lt with hu | hu
  · rw [← hu]
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 (hχ1 (h x))) hdp.le]

/-- **A Weinstein domain from a height near the boundary.** Let `(W, σ, Y)` be a compact
Liouville domain whose interior is Hausdorff, `T > 0`, and `H : W → ℝ` smooth, equal to `T` on
`∂W`, less than `T` on the interior, with `dH(Y) = 1` wherever `H ≥ 0`. Let `φ : W → ℝ` be
generalized Morse on the interior, with `Y` gradient-like for it there. Then there are `f` and
`c` such that `(W, σ, Y, f)` is a Weinstein domain with top level `c`, and `f = φ` on `{H < a}`
for some `a > 0`. -/
theorem exists_isWeinsteinDomain_of_height [CompactSpace W]
    [T2Space ((𝓡∂ (n + 1)).interior W)] (hσ : IsStrongFilling σ univ Y) {T : ℝ} (hT : 0 < T)
    {H : W → ℝ} (hH : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ H)
    (hHb : ∀ x ∈ (𝓡∂ (n + 1)).boundary W, H x = T)
    (hHi : ∀ x ∈ (𝓡∂ (n + 1)).interior W, H x < T)
    (hHY : ∀ x, 0 ≤ H x → mvfderiv (𝓡∂ (n + 1)) H x (Y x) = 1) {φ : W → ℝ}
    (hφ : IsGeneralizedMorse (EuclideanSpace ℝ (Fin (n + 1)))
      fun x : (𝓡∂ (n + 1)).interior W ↦ φ x)
    (hφY : IsGradientLike (fun x : (𝓡∂ (n + 1)).interior W ↦ φ x)
      fun x ↦ (Y x : EuclideanSpace ℝ (Fin (n + 1)))) :
    ∃ f : W → ℝ, ∃ c : ℝ, IsWeinsteinDomain σ Y f c ∧ ∃ a > 0, ∀ x, H x < a → f x = φ x := by
  have hS := ((𝓡∂ (n + 1)).isOpen_interior (M := W) one_ne_zero).isOpenEmbedding_subtypeVal
  have hbdry {x : W} (hx : x ∉ (𝓡∂ (n + 1)).interior W) : x ∈ (𝓡∂ (n + 1)).boundary W := by
    rwa [← mem_compl_iff, ModelWithCorners.compl_interior] at hx
  -- The cutoff `χ`, `0` on `(-∞, w]` and `1` on `[2w, ∞)`.
  set w := T / 3 with hw_def
  have hwT : 2 * w < T := by rw [hw_def]; linarith
  have hw : 0 < w := by positivity
  set χ : ℝ → ℝ := linearCutoff (.id ℝ ℝ) w⁻¹ w
  have hχs : ContDiff ℝ ∞ χ := contDiff_linearCutoff _ _ _
  have hχ0 {t : ℝ} (ht : t ≤ w) : χ t = 0 := linearCutoff_eq_zero_of_le (inv_nonneg.2 hw.le) ht
  have hχ1 {t : ℝ} (ht : 2 * w ≤ t) : χ t = 1 :=
    linearCutoff_inv_eq_one_of_add_le hw (by simp; linarith)
  have hχm : Monotone χ := monotone_linearCutoff_id (inv_nonneg.2 hw.le) w
  have hχnn (t : ℝ) : 0 ≤ χ t := linearCutoff_nonneg _ _ _ _
  have hχle (t : ℝ) : χ t ≤ 1 := linearCutoff_le_one _ _ _ _
  have hχ'nn (t : ℝ) : 0 ≤ deriv χ t := hχm.deriv_nonneg
  have hχ'0 {t : ℝ} (ht : 2 * w < t) : deriv χ t = 0 := by
    have : χ =ᶠ[𝓝 t] fun _ ↦ 1 :=
      eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ hχ1 (le_of_lt hu)
    rw [this.deriv_eq, deriv_const]
  -- The restrictions to the interior.
  set p : (𝓡∂ (n + 1)).interior W → ℝ := fun x ↦ φ x
  set h : (𝓡∂ (n + 1)).interior W → ℝ := fun x ↦ H x
  have hps : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ p := hφ.contMDiff
  have hhs : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ h :=
    hH.comp (𝓡∂ (n + 1)).contMDiff_subtypeVal_interior
  -- The set `{H ≤ 2w}` is compact and lies in the interior, so `φ` is bounded above on it.
  have hKi : {x | H x ≤ 2 * w} ⊆ (𝓡∂ (n + 1)).interior W := fun x hx ↦ by
    by_contra hxi
    have := hHb x (hbdry hxi)
    linarith [show H x ≤ 2 * w from hx]
  have hK : IsCompact (Subtype.val ⁻¹' {x | H x ≤ 2 * w} : Set ((𝓡∂ (n + 1)).interior W)) :=
    (hS.isCompact_preimage_iff (by simpa using hKi)).2
      (isClosed_le hH.continuous continuous_const).isCompact
  obtain ⟨A, hA⟩ := hK.bddAbove_image hps.continuous.continuousOn
  have hpA {x : (𝓡∂ (n + 1)).interior W} (hx : H x ≤ 2 * w) : p x ≤ A := hA ⟨x, hx, rfl⟩
  -- The function.
  set f : W → ℝ := fun x ↦ φ x + χ (H x) * (A + H x - φ x) with hf_def
  have hf1 {x : W} (hx : 2 * w ≤ H x) : f x = A + H x := by
    simp only [hf_def, hχ1 hx]
    ring
  have hf0 {x : W} (hx : H x ≤ w) : f x = φ x := by
    simp only [hf_def, hχ0 hx]
    ring
  set F : (𝓡∂ (n + 1)).interior W → ℝ := fun x ↦ f x
  have hFs : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ F :=
    hps.add ((hχs.comp_contMDiff hhs).mul ((contMDiff_const.add hhs).sub hps))
  -- The field on the interior is continuous.
  have hYc : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent 0
      (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 (n + 1)) ((𝓡∂ (n + 1)).interior W))) := by
    have := ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff_mpullback
      hσ.isOutwardPointingField.contMDiff (m := ∞) (by simp)
    refine (this.of_le (by simp)).congr fun y ↦ ?_
    have e : VectorField.mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val Y y = Y y := by
      have := ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞) y)
        |>.mfderiv_apply_mpullback
          (by simp) Y
      rw [ModelWithCorners.mfderiv_subtypeVal_interior] at this
      -- By `ContinuousLinearMap.id_apply`, which `rw` cannot use here: the two sides live in the
      -- tangent spaces of the interior and of `W`, both `ℝⁿ⁺¹`.
      exact this
    rw [e]
  -- Where `H ≥ w`, the field increases `f`.
  have hdF {x : (𝓡∂ (n + 1)).interior W} (hx : w ≤ H x) :
      0 < mvfderiv (𝓡 (n + 1)) F x (Y x) := by
    refine mvfderiv_add_mul_apply_pos hH hHY hps hφY (hχs.differentiable (by simp)) hχnn hχle
      (by linarith) ?_
    rcases le_or_gt (H x) (2 * w) with hx2 | hx2
    · have : φ x ≤ A := hpA hx2
      exact mul_nonneg (hχ'nn _) (by linarith)
    · rw [hχ'0 hx2, zero_mul]
  -- Near `∂W`, `f = A + H`.
  have hfb {x : W} (hx : x ∈ (𝓡∂ (n + 1)).boundary W) : f =ᶠ[𝓝 x] fun y ↦ A + H y := by
    have : 2 * w < H x := by rw [hHb x hx]; linarith
    exact (hH.continuous.continuousAt.eventually (lt_mem_nhds this)).mono fun y hy ↦ hf1 hy.le
  -- Near a point where `H < w`, `f = φ`.
  have hFp {x : (𝓡∂ (n + 1)).interior W} (hx : H x < w) : F =ᶠ[𝓝 x] p :=
    (hhs.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy ↦ hf0 hy.le
  -- `f` is smooth: on the interior it is `F`, and near `∂W` it is `A + H`.
  have hfs : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f := by
    intro x
    by_cases hx : x ∈ (𝓡∂ (n + 1)).interior W
    · exact (((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞) ⟨x, hx⟩)
        |>.contMDiffAt_comp_iff le_rfl).1 (hFs ⟨x, hx⟩)
    · exact (contMDiffAt_const.add (hH x)).congr_of_eventuallyEq (hfb (hbdry hx))
  -- The interior is σ-compact: it is the union of the compact sets `{H ≤ T - 1 / (k + 1)}`.
  have : SigmaCompactSpace ((𝓡∂ (n + 1)).interior W) := by
    refine ⟨⟨fun k : ℕ ↦ Subtype.val ⁻¹' {x | H x ≤ T - 1 / ((k : ℝ) + 1)}, fun k ↦ ?_, ?_⟩⟩
    · refine (hS.isCompact_preimage_iff ?_).2
        (isClosed_le hH.continuous continuous_const).isCompact
      rw [Subtype.range_coe]
      intro x hx
      by_contra hxi
      have : H x ≤ T - 1 / ((k : ℝ) + 1) := hx
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith [hHb x (hbdry hxi)]
    · refine iUnion_eq_univ_iff.2 fun x ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (hHi x x.property))
      exact ⟨k, show H x ≤ T - 1 / ((k : ℝ) + 1) by linarith⟩
  refine ⟨f, A + T, ⟨hσ, hfs, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩, w, hw,
    fun x hx ↦ hf0 hx.le⟩
  · rw [hf1 (by rw [hHb x hx]; linarith), hHb x hx]
  · -- On the interior, `f ≤ A + (χ ∘ H) H < A + T`.
    have hHx := hHi x hx
    rcases le_or_gt (H x) (2 * w) with h2 | h2
    · have hpx : φ x ≤ A := hpA (x := ⟨x, hx⟩) h2
      rcases le_or_gt (H x) w with h1 | h1
      · rw [hf0 h1]
        linarith
      · have hu := hχle (H x)
        have : f x = φ x + χ (H x) * (A + H x - φ x) := rfl
        nlinarith [mul_le_mul_of_nonneg_left hpx (sub_nonneg.2 hu),
          mul_le_of_le_one_left (hw.trans h1).le hu]
    · rw [hf1 h2.le]
      linarith
  · rw [(hfb hx).mvfderiv_eq, mvfderiv_const_add, hHY x (by rw [hHb x hx]; linarith)]
    exact one_pos
  · refine hφ.of_forall_eventuallyEq (s := {x | w ≤ H x}) hFs
      (fun x hx _ ↦ hFp (not_le.1 hx)) fun x hx hc ↦ ?_
    have := hdF (x := x) hx
    rw [mem_criticalPoints.1 hc] at this
    exact this.false.elim
  · refine isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_
    rcases lt_or_ge (H x) w with hx | hx
    · exact (hφY.isGradientLikeAt x).congr_of_eventuallyEq (hFp hx)
    · exact isGradientLikeAt_of_mvfderiv_apply_pos ((hFs x).of_le (by simp)) (hYc x) (hdF hx)

end IsStrongFilling

end SymplecticGeometry

end
