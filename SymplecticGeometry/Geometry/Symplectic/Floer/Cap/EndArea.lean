/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Topology.Compactness.Compact

/-!
# Tubes around the asymptotic loop of a cylinder, and the clamped logit time

This file is a part of Tau Ceti's file `TauCeti/Geometry/Symplectic/Floer/Cap/EndArea.lean`, at
the commit `9417c6f053b8881b189573ee368b2d9a9610d05a`, where these declarations are `private`.
It holds two pieces of the proof of
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`
there. The first is the reparametrization of time for a cylinder cut off at two heights `c < a`:

* `TauCeti.Floer.logitClamp`: the self-map of `[0, 1]` that clamps `r` to
  `[sigmoid c, sigmoid a]`, takes the logit `log (r / (1 - r))` and moves `[c, a]` affinely
  onto `[0, 1]`;
* `TauCeti.Floer.continuous_logitClamp`, `TauCeti.Floer.logitClamp_zero`,
  `TauCeti.Floer.logitClamp_one`: it is continuous and fixes `0` and `1`;
* `TauCeti.Floer.add_mul_logitClamp`: at `r ∈ (0, 1)`, its affine image in `[c, a]` is the logit
  of `r` clamped to `[c, a]`.

The second is the tube around the asymptotic loop of a cylinder that the proof deforms the tail
of the cylinder in:

* `TauCeti.Floer.IsTube`: the data of a tube, by a map `Φ` into a normed space and a retraction
  `R`, in which the loops of a cylinder lie below a height;
* `TauCeti.Floer.IsTube.pos`: the radius of a tube is positive;
* `TauCeti.Floer.IsTube.dist_lineMap_lt`, `TauCeti.Floer.IsTube.lineMap_mem`: the segments from
  the loops of the cylinder to the asymptotic loop stay in the tube;
* `TauCeti.Floer.IsTube.contMDiff_comp_lineMap`: the straight cylinder of a tube is smooth;
* `TauCeti.Floer.exists_isTube`: a cylinder whose loops converge to a smooth loop lies in a tube
  below some height.

The changes from Tau Ceti's file: these declarations are made public, the rest of the file is
left out, the imports and the `open` lines keep only what these declarations need, and this module
docstring replaces Tau Ceti's. The code and the docstrings of the declarations are Tau Ceti's.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1, on capped orbits and the energy of Floer
  solutions in terms of their capped actions.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §1.4, on the action of the asymptotic orbits of a Floer cylinder.
-/

public section

noncomputable section

open Filter Function Set Metric Real
open scoped Manifold Topology

namespace TauCeti.Floer

/-! ### The time reparametrization of a cylinder cut off at two heights -/

section Reparam

open scoped unitInterval

/-- For heights `c < a`, the clamp of the logit coordinate of `r ∈ [0, 1]` to `[c, a]`, rescaled
affinely to `[0, 1]`. A cylinder constant below `c` and above `a`, read in the logit coordinate,
is the same cylinder on `[c, a]` read in this time. -/
def logitClamp {c a : ℝ} (hca : c < a) (r : I) : I :=
  ⟨(Real.log (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r /
      (1 - projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r)) - c) / (a - c), by
    have hp := (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r).property
    have h₀ : 0 < (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r : ℝ) :=
      (sigmoid_pos c).trans_le hp.1
    have h₁ : (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r : ℝ) < 1 :=
      hp.2.trans_lt (sigmoid_lt_one a)
    have hc : c ≤ Real.log (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r /
        (1 - projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r)) := by
      rw [← sigmoid_le_iff, sigmoid_log_div_one_sub h₀ h₁]
      exact hp.1
    have ha := (log_div_one_sub_le_iff h₀ h₁).2 hp.2
    exact ⟨div_nonneg (sub_nonneg.2 hc) (sub_pos.2 hca).le,
      (div_le_one (sub_pos.2 hca)).2 (by linarith)⟩⟩

theorem continuous_logitClamp {c a : ℝ} (hca : c < a) : Continuous (logitClamp hca) := by
  have hp (r : I) : (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r : ℝ) ∈
      Ioo (0 : ℝ) 1 :=
    ⟨(sigmoid_pos c).trans_le (projIcc (sigmoid c) (sigmoid a) _ (r : ℝ)).property.1,
      (projIcc (sigmoid c) (sigmoid a) _ (r : ℝ)).property.2.trans_lt (sigmoid_lt_one a)⟩
  refine Continuous.subtype_mk (Continuous.div_const (Continuous.sub ?_ continuous_const) _) _
  exact continuousOn_log_div_one_sub.comp_continuous
    (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_subtypeVal)) hp

/-- At a time `r ∈ (0, 1)`, the affine image of `logitClamp` in `[c, a]` is the clamp of the logit
coordinate of `r` to `[c, a]`. -/
theorem add_mul_logitClamp {c a : ℝ} (hca : c < a) {r : I} (h₀ : 0 < (r : ℝ))
    (h₁ : (r : ℝ) < 1) :
    c + (a - c) * (logitClamp hca r : ℝ) = max c (min (Real.log (r / (1 - r))) a) := by
  have hac : a - c ≠ 0 := (sub_pos.2 hca).ne'
  simp only [logitClamp]
  rw [mul_div_cancel₀ _ hac, add_sub_cancel]
  rcases le_total (r : ℝ) (sigmoid c) with hr | hr
  · rw [projIcc_of_le_left _ hr, log_sigmoid_div_one_sub,
      max_eq_left (min_le_left _ _ |>.trans ((log_div_one_sub_le_iff h₀ h₁).2 hr))]
  rcases le_total (r : ℝ) (sigmoid a) with hr' | hr'
  · rw [projIcc_of_mem _ ⟨hr, hr'⟩, min_eq_left ((log_div_one_sub_le_iff h₀ h₁).2 hr'),
      max_eq_right]
    rw [← sigmoid_le_iff, sigmoid_log_div_one_sub h₀ h₁]
    exact hr
  · have ha : a ≤ Real.log (r / (1 - r)) := by
      rw [← sigmoid_le_iff, sigmoid_log_div_one_sub h₀ h₁]
      exact hr'
    rw [projIcc_of_right_le _ hr', log_sigmoid_div_one_sub, min_eq_right ha, max_eq_right hca.le]

theorem logitClamp_zero {c a : ℝ} (hca : c < a) : logitClamp hca 0 = 0 := by
  ext
  simp [logitClamp, projIcc_of_le_left _ (sigmoid_pos c).le]

theorem logitClamp_one {c a : ℝ} (hca : c < a) : logitClamp hca 1 = 1 := by
  ext
  simp [logitClamp, projIcc_of_right_le _ (sigmoid_lt_one a).le, div_self (sub_pos.2 hca).ne']

end Reparam

/-! ### Deforming the tail inside a tube -/

section Tube

open scoped unitInterval

variable {M : Type*} [TopologicalSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The data of a tube around the asymptotic loop `g` of a cylinder `w`, below the height `b`: a
map `Φ` into a normed space with a continuous retraction `R`, defined on an open set `V`, onto an
open set `U` of the manifold, such that the `δ`-neighbourhoods of the points `Φ (g t)` lie in `V`,
and the loops of `w` below the height `b` lie in `U` and are `δ`-close to `g` after `Φ`. -/
structure IsTube (Φ : M → E') (R : E' → M) (V : Set E') (U : Set M) (w : ℝ × ℝ → M)
    (g : ℝ → M) (b δ : ℝ) : Prop where
  continuous : Continuous Φ
  isOpen : IsOpen V
  continuousOn : ContinuousOn R V
  apply_apply : ∀ y ∈ U, R (Φ y) = y
  mem : ∀ t, g t ∈ U
  mem_of_dist_lt : ∀ t y, dist y (Φ (g t)) < δ → y ∈ V
  close : ∀ s ≤ b, ∀ t, w (s, t) ∈ U ∧ dist (Φ (w (s, t))) (Φ (g t)) < δ

variable {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M} {g : ℝ → M}
  {b δ : ℝ}

/-- The points of the segments from `Φ (w (b', t))` to `Φ (g t)`, at a height `b' ≤ b` of a tube,
are `δ`-close to `Φ (g t)`. -/
theorem IsTube.dist_lineMap_lt (h : IsTube Φ R V U w g b δ) {b' : ℝ} (hb' : b' ≤ b)
    (t : ℝ) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    dist (AffineMap.lineMap (Φ (w (b', t))) (Φ (g t)) c) (Φ (g t)) < δ := by
  rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans_lt (h.close b' hb' t).2

/-- The points of the segments from `Φ (w (b', t))` to `Φ (g t)`, at a height `b' ≤ b` of a tube,
lie in `V`. -/
theorem IsTube.lineMap_mem (h : IsTube Φ R V U w g b δ) {b' : ℝ} (hb' : b' ≤ b) (t : ℝ)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    AffineMap.lineMap (Φ (w (b', t))) (Φ (g t)) c ∈ V :=
  h.mem_of_dist_lt t _ (h.dist_lineMap_lt hb' t hc₀ hc₁)

end Tube

section Manifold

open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M} {g : ℝ → M} {b δ : ℝ}

/-- The straight cylinder `(s, t) ↦ R (Φ (w (b', t)) + p(s) (Φ (g t) - Φ (w (b', t))))` of a tube,
at a height `b' ≤ b`, is smooth. -/
theorem IsTube.contMDiff_comp_lineMap (h : IsTube Φ R V U w g b δ)
    (hΦ : ContMDiff I 𝓘(ℝ, E') ∞ Φ) (hR : ContMDiffOn 𝓘(ℝ, E') I ∞ R V)
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hg : ContMDiff 𝓘(ℝ) I ∞ g) {b' : ℝ} (hb' : b' ≤ b) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun z : ℝ × ℝ ↦
      R (AffineMap.lineMap (Φ (w (b', z.2))) (Φ (g z.2)) (smoothTransition z.1)) :=
  hR.comp_contMDiff (((hΦ.comp hw).comp (contDiff_const.prodMk contDiff_snd).contMDiff).lineMap
    ((hΦ.comp hg).comp contDiff_snd.contMDiff)
      (smoothTransition.contDiff.comp contDiff_fst).contMDiff)
    fun z ↦ h.lineMap_mem hb' z.2 (smoothTransition.nonneg z.1) (smoothTransition.le_one z.1)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **A tube around the asymptotic loop.** If the loops of a cylinder `w` converge to a smooth
loop `g` as `s → -∞`, then for some smooth map `Φ` into a Euclidean space, smooth retraction `R`
and `δ > 0`, the cylinder lies in a tube around `g` below some height `b₀`, and so below every
height `b ≤ b₀`. -/
theorem exists_isTube (hg : ContMDiff 𝓘(ℝ) I ∞ g) (hgp : Periodic g 1)
    (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z)
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto w (atBot ×ˢ 𝓝 t) (𝓝 (g t))) :
    ∃ (n : ℕ) (Φ : M → EuclideanSpace ℝ (Fin n)) (R : EuclideanSpace ℝ (Fin n) → M)
      (V : Set (EuclideanSpace ℝ (Fin n))) (U : Set M) (δ : ℝ),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ R V ∧
        ∃ b₀, ∀ b ≤ b₀, IsTube Φ R V U w g b δ := by
  have hKc : IsCompact (g '' Icc 0 1) := isCompact_Icc.image hg.continuous
  have hgK (t : ℝ) : g t ∈ g '' Icc 0 1 := ⟨_, unitInterval.fract_mem t, hgp.apply_fract t⟩
  obtain ⟨U, hUo, hKU, n, Φ, hΦ, V, hVo, hΦV, R, hR, -, hRΦ⟩ :=
    hKc.exists_euclidean_retraction (I := I) ⟨_, hgK 0⟩
  obtain ⟨δ, hδ, hδV⟩ := (hKc.image hΦ.continuous).exists_thickening_subset_open hVo
    ((image_mono hKU).trans hΦV)
  -- Below some height, the loops of `w` lie in `U` and are `δ`-close to `g` after `Φ`.
  have hU := isCompact_Icc.eventually_forall_mem_of_tendsto_prod_nhds (f := fun s t ↦ w (s, t))
    hUo h₀ fun t _ ↦ hKU (hgK t)
  have hclose := isCompact_Icc.eventually_forall_mem_of_tendsto_prod_nhds
    (f := fun s t ↦ (Φ (w (s, t)), Φ (g t))) (g := fun t ↦ (Φ (g t), Φ (g t)))
    (t := {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | dist q.1 q.2 < δ})
    (isOpen_lt continuous_dist continuous_const)
    (fun t ht ↦ ((hΦ.continuous.tendsto _).comp (h₀ t ht)).prodMk_nhds
      (((hΦ.continuous.comp hg.continuous).tendsto t).comp tendsto_snd)) fun t _ ↦ by simpa
  obtain ⟨b₀, hb₀⟩ := eventually_atBot.1 (hU.and hclose)
  refine ⟨n, Φ, R, V, U, δ, hΦ, hR, b₀, fun b hb ↦ ⟨hΦ.continuous, hVo, hR.continuousOn,
    hRΦ, fun t ↦ hKU (hgK t), fun t y hy ↦ hδV (ball_subset_thickening
      (mem_image_of_mem Φ (hgK t)) δ hy), fun s hs t ↦ ?_⟩⟩
  have hper : Periodic (fun t ↦ w (s, t)) 1 := fun t ↦ hwp (s, t)
  obtain ⟨h₁, h₂⟩ := hb₀ s (hs.trans hb)
  rw [← hper.apply_fract t, ← hgp.apply_fract t]
  exact ⟨h₁ _ (unitInterval.fract_mem t), h₂ _ (unitInterval.fract_mem t)⟩

end Manifold

/-! ### Lifting caps along the deformed tail -/

section Deformation

variable {M : Type*} [TopologicalSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M} {g : ℝ → M} {b δ a : ℝ}

omit [NormedSpace ℝ E'] in
/-- The radius of a tube is positive. -/
theorem IsTube.pos (h : IsTube Φ R V U w g b δ) : 0 < δ :=
  dist_nonneg.trans_lt (h.close b le_rfl 0).2

end Deformation

end TauCeti.Floer
