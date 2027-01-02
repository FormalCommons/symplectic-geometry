/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Completion
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.BandCrossing
import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
import SymplecticGeometry.Topology.Maps.Proper
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Topology.Compactness.Compact

/-!
# The completion of a Weinstein domain

Let `(W, σ, Y, f)` be a compact Weinstein domain with top level `c`
(`SymplecticGeometry.IsWeinsteinDomain`), and `Ŵ` the completion of its Liouville domain
(`SymplecticGeometry.IsStrongFilling.Completion`), whose end `[0, ∞) × ∂W` is parametrized by the
Liouville time `s`. Following McDuff–Salamon (Remark 7.4.6), this file builds a smooth function
`F : Ŵ → ℝ` that is `f` on `W` away from a thin collar of `∂W`, is `c + ε (eˢ − 1)` on the end,
increases strictly along the Liouville field `Ŷ` of the completion on a collar of `∂W` and on the
end, and is proper and bounded below. With the form `completionForm` and the field
`completionField` of the completion, `F` makes `Ŵ` a Weinstein manifold.

## Main results

* `SymplecticGeometry.IsWeinsteinDomain.exists_completion_function`: such an `F` exists.
* `SymplecticGeometry.IsWeinsteinDomain.isWeinsteinStructure_completion`: a smooth function on
  the completion that is proper, bounded below, `f` on `W` off a thin collar of `∂W`, and
  increasing along `Ŷ` on that collar and the end makes, with `completionForm` and
  `completionField`, a Weinstein structure.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isWeinsteinStructure_completion`: such an `F`
  exists, and it is `c + ε (eˢ − 1)` on the end.
* `SymplecticGeometry.IsWeinsteinDomain.criticalPoints_completion_subset_preimage_Iio`: a
  function on the completion that is `f` off a thin collar of `∂W` and increasing along `Ŷ` on
  that collar and the end is below the top level `c` at each of its critical points.
* `SymplecticGeometry.IsWeinsteinDomain.criticalPoints_completion_eq_image`,
  `SymplecticGeometry.IsWeinsteinDomain.isManifoldNondegenerateCriticalPoint_completion_iff`,
  `SymplecticGeometry.IsWeinsteinDomain.manifoldMorseIndex_completion`: for such a function, the
  critical points are the images of those of `f` on the interior of `W`, with the same
  nondegeneracy and Morse indices, and
  `SymplecticGeometry.IsWeinsteinDomain.finite_criticalPoints_completion`: there are finitely
  many of them.
* `SymplecticGeometry.IsWeinsteinDomain.isMorse_completion`,
  `SymplecticGeometry.IsWeinsteinDomain.isRegularValue_completion`: such a function, if smooth, is
  Morse when `f` is Morse on the interior of `W`, and `c` is a regular value of it.
* `SymplecticGeometry.IsWeinsteinDomain.preimage_Iic_completion_eq_range`,
  `SymplecticGeometry.IsWeinsteinDomain.preimage_singleton_completion_eq_image_boundary`: for
  a function on the completion that is `f` off a thin collar of `∂W`, increasing along `Ŷ` on
  that collar and the end, and `c + ε (eˢ − 1)` on the end, with `ε > 0`, `{F ≤ c}` is `W` and
  `{F = c}` is `∂W`.

## Implementation notes

The derivative `df(Y)` is continuous (`ContMDiff.mvfderiv`) and positive
on the compact boundary, so it is greater than some `a > 0` on the image of `[-2δ, 0] × ∂W`
under the collar map `Φ`, for a small `δ`: the inclusion of the compact `W` in its completion is
a closed embedding, and Tau Ceti's tube lemma `TauCeti.isOpen_forall_prodMk_mem` applies
to the end map. Along the lines of `Φ`, which are integral curves of `Y`, `g (s, x) = f (Φ (s, x))`
then has `∂_s g > a`, so the growth bound `IsMIntegralCurveOn.apply_le_add_mul`, applied to `-f`,
gives `g (s, x) ≤ c + a s ≤ c + ε (eˢ − 1)` for `0 < ε ≤ a`. With Tau Ceti's smooth
nondecreasing cutoff `ρ = TauCeti.linearCutoff (.id ℝ ℝ) (2 / δ) (-δ)`, `0` for `s ≤ -δ` and
`1` for `s ≥ -δ / 2`, the function `(1 − ρ) g + ρ (c + ε (eˢ − 1))` on the end, and `f`
elsewhere, is the required `F`. Its smoothness and its derivative along `Ŷ` are read on the two
pieces of the completion: on the end through
`IsStrongFilling.contMDiffAt_completionEnd_iff_of_eventuallyEq` and
`IsStrongFilling.mvfderiv_completionField_completionEnd_of_eventuallyEq`, as for the function
cutting out `W` in `SymplecticGeometry.Geometry.Symplectic.Liouville.Domain`, and on `W` through
the local diffeomorphism `IsStrongFilling.isLocalDiffeomorphAt_toCompletion`.

For the Weinstein structure, the form, the field and its completeness come from
`Liouville/Completion.lean` and `Liouville/Domain.lean`. A critical point of `F` lies off the
end `(-2δ, ∞) × ∂W`, where `dF(Ŷ) > 0`, so it is an interior point of `W` near which `F` is
`f`, read through the local diffeomorphism from the interior of `W` (Tau Ceti's charted
interior) to `Ŵ`. There `F` is generalized Morse by
`SymplecticGeometry.isGeneralizedMorse_of_forall_exists_comp_eventuallyEq`. The gradient-like
condition is local (`isGradientLike_of_forall_isGradientLikeAt`, on `Ŵ`, which is σ-compact as the
domain of the proper map `F`): near the end it holds for any metric since `dF(Ŷ) > 0`
(`isGradientLikeAt_of_mvfderiv_apply_pos`), and near the other points it is carried
from the interior of `W` (`IsGradientLike.isGradientLikeAt_of_isLocalDiffeomorphAt`).

For such an `F`, `dF(Ŷ) > 0` on `(-2δ, ∞) × ∂W` makes `F` increase strictly along the lines of
the end (`IsMIntegralCurveOn.strictMonoOn_comp`) up to the value `c`
on `∂W`, so `F < c` at the interior points of `W`, and `F > c` on the rest of the end.

The same two facts give the critical points of `F` and their Hessians. Off the end
`(-2δ, ∞) × ∂W`, `F` read on the interior of `W` is `f` near the point, and the inclusion of the
interior in `Ŵ` is a local diffeomorphism, which preserves critical points, their nondegeneracy
and their Morse indices (Tau Ceti's `IsLocalDiffeomorphAt.mem_criticalPoints_comp_iff`,
`IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp_iff` and
`IsLocalDiffeomorphAt.manifoldMorseIndex_comp`). On the end neither `F` nor `f` has a critical
point: `dF(Ŷ) > 0` there, so `Ŷ` does not vanish, nor does `Y`, which the differential of the
inclusion sends to `Ŷ`, and a gradient-like field vanishes exactly at the critical points.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Remark 7.4.6
-/

public section

open Bundle Set Function TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
  {f : W → ℝ} {c : ℝ}

namespace IsWeinsteinDomain

section

variable [CompactSpace ((𝓡∂ (n + 1)).boundary W)]

/-! ### The function on the end -/

variable (h : IsStrongFilling σ univ Y)

/-- The function on the end: `f ∘ Φ` joined to `c + ε (eˢ − 1)` by the cutoff. Its values for
`s ≤ -ε₀`, outside the collar, are junk. -/
private noncomputable def endFunction (f : W → ℝ) (c ε δ : ℝ)
    (q : ℝ × (𝓡∂ (n + 1)).boundary W) : ℝ :=
  (1 - TauCeti.linearCutoff (.id ℝ ℝ) (2 / δ) (-δ) q.1) * f (h.collarFlow q) +
    TauCeti.linearCutoff (.id ℝ ℝ) (2 / δ) (-δ) q.1 * (c + ε * (Real.exp q.1 - 1))

open scoped Classical in
/-- The function on the completion: `endFunction` on the image of `(-2δ, ∞) × ∂W`, and `f`
elsewhere. -/
private noncomputable def completionFunction (f : W → ℝ) (c ε δ : ℝ) (z : h.Completion) : ℝ :=
  if hz : ∃ q ∈ Ioi (-(2 * δ)) ×ˢ univ, h.completionEnd q = z then
    endFunction h f c ε δ hz.choose
  else if hz' : ∃ p, h.toCompletion p = z then f hz'.choose else 0

variable {h} {ε δ : ℝ}

private theorem endFunction_of_ge (hδ : 0 < δ) {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : -δ / 2 ≤ q.1) : endFunction h f c ε δ q = c + ε * (Real.exp q.1 - 1) := by
  rw [endFunction, ← inv_div δ 2, TauCeti.linearCutoff_inv_eq_one_of_add_le (by positivity)
    (by linarith : -δ + δ / 2 ≤ q.1)]
  ring

private theorem completionFunction_completionEnd (hδ : 2 * δ < h.collarWidth)
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : q ∈ Ioi (-(2 * δ)) ×ˢ univ) :
    completionFunction h f c ε δ (h.completionEnd q) = endFunction h f c ε δ q := by
  have hz : ∃ q' ∈ Ioi (-(2 * δ)) ×ˢ univ, h.completionEnd q' = h.completionEnd q := ⟨q, hq, rfl⟩
  have hsub : Ioi (-(2 * δ)) ×ˢ (univ : Set ((𝓡∂ (n + 1)).boundary W)) ⊆
      Ioi (-h.collarWidth) ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl
  simp only [completionFunction, dite_eq_left hz]
  rw [h.injOn_completionEnd (hsub hz.choose_spec.1) (hsub hq) hz.choose_spec.2]

private theorem completionFunction_comp_completionEnd_eventuallyEq (hδ : 2 * δ < h.collarWidth)
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : q ∈ Ioi (-(2 * δ)) ×ˢ univ) :
    completionFunction h f c ε δ ∘ h.completionEnd =ᶠ[𝓝 q] endFunction h f c ε δ :=
  Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq) fun _ hr ↦
    completionFunction_completionEnd hδ hr

private theorem completionFunction_toCompletion_of_not {p : W}
    (hz : ¬∃ q ∈ Ioi (-(2 * δ)) ×ˢ univ, h.completionEnd q = h.toCompletion p) :
    completionFunction h f c ε δ (h.toCompletion p) = f p := by
  have hz' : ∃ p', h.toCompletion p' = h.toCompletion p := ⟨p, rfl⟩
  simp only [completionFunction, dite_eq_right hz, dite_eq_left hz']
  rw [h.injective_toCompletion hz'.choose_spec]

/-- Away from the image of `(-δ, 0] × ∂W` under `Φ`, the function is `f` on `W`. -/
private theorem completionFunction_toCompletion (hδ0 : 0 < δ) (hδ : 2 * δ < h.collarWidth)
    {p : W} (hp : p ∉ h.collarFlow '' (Ioc (-δ) 0 ×ˢ univ)) :
    completionFunction h f c ε δ (h.toCompletion p) = f p := by
  by_cases hz : ∃ q ∈ Ioi (-(2 * δ)) ×ˢ univ, h.completionEnd q = h.toCompletion p
  · obtain ⟨q, hq, hqp⟩ := hz
    obtain ⟨hq0, hpΦ⟩ := (h.completionEnd_eq_toCompletion_iff
      (by linarith [show -(2 * δ) < q.1 from hq.1])).1 hqp
    have hqδ : q.1 ≤ -δ := le_of_not_gt fun hqδ ↦ hp ⟨q, ⟨⟨hqδ, hq0⟩, trivial⟩, hpΦ.symm⟩
    rw [← hqp, completionFunction_completionEnd hδ hq, endFunction,
      TauCeti.linearCutoff_eq_zero_of_le (by positivity) hqδ, ← hpΦ]
    ring
  · exact completionFunction_toCompletion_of_not hz

/-! ### The derivative of `f` along the collar -/

/-- On the thin collar, `f ∘ Φ` lies below `c + a s`. -/
private theorem comp_collarFlow_le (hW : IsWeinsteinDomain σ Y f c) {a δ : ℝ}
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    (ha : ∀ s ∈ Icc (-(2 * δ)) 0, ∀ x, a < mvfderiv (𝓡∂ (n + 1)) f
      (hW.isStrongFilling.collarFlow (s, x)) (Y (hW.isStrongFilling.collarFlow (s, x))))
    {s : ℝ} (hs : s ∈ Icc (-(2 * δ)) 0) (x : (𝓡∂ (n + 1)).boundary W) :
    f (hW.isStrongFilling.collarFlow (s, x)) ≤ c + a * s := by
  set h := hW.isStrongFilling
  have hsub : Icc s 0 ⊆ Ioc (-h.collarWidth) 0 := fun t ht ↦ ⟨by linarith [hs.1, ht.1], ht.2⟩
  -- The growth bound for `-f`, whose derivative along `Y` is below `-a`.
  have := ((h.isMIntegralCurveOn_collarFlow x).mono hsub).apply_le_add_mul (f := -f) (C := -a)
    (fun _ _ ↦ (hW.contMDiff.mdifferentiable (by simp) _).neg)
    (fun t ht ↦ by
      rw [mvfderiv_neg, neg_apply, neg_le_neg_iff]
      exact (ha t ⟨by linarith [hs.1, ht.1], ht.2.le⟩ x).le) hs.2
  rw [Pi.neg_apply, Pi.neg_apply, h.collarFlow_zero, hW.eq_of_mem_boundary x x.property] at this
  linarith

/-! ### Smoothness and the derivative of the function on the end -/

private theorem contMDiffAt_endFunction (hW : IsWeinsteinDomain σ Y f c) (hδ0 : 0 < δ)
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth) {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioi (-(2 * δ)) ×ˢ univ) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ (endFunction hW.isStrongFilling f c ε δ) q := by
  set h := hW.isStrongFilling
  have hk : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
      fun q : ℝ × (𝓡∂ (n + 1)).boundary W ↦ c + ε * (Real.exp q.1 - 1) :=
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.sub contDiff_const))).contMDiff.comp
      contMDiff_fst
  rcases lt_or_ge q.1 0 with hq0 | hq0
  · -- In the collar, the formula is smooth.
    have hO : Ioo (-h.collarWidth) 0 ×ˢ (univ : Set ((𝓡∂ (n + 1)).boundary W)) ∈ 𝓝 q :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith [show -(2 * δ) < q.1 from hq.1], hq0⟩,
        trivial⟩
    have hρ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
        fun q : ℝ × (𝓡∂ (n + 1)).boundary W ↦ TauCeti.linearCutoff (.id ℝ ℝ) (2 / δ) (-δ) q.1 :=
      (TauCeti.contDiff_linearCutoff _ _ _).contMDiff.comp contMDiff_fst
    have hg : ContMDiffOn (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ (fun q ↦ f (h.collarFlow q))
        (Ioo (-h.collarWidth) 0 ×ˢ univ) :=
      hW.contMDiff.comp_contMDiffOn h.contMDiffOn_collarFlow
    exact (((contMDiff_const.sub hρ).contMDiffAt.mul (hg.contMDiffAt hO)).add
      (hρ.contMDiffAt.mul hk.contMDiffAt))
  · -- Near the end, it is `c + ε (eˢ − 1)`.
    refine hk.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually_const_lt (show -δ / 2 < q.1 by linarith)]
      with r hr
    exact endFunction_of_ge hδ0 (le_of_lt hr)

/-- Along the end, the function on the end increases strictly on `(-2δ, ∞)`. -/
private theorem exists_hasDerivAt_endFunction (hW : IsWeinsteinDomain σ Y f c) {a : ℝ}
    (hε : 0 < ε) (hεa : ε ≤ a) (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    (ha : ∀ s ∈ Icc (-(2 * δ)) 0, ∀ x, a < mvfderiv (𝓡∂ (n + 1)) f
      (hW.isStrongFilling.collarFlow (s, x)) (Y (hW.isStrongFilling.collarFlow (s, x))))
    {s : ℝ} (hs : -(2 * δ) < s) (x : (𝓡∂ (n + 1)).boundary W) :
    ∃ d > 0, HasDerivAt (fun t ↦ endFunction hW.isStrongFilling f c ε δ (t, x)) d s := by
  set h := hW.isStrongFilling
  have hk : ∀ t, HasDerivAt (fun t ↦ c + ε * (Real.exp t - 1)) (ε * Real.exp t) t := fun t ↦ by
    simpa using (((Real.hasDerivAt_exp t).sub_const 1).const_mul ε).const_add c
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hρd : HasDerivAt (TauCeti.linearCutoff (.id ℝ ℝ) (2 / δ) (-δ))
        (deriv (TauCeti.linearCutoff (.id ℝ ℝ) (2 / δ) (-δ)) s) s :=
      ((TauCeti.contDiff_linearCutoff _ _ _).differentiable (by simp) s).hasDerivAt
    have hg := h.hasDerivAt_comp_collarFlow ⟨by linarith, hs0⟩ x
      (hW.contMDiff.mdifferentiable (by simp) _)
    have hd := ((hρd.const_sub 1).mul hg).add (hρd.mul (hk s))
    refine ⟨_, ?_, hd⟩
    have hρ1 := TauCeti.linearCutoff_le_one (.id ℝ ℝ) (2 / δ) (-δ) s
    have hρ' : 0 ≤ deriv (TauCeti.linearCutoff (.id ℝ ℝ) (2 / δ) (-δ)) s :=
      (TauCeti.monotone_linearCutoff_id (by positivity) _).deriv_nonneg
    have hD := ha s ⟨hs.le, hs0.le⟩ x
    have hgk := hW.comp_collarFlow_le hδ ha ⟨hs.le, hs0.le⟩ x
    have hexp := Real.add_one_le_exp s
    have hexp1 : Real.exp s < 1 := Real.exp_lt_one_iff.2 hs0
    have hexp0 := Real.exp_pos s
    nlinarith [mul_nonneg hρ' (show 0 ≤ c + ε * (Real.exp s - 1) - f (h.collarFlow (s, x)) by
        nlinarith), mul_nonneg (sub_nonneg.2 hρ1)
        (show 0 ≤ mvfderiv (𝓡∂ (n + 1)) f (h.collarFlow (s, x)) (Y (h.collarFlow (s, x))) -
          ε * Real.exp s by nlinarith), mul_pos hε hexp0]
  · refine ⟨_, mul_pos hε (Real.exp_pos s), (hk s).congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Ioi (-δ / 2) by simp only [mem_Ioi]; linarith)]
      with t ht
    exact endFunction_of_ge hδ0 (le_of_lt ht)

/-! ### The function on the completion -/

/-- Let `(W, σ, Y, f)` be a Weinstein domain and `F` any function on the completion. If
`dF(Ŷ) > 0` at the image of a point `p` of the interior of `W`, then `p` is not a critical point
of the restriction of `f` to the interior. -/
theorem notMem_criticalPoints_interior_of_mvfderiv_pos (hW : IsWeinsteinDomain σ Y f c)
    {F : hW.isStrongFilling.Completion → ℝ} {p : (𝓡∂ (n + 1)).interior W}
    (hpos : 0 < mvfderiv (𝓡 (n + 1)) F (hW.isStrongFilling.toCompletion p)
      (hW.isStrongFilling.completionField (hW.isStrongFilling.toCompletion p))) :
    p ∉ criticalPoints (𝓡 (n + 1)) fun x : (𝓡∂ (n + 1)).interior W ↦ f x := by
  intro hp
  have hY : Y p = 0 := hW.isGradientLike.eq_zero_iff.2 hp
  rw [← hW.isStrongFilling.mfderiv_toCompletion_apply, hY, map_zero, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **The critical points of a function on the completion lie below the top level.** Let
`(W, σ, Y, f)` be a Weinstein domain with top level `c`, `δ > 0` with `2δ` less than the width of
the collar, and `F` a function on the completion that is `f` on `W` away from the image of
`(-δ, 0] × ∂W` under the collar map, with `dF(Ŷ) > 0` on the image of `(-2δ, ∞) × ∂W` under the
end map. Then `F < c` at every critical point of `F`. -/
theorem criticalPoints_completion_subset_preimage_Iio (hW : IsWeinsteinDomain σ Y f c)
    (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z)) :
    criticalPoints (𝓡 (n + 1)) F ⊆ F ⁻¹' Iio c := fun z hz ↦ by
  obtain ⟨p, hp, rfl, heq⟩ :=
    hW.isStrongFilling.exists_eventuallyEq_of_notMem hδ0 hδ hFf
      fun hz' ↦ notMem_criticalPoints_of_mvfderiv_apply_pos (hFpos z hz') hz
  rw [mem_preimage, ← comp_apply (f := F), heq.eq_of_nhds]
  exact hW.lt_of_mem_interior p hp

/-- **The critical points of a function on the completion.** Let `(W, σ, Y, f)` be a Weinstein
domain, `δ > 0` with `2δ` less than the width of the collar, and `F` a function on the completion
that is `f` on `W` away from the image of `(-δ, 0] × ∂W` under the collar map, with `dF(Ŷ) > 0` on
the image of `(-2δ, ∞) × ∂W` under the end map. Then the critical points of `F` are the images of
the critical points of `f` on the interior of `W`. -/
theorem criticalPoints_completion_eq_image (hW : IsWeinsteinDomain σ Y f c)
    (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z)) :
    criticalPoints (𝓡 (n + 1)) F =
      (fun p : (𝓡∂ (n + 1)).interior W ↦ hW.isStrongFilling.toCompletion p) ''
        criticalPoints (𝓡 (n + 1)) fun p : (𝓡∂ (n + 1)).interior W ↦ f p := by
  set h := hW.isStrongFilling
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨p, rfl, heq⟩ := h.exists_eventuallyEq_interior_of_notMem hδ0 hδ hFf
      fun hz' ↦ notMem_criticalPoints_of_mvfderiv_apply_pos (hFpos z hz') hz
    exact ⟨p, heq.mem_criticalPoints_iff.1
      (((h.isLocalDiffeomorph_toCompletion_comp_subtypeVal p).mem_criticalPoints_comp_iff
        (by simp)).2 hz), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hz : h.toCompletion p.val ∉ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ) :=
      fun hz ↦ hW.notMem_criticalPoints_interior_of_mvfderiv_pos (hFpos _ hz) hp
    exact ((h.isLocalDiffeomorph_toCompletion_comp_subtypeVal p).mem_criticalPoints_comp_iff
      (by simp)).1
      ((h.eventuallyEq_interior_of_notMem hδ0 hδ hFf hz).mem_criticalPoints_iff.2 hp)

/-- **Nondegenerate critical points on the completion.** For `F` as in
`criticalPoints_completion_eq_image`, a point `p` of the interior of `W` is a nondegenerate
critical point of `f` on the interior exactly when its image is a nondegenerate critical point
of `F`. -/
theorem isManifoldNondegenerateCriticalPoint_completion_iff (hW : IsWeinsteinDomain σ Y f c)
    (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z))
    (p : (𝓡∂ (n + 1)).interior W) :
    IsManifoldNondegenerateCriticalPoint (𝓡 (n + 1)) F (hW.isStrongFilling.toCompletion p) ↔
      IsManifoldNondegenerateCriticalPoint (𝓡 (n + 1))
        (fun p : (𝓡∂ (n + 1)).interior W ↦ f p) p := by
  set h := hW.isStrongFilling
  by_cases hz : h.toCompletion p.val ∈ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)
  · -- On the end, neither point is critical.
    exact iff_of_false
      (fun hp ↦ notMem_criticalPoints_of_mvfderiv_apply_pos (hFpos _ hz) hp.mem_criticalPoints)
      fun hp ↦ hW.notMem_criticalPoints_interior_of_mvfderiv_pos (hFpos _ hz) hp.mem_criticalPoints
  · exact ((h.isLocalDiffeomorph_toCompletion_comp_subtypeVal p
      ).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).symm.trans
      (h.eventuallyEq_interior_of_notMem hδ0 hδ hFf hz).isManifoldNondegenerateCriticalPoint_iff

/-- **Morse indices on the completion.** For `F` as in `criticalPoints_completion_eq_image`, the
Morse index of `F` at the image of a critical point `p` of `f` on the interior of `W` is that of
`f` at `p`. -/
theorem manifoldMorseIndex_completion (hW : IsWeinsteinDomain σ Y f c)
    (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z))
    {p : (𝓡∂ (n + 1)).interior W}
    (hp : p ∈ criticalPoints (𝓡 (n + 1)) fun p : (𝓡∂ (n + 1)).interior W ↦ f p) :
    manifoldMorseIndex (𝓡 (n + 1)) F (hW.isStrongFilling.toCompletion p) =
      manifoldMorseIndex (𝓡 (n + 1)) (fun p : (𝓡∂ (n + 1)).interior W ↦ f p) p := by
  have hΦ := hW.isStrongFilling.isLocalDiffeomorph_toCompletion_comp_subtypeVal p
  have heq := hW.isStrongFilling.eventuallyEq_interior_of_notMem hδ0 hδ hFf
    fun hz ↦ hW.notMem_criticalPoints_interior_of_mvfderiv_pos (hFpos _ hz) hp
  have hF : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ) 2 F (hW.isStrongFilling.toCompletion p) :=
    (hΦ.contMDiffAt_comp_iff (by simp)).1
      ((hW.isGeneralizedMorse.contMDiff.of_le (by simp) p).congr_of_eventuallyEq heq)
  rw [← manifoldMorseIndex_congr_of_eventuallyEq heq]
  exact (hΦ.manifoldMorseIndex_comp (by simp) hF
    ((hΦ.mem_criticalPoints_comp_iff (by simp)).1 (heq.mem_criticalPoints_iff.2 hp))).symm

/-- **A function on the completion is Morse.** Let `(W, σ, Y, f)` be a Weinstein domain whose
function `f` is Morse on the interior of `W`, and `F` a smooth function on the completion as in
`criticalPoints_completion_eq_image`. Then `F` is a Morse function. -/
theorem isMorse_completion (hW : IsWeinsteinDomain σ Y f c)
    (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ} (hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ F)
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z))
    (hf : IsMorse (𝓡 (n + 1)) fun p : (𝓡∂ (n + 1)).interior W ↦ f p) :
    IsMorse (𝓡 (n + 1)) F := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints]
  refine ⟨hF.contMDiffOn, fun z _ hz ↦ ?_⟩
  rw [hW.criticalPoints_completion_eq_image hδ0 hδ hFf hFpos] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact (hW.isManifoldNondegenerateCriticalPoint_completion_iff hδ0 hδ hFf hFpos p).2
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp)

/-- **The top level is a regular value on the completion.** For `F` as in
`criticalPoints_completion_subset_preimage_Iio`, the top level `c` of the Weinstein domain is a
regular value of `F`. -/
theorem isRegularValue_completion (hW : IsWeinsteinDomain σ Y f c)
    (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z)) :
    IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) F c := by
  rw [isRegularValue_iff_notMem_image_criticalPoints]
  rintro ⟨z, hz, hzc⟩
  exact (hW.criticalPoints_completion_subset_preimage_Iio hδ0 hδ hFf hFpos hz).ne hzc

private theorem contMDiff_completionFunction (hW : IsWeinsteinDomain σ Y f c) (hδ0 : 0 < δ)
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth) :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ (completionFunction hW.isStrongFilling f c ε δ) := by
  set h := hW.isStrongFilling
  intro z
  by_cases hz : ∃ q ∈ Ioi (-(2 * δ)) ×ˢ univ, h.completionEnd q = z
  · obtain ⟨q, hq, rfl⟩ := hz
    exact (IsStrongFilling.contMDiffAt_completionEnd_iff_of_eventuallyEq le_rfl
      (lt_trans (by linarith) hq.1)
      (completionFunction_comp_completionEnd_eventuallyEq hδ hq)).2
      (hW.contMDiffAt_endFunction hδ0 hδ hq)
  obtain ⟨p, hp, rfl, heq⟩ := h.exists_eventuallyEq_of_notMem hδ0 hδ
    (fun p hp ↦ completionFunction_toCompletion (ε := ε) hδ0 hδ hp) hz
  exact ((h.isLocalDiffeomorphAt_toCompletion hp).contMDiffAt_comp_iff le_rfl).1
    ((hW.contMDiff p).congr_of_eventuallyEq heq)

private theorem mvfderiv_completionFunction_pos (hW : IsWeinsteinDomain σ Y f c) {a : ℝ}
    (hε : 0 < ε) (hεa : ε ≤ a) (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    (ha : ∀ s ∈ Icc (-(2 * δ)) 0, ∀ x, a < mvfderiv (𝓡∂ (n + 1)) f
      (hW.isStrongFilling.collarFlow (s, x)) (Y (hW.isStrongFilling.collarFlow (s, x))))
    {z : hW.isStrongFilling.Completion}
    (hz : z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)) :
    0 < mvfderiv (𝓡 (n + 1)) (completionFunction hW.isStrongFilling f c ε δ) z
      (hW.isStrongFilling.completionField z) := by
  set h := hW.isStrongFilling
  obtain ⟨⟨s, x⟩, hq, rfl⟩ := hz
  have hs : s ∈ Ioi (-h.collarWidth) := lt_trans (by linarith) hq.1
  obtain ⟨d, hd, hd'⟩ := hW.exists_hasDerivAt_endFunction hε hεa hδ0 hδ ha hq.1 x
  rwa [IsStrongFilling.mvfderiv_completionField_completionEnd_of_eventuallyEq (q := (s, x)) hs
    (completionFunction_comp_completionEnd_eventuallyEq hδ hq)
    ((hW.contMDiffAt_endFunction hδ0 hδ hq).mdifferentiableAt (by simp)), hd'.deriv]

/-- The function on the completion is bounded below by the minimum of `f` and `c - ε`. -/
private theorem le_completionFunction (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : 2 * δ < h.collarWidth)
    {m : ℝ} (hm : ∀ p, m ≤ f p) (z : h.Completion) :
    min m (c - ε) ≤ completionFunction h f c ε δ z := by
  by_cases hz : ∃ q ∈ Ioi (-(2 * δ)) ×ˢ univ, h.completionEnd q = z
  · obtain ⟨q, hq, hqz⟩ := hz
    rw [← hqz, completionFunction_completionEnd hδ hq, endFunction]
    have hρ0 := TauCeti.linearCutoff_nonneg (.id ℝ ℝ) (2 / δ) (-δ) q.1
    have hρ1 := TauCeti.linearCutoff_le_one (.id ℝ ℝ) (2 / δ) (-δ) q.1
    have h1 : min m (c - ε) ≤ f (h.collarFlow q) := (min_le_left _ _).trans (hm _)
    have h2 : min m (c - ε) ≤ c + ε * (Real.exp q.1 - 1) :=
      (min_le_right _ _).trans (by nlinarith [Real.exp_pos q.1])
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hρ1), mul_le_mul_of_nonneg_left h2 hρ0]
  · obtain ⟨p, -, hpz⟩ := h.exists_mem_interior_toCompletion_eq (by positivity) hz
    subst hpz
    rw [completionFunction_toCompletion_of_not hz]
    exact (min_le_left _ _).trans (hm p)

end

/-! ### Compact `W` -/

variable [CompactSpace W] {ε δ : ℝ}

/-- On a thin collar `[-2δ, 0] × ∂W`, the derivative `df(Y)` along the lines of `Φ` is bounded
below by a positive constant. -/
private theorem exists_lt_mvfderiv (hW : IsWeinsteinDomain σ Y f c) :
    ∃ a > 0, ∃ δ > 0, 2 * δ < hW.isStrongFilling.collarWidth ∧
      ∀ s ∈ Icc (-(2 * δ)) 0, ∀ x,
        a < mvfderiv (𝓡∂ (n + 1)) f (hW.isStrongFilling.collarFlow (s, x))
        (Y (hW.isStrongFilling.collarFlow (s, x))) := by
  set h := hW.isStrongFilling
  have hD : Continuous fun p ↦ mvfderiv (𝓡∂ (n + 1)) f p (Y p) :=
    (hW.contMDiff.mvfderiv h.isOutwardPointingField.contMDiff (by simp)).continuous
  -- A positive lower bound on the compact boundary.
  obtain ⟨b, hb, hbx⟩ := isCompact_univ.exists_forall_le'
    (hD.comp continuous_subtypeVal).continuousOn (a := 0) fun x _ ↦ hW.mvfderiv_pos x.val x.property
  -- The set where `df(Y) > b / 2` is the trace of an open set of the completion.
  obtain ⟨O, hO, hOp⟩ := (h.contMDiff_toCompletion.continuous.isClosedEmbedding
    h.injective_toCompletion).isInducing.isOpen_iff.1 (isOpen_lt (continuous_const (y := b / 2)) hD)
  -- By the tube lemma, the end map sends `s` near `0` and all of `∂W` into it.
  have hV := isOpen_forall_prodMk_mem continuous_id
    (h.contMDiffOn_completionEnd.continuousOn.isOpen_inter_preimage
      (isOpen_Ioi.prod isOpen_univ) hO)
  obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 hV 0 fun x ↦
    ⟨⟨neg_lt_zero.2 h.collarWidth_pos, trivial⟩, by
      rw [mem_preimage, h.completionEnd_zero, ← mem_preimage, hOp]
      exact (half_lt_self hb).trans_le (hbx x (mem_univ x))⟩
  have hε := h.collarWidth_pos
  refine ⟨b / 2, half_pos hb, min η h.collarWidth / 4, by positivity, by
    linarith [min_le_right η h.collarWidth], fun s hs x ↦ ?_⟩
  have hsη : dist s 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    linarith [hs.1, min_le_left η h.collarWidth]
  have hsε : s ∈ Ioc (-h.collarWidth) 0 := ⟨by linarith [hs.1, min_le_right η h.collarWidth], hs.2⟩
  have := (hηO (Metric.mem_ball.2 hsη) x).2
  rw [mem_preimage, h.completionEnd_eq_toCompletion hsε, ← mem_preimage, hOp] at this
  exact this

/-- The sublevels of the function on the completion are compact. -/
private theorem isCompact_preimage_Iic_completionFunction
    (hW : IsWeinsteinDomain σ Y f c) (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth) (b : ℝ) :
    IsCompact (completionFunction hW.isStrongFilling f c ε δ ⁻¹' Iic b) := by
  set h := hW.isStrongFilling
  set T := max 0 ((b - c) / ε)
  have hT : 0 ≤ T := le_max_left _ _
  -- The sublevel lies in `W` and the image of `[0, T] × ∂W`.
  have hC : IsCompact (range h.toCompletion ∪ h.completionEnd '' (Icc 0 T ×ˢ univ)) :=
    (isCompact_range h.contMDiff_toCompletion.continuous).union
      (h.isCompact_completionEnd_image_Icc (neg_lt_zero.2 h.collarWidth_pos))
  refine hC.of_isClosed_subset (isClosed_Iic.preimage
    (hW.contMDiff_completionFunction hδ0 hδ).continuous) fun z hz ↦ ?_
  rcases (h.range_toCompletion_union ▸ mem_univ z :
      z ∈ range h.toCompletion ∪ h.completionEnd '' (Ioi 0 ×ˢ univ)) with hz' | ⟨q, hq, rfl⟩
  · exact Or.inl hz'
  refine Or.inr ⟨q, ⟨⟨hq.1.le, le_of_not_gt fun hqT ↦ ?_⟩, trivial⟩, rfl⟩
  have hq' : q ∈ Ioi (-(2 * δ)) ×ˢ (univ : Set ((𝓡∂ (n + 1)).boundary W)) :=
    ⟨lt_trans (by linarith) hq.1, trivial⟩
  rw [mem_preimage, completionFunction_completionEnd hδ hq', endFunction_of_ge hδ0
    (by linarith [show (0 : ℝ) < q.1 from hq.1]), mem_Iic] at hz
  have hexp := Real.add_one_le_exp q.1
  have hbT : (b - c) / ε < q.1 := lt_of_le_of_lt (le_max_right _ _) hqT
  rw [div_lt_iff₀ hε] at hbT
  nlinarith

/-! ### The function of the completion -/

/-- **The function of the completion of a Weinstein domain.** Let `(W, σ, Y, f)` be a compact
Weinstein domain with top level `c`, and `Ŵ` the completion of its Liouville domain, whose end
is parametrized by the Liouville time `s`, with Liouville field `Ŷ`. There are `ε > 0` and
`δ > 0` with `2δ` less than the width of the collar of `Ŵ`, and a smooth function `F : Ŵ → ℝ`,
proper and bounded below, such that

* `F` is `f` on `W` away from the image of `(-δ, 0] × ∂W` under the collar map;
* `F (s, x) = c + ε (eˢ − 1)` on the end `s ≥ 0`;
* `dF(Ŷ) > 0` on the image of `(-2δ, ∞) × ∂W`. -/
theorem exists_completion_function (hW : IsWeinsteinDomain σ Y f c) :
    ∃ ε > 0, ∃ δ > 0, 2 * δ < hW.isStrongFilling.collarWidth ∧
      ∃ F : hW.isStrongFilling.Completion → ℝ, ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ F ∧
        (∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
          F (hW.isStrongFilling.toCompletion p) = f p) ∧
        (∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1)) ∧
        (∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
          0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z)) ∧
        IsProperMap F ∧ BddBelow (range F) := by
  obtain ⟨a, ha0, δ, hδ0, hδ, ha⟩ := hW.exists_lt_mvfderiv
  obtain ⟨m, hm⟩ := (isCompact_range hW.contMDiff.continuous).bddBelow
  have hFc := hW.contMDiff_completionFunction (ε := a / 2) hδ0 hδ
  refine ⟨a / 2, half_pos ha0, δ, hδ0, hδ, completionFunction hW.isStrongFilling f c (a / 2) δ,
    hFc, fun p hp ↦ completionFunction_toCompletion hδ0 hδ hp, fun s hs x ↦ ?_,
    fun z hz ↦ hW.mvfderiv_completionFunction_pos (half_pos ha0) (half_le_self ha0.le) hδ0 hδ ha hz,
    ?_, ⟨_, forall_mem_range.2 (le_completionFunction (half_pos ha0) hδ0 hδ
      fun p ↦ hm ⟨p, rfl⟩)⟩⟩
  · rw [completionFunction_completionEnd (q := (s, x)) hδ ⟨show -(2 * δ) < s by linarith, trivial⟩,
      endFunction_of_ge hδ0 (show -δ / 2 ≤ s by linarith)]
  · exact isProperMap_of_isCompact_preimage_Iic hFc.continuous
      (hW.isCompact_preimage_Iic_completionFunction (half_pos ha0) hδ0 hδ)

/-! ### The Weinstein structure of the completion -/

/-- **The completion of a Weinstein domain is a Weinstein manifold.** Let `(W, σ, Y, f)` be a
compact Weinstein domain, and `Ŵ` the completion of its Liouville domain, with symplectic form
`ω̂` and Liouville field `Ŷ`. Let `δ > 0` with `2δ` less than the width of the collar of `Ŵ`, and
`F : Ŵ → ℝ` a smooth function, proper and bounded below, that is `f` on `W` away from the image
of `(-δ, 0] × ∂W` under the collar map, with `dF(Ŷ) > 0` on the image of `(-2δ, ∞) × ∂W` under
the end map. Then `(ω̂, Ŷ, F)` is a Weinstein structure on `Ŵ`. -/
theorem isWeinsteinStructure_completion (hW : IsWeinsteinDomain σ Y f c)
    (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ F)
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z))
    (hFp : IsProperMap F) (hFb : BddBelow (range F)) :
    IsWeinsteinStructure hW.isStrongFilling.completionForm
      hW.isStrongFilling.completionField F := by
  let h := hW.isStrongFilling
  have := hFp.sigmaCompactSpace
  have hΦ := h.isLocalDiffeomorph_toCompletion_comp_subtypeVal
  -- Off the end, `F` read on the interior of `W` is `f` near the point.
  have hint {z : h.Completion} (hz : z ∉ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)) :=
    h.exists_eventuallyEq_interior_of_notMem hδ0 hδ hFf hz
  refine ⟨h.isSymplectic_completionForm, h.contMDiff_completionField,
    h.isLiouvilleVectorField_completionField, h.isCompleteVectorField_completionField, hFp, hFb,
    ?_, ?_⟩
  · -- The critical points of `F` are those of `f` on the interior of `W`.
    refine isGeneralizedMorse_of_forall_exists_comp_eventuallyEq (Φ := h.toCompletion ∘ Subtype.val)
      hF hW.isGeneralizedMorse fun z hz ↦ ?_
    obtain ⟨p, rfl, hp⟩ := hint
      fun hz' ↦ notMem_criticalPoints_of_mvfderiv_apply_pos (hFpos z hz') hz
    exact ⟨p, rfl, hΦ p, hp⟩
  · -- Where `dF(Ŷ) > 0` any metric does; elsewhere, the field is that of the interior of `W`.
    refine isGradientLike_of_forall_isGradientLikeAt fun z ↦ ?_
    by_cases hz : z ∈ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)
    · exact isGradientLikeAt_of_mvfderiv_apply_pos (hF.contMDiffAt.of_le (by simp))
        (h.contMDiff_completionField.contMDiffAt.of_le (by simp)) (hFpos z hz)
    · obtain ⟨p, rfl, hp⟩ := hint hz
      exact hW.isGradientLike.isGradientLikeAt_of_isLocalDiffeomorphAt (hΦ p) hp
        (Filter.Eventually.of_forall fun p' ↦ by
          have hp' := h.mfderiv_toCompletion_comp_subtypeVal_apply p'
          rwa [ModelWithCorners.restrictInterior_apply] at hp')

/-- **A Weinstein structure on the completion of a Weinstein domain.** Let `(W, σ, Y, f)` be a
compact Weinstein domain with top level `c`, and `Ŵ` the completion of its Liouville domain, with
symplectic form `ω̂` and Liouville field `Ŷ`. There are `ε > 0`, `δ > 0` with `2δ` less than the
width of the collar of `Ŵ`, and a function `F : Ŵ → ℝ` such that `(ω̂, Ŷ, F)` is a Weinstein
structure on `Ŵ` and

* `F` is `f` on `W` away from the image of `(-δ, 0] × ∂W` under the collar map;
* `F (s, x) = c + ε (eˢ − 1)` on the end `s ≥ 0`;
* `dF(Ŷ) > 0` on the image of `(-2δ, ∞) × ∂W`. -/
theorem exists_isWeinsteinStructure_completion
    (hW : IsWeinsteinDomain σ Y f c) :
    ∃ ε > 0, ∃ δ > 0, 2 * δ < hW.isStrongFilling.collarWidth ∧
      ∃ F : hW.isStrongFilling.Completion → ℝ,
        IsWeinsteinStructure hW.isStrongFilling.completionForm
          hW.isStrongFilling.completionField F ∧
        (∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
          F (hW.isStrongFilling.toCompletion p) = f p) ∧
        (∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1)) ∧
        ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
          0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z) := by
  obtain ⟨ε, hε, δ, hδ0, hδ, F, hF, hFf, hFend, hFpos, hFp, hFb⟩ := hW.exists_completion_function
  exact ⟨ε, hε, δ, hδ0, hδ, F,
    hW.isWeinsteinStructure_completion hδ0 hδ hF hFf hFpos hFp hFb, hFf, hFend, hFpos⟩

/-! ### The top level of the completion -/

/-- Let `F` be a function on the completion which is `f` on `W`
away from the image of `(-δ, 0] × ∂W` under the collar map, equal to `c` on `∂W`, and has
`dF(Ŷ) > 0` on the image of `(-2δ, ∞) × ∂W` under the end map. Then `F < c` at the interior
points of `W`. -/
theorem lt_of_mem_interior_completion (hW : IsWeinsteinDomain σ Y f c)
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth) {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFc : ∀ x, F (hW.isStrongFilling.completionEnd (0, x)) = c)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z))
    {p : W} (hp : p ∈ (𝓡∂ (n + 1)).interior W) :
    F (hW.isStrongFilling.toCompletion p) < c := by
  by_cases hpc : p ∈ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ)
  · obtain ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩ := hpc
    dsimp only at hs
    have hs0 : s < 0 :=
      hs.2.lt_of_ne (hW.isStrongFilling.fst_ne_zero_of_collarFlow_mem_interior hp)
    -- Along the line of the end through `x`, `F` is strictly increasing on `(-2δ, ∞)`, since
    -- `dF(Ŷ) > 0` there.
    have hpos (t : ℝ) (ht : t ∈ Ioi (-(2 * δ))) :
        0 < mvfderiv (𝓡 (n + 1)) F (hW.isStrongFilling.completionEnd (t, x))
          (hW.isStrongFilling.completionField (hW.isStrongFilling.completionEnd (t, x))) :=
      hFpos _ ⟨(t, x), ⟨ht, trivial⟩, rfl⟩
    have hγ : IsMIntegralCurveOn (fun s ↦ hW.isStrongFilling.completionEnd (s, x))
        hW.isStrongFilling.completionField (Ioi (-(2 * δ))) :=
      (hW.isStrongFilling.isMIntegralCurveOn_completionEnd x).mono
        (Ioi_subset_Ioi (by linarith))
    have hmono := hγ.strictMonoOn_comp (convex_Ioi _) hpos
    rw [← hW.isStrongFilling.completionEnd_eq_toCompletion ⟨by linarith [hs.1], hs.2⟩]
    exact (hmono (show -(2 * δ) < s by linarith [hs.1]) (show -(2 * δ) < 0 by linarith [hs.1])
      hs0).trans_eq (hFc x)
  · rw [hFf p hpc]
    exact hW.lt_of_mem_interior p hp

/-- A function on the completion that is `c + ε (eˢ − 1)` on the end `s ≥ 0` is `c` on the
slice `s = 0`, the boundary of `W`. -/
theorem apply_completionEnd_zero_of_eq (hW : IsWeinsteinDomain σ Y f c)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFend : ∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1))
    (x : (𝓡∂ (n + 1)).boundary W) : F (hW.isStrongFilling.completionEnd (0, x)) = c := by
  rw [hFend 0 le_rfl x, Real.exp_zero, sub_self, mul_zero, add_zero]

/-- A function on the completion that is `c + ε (eˢ − 1)` on the end `s ≥ 0`, with `ε ≥ 0`, is
at least `c` there. -/
theorem le_apply_completionEnd_of_eq (hW : IsWeinsteinDomain σ Y f c) (hε : 0 ≤ ε)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFend : ∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1))
    {s : ℝ} (hs : 0 ≤ s) (x : (𝓡∂ (n + 1)).boundary W) :
    c ≤ F (hW.isStrongFilling.completionEnd (s, x)) := by
  rw [hFend s hs x]
  exact le_add_of_nonneg_right (mul_nonneg hε (sub_nonneg.2 (Real.one_le_exp hs)))

/-- Let `F` be a function on the completion that is `c + ε (eˢ − 1)` on the end `s ≥ 0`, with
`ε ≥ 0`. A point of the completion where `F < c` is the image of an interior point of `W`. -/
theorem mem_range_toCompletion_comp_subtypeVal_of_lt (hW : IsWeinsteinDomain σ Y f c)
    (hε : 0 ≤ ε) {F : hW.isStrongFilling.Completion → ℝ}
    (hFend : ∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1))
    {z : hW.isStrongFilling.Completion} (hz : F z < c) :
    z ∈ range (hW.isStrongFilling.toCompletion ∘ Subtype.val :
      (𝓡∂ (n + 1)).interior W → hW.isStrongFilling.Completion) := by
  obtain ⟨p, hp, rfl⟩ := hW.isStrongFilling.exists_mem_interior_toCompletion_eq_of_lt
    (fun _ hs x ↦ hW.le_apply_completionEnd_of_eq hε hFend hs x) hz
  exact ⟨⟨p, hp⟩, rfl⟩

/-- **The sublevel `{F ≤ c}` of the completion is `W`.** Let `F` be a function on the completion
which is `f` on `W` away from the image of `(-δ, 0] × ∂W` under
the collar map, is `c + ε (eˢ − 1)` on the end `s ≥ 0` for some `ε > 0`, and has `dF(Ŷ) > 0` on
the image of `(-2δ, ∞) × ∂W` under the end map. Then `{F ≤ c}` is the image of `W`. -/
theorem preimage_Iic_completion_eq_range (hW : IsWeinsteinDomain σ Y f c) (hε : 0 < ε)
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth) {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFend : ∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1))
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z)) :
    F ⁻¹' Iic c = range hW.isStrongFilling.toCompletion := by
  have hFc := hW.apply_completionEnd_zero_of_eq hFend
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases (hW.isStrongFilling.range_toCompletion_union ▸ mem_univ z :
        z ∈ range hW.isStrongFilling.toCompletion ∪
          hW.isStrongFilling.completionEnd '' (Ioi 0 ×ˢ univ)) with hz' | ⟨q, hq, rfl⟩
    · exact hz'
    · refine absurd hz (not_le.2 ?_)
      rw [hFend q.1 hq.1.le q.2]
      exact lt_add_of_pos_right c (mul_pos hε (sub_pos.2 (Real.one_lt_exp_iff.2 hq.1)))
  · rintro ⟨p, rfl⟩
    by_cases hb : p ∈ (𝓡∂ (n + 1)).boundary W
    · rw [mem_preimage, ← hW.isStrongFilling.completionEnd_zero ⟨p, hb⟩, hFc]
      exact mem_Iic.2 le_rfl
    · exact (hW.lt_of_mem_interior_completion hδ hFf hFc hFpos
        (by rw [← (𝓡∂ (n + 1)).compl_boundary]; exact hb)).le

/-- **The level `{F = c}` of the completion is `∂W`.** Let `F` be a function on the completion
which is `f` on `W` away from the image of `(-δ, 0] × ∂W` under
the collar map, is `c + ε (eˢ − 1)` on the end `s ≥ 0` for some `ε > 0`, and has `dF(Ŷ) > 0` on
the image of `(-2δ, ∞) × ∂W` under the end map. Then `{F = c}` is the image of `∂W`. -/
theorem preimage_singleton_completion_eq_image_boundary (hW : IsWeinsteinDomain σ Y f c)
    (hε : 0 < ε) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFend : ∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1))
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z)) :
    F ⁻¹' {c} = hW.isStrongFilling.toCompletion '' (𝓡∂ (n + 1)).boundary W := by
  have hFc := hW.apply_completionEnd_zero_of_eq hFend
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ : z ∈ range hW.isStrongFilling.toCompletion := by
      rw [← hW.preimage_Iic_completion_eq_range hε hδ hFf hFend hFpos]
      exact (mem_singleton_iff.1 hz).le
    refine ⟨p, by_contra fun hb ↦ ?_, rfl⟩
    exact (hW.lt_of_mem_interior_completion hδ hFf hFc hFpos
      (by rw [← (𝓡∂ (n + 1)).compl_boundary]; exact hb)).ne (mem_singleton_iff.1 hz)
  · rintro ⟨p, hp, rfl⟩
    rw [mem_preimage, ← hW.isStrongFilling.completionEnd_zero ⟨p, hp⟩, hFc, mem_singleton_iff]

/-! ### The critical points of the completion -/

/-- **A function on the completion has finitely many critical points.** For `F` as in
`criticalPoints_completion_eq_image`, on the completion of a compact Weinstein domain, `F` has only
finitely many critical points. -/
theorem finite_criticalPoints_completion (hW : IsWeinsteinDomain σ Y f c)
    (hδ0 : 0 < δ) (hδ : 2 * δ < hW.isStrongFilling.collarWidth)
    {F : hW.isStrongFilling.Completion → ℝ}
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z)) :
    (criticalPoints (𝓡 (n + 1)) F).Finite := by
  rw [hW.criticalPoints_completion_eq_image hδ0 hδ hFf hFpos]
  exact hW.finite_criticalPoints_interior.image _

end IsWeinsteinDomain

end SymplecticGeometry

end
