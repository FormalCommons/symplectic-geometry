/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Completion
public import TauCeti.Geometry.Symplectic.Liouville.Completion
public import TauCeti.Geometry.Manifold.IntegralCurve.Interior
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Covering
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorField.Prod
import TauCeti.Topology.Compactness.Normed

/-!
# The completion of a Liouville domain is a completion in Tau Ceti's sense

Let `(W, σ, Y)` be a Liouville domain: a strong filling (`SymplecticGeometry.IsStrongFilling`)
whose field `Y` is Liouville on all of `W`, with `W` compact. Its completion `Ŵ`
(`SymplecticGeometry.IsStrongFilling.Completion`, after McDuff–Salamon, the completion on p. 148)
carries the symplectic form `ω̂`, the primitive `λ̂` with `dλ̂ = -ω̂` and the field `Ŷ` with
`ι_Ŷ ω̂ = -λ̂`. This file shows that `Ŵ` is a completion of the image of `W` in the sense of Tau
Ceti, `TauCeti.IsLiouvilleCompletion ω̂ (-λ̂) (range toCompletion)`, Tau Ceti's primitive being
`-λ̂`. So Tau Ceti's results on completions apply to `Ŵ`, among them the cylindrical end chart
`TauCeti.IsLiouvilleCompletion.cylindricalEndPartialDiffeomorph` and the identification of the
flow-out of a submanifold with a symplectization,
`TauCeti.mpullback_globalFlow_comp_eq_symplectization`.

The conditions of `TauCeti.IsLiouvilleDomain` are checked as follows. The image of `W` is compact,
and lies in the interior of `Ŵ`, which has no boundary. Its Liouville field is `Ŷ`. The function
cutting it out is a function of the end coordinate
(`SymplecticGeometry.IsStrongFilling.endCoordComp`): for `g : ℝ → ℝ`, the function equal to
`g s` at the point `(s, x)` of the end `(-ε, ∞) × ∂W` and to `g (-ε / 2)` elsewhere, here for
`g = max · (-ε / 2)`. When `g` is `C^k` and constant on `(-∞, -ε / 2]`, this function is `C^k`,
since it is constant near the points of `W` off the compact image of `[-ε / 2, 0] × ∂W` and is
`g` of the coordinate `s` on the end, read through the local diffeomorphism
`isLocalDiffeomorphOn_completionEnd`; its derivative along `Ŷ = ∂_s` at `(s, x)` is `g' s`. For
`g = max · (-ε / 2)`, its sublevel set `{· ≤ 0}` is the image of `W`, and at its level `0`, the
boundary `{0} × ∂W`, it is the coordinate `s`, with derivative `1` along `Ŷ`. That derivative is
computed along an integral curve, as in Tau Ceti's
`TauCeti.mvfderiv_apply_eq_one_of_eventually_apply_flowOf_eq_add`.

The field `Ŷ` is complete for every strong filling with compact `W`
(`SymplecticGeometry.IsStrongFilling.isCompleteVectorField_completionField`): on the end its
integral curves are the lines `s ↦ (s, x)` (`isMIntegralCurveOn_completionEnd`), and the flow of
`Ŷ` is defined for a uniform time on the compact image of `W`, by the tube lemma; a uniform time
of existence makes a field complete (`TauCeti.isCompleteVectorField_of_exists_isMIntegralCurveOn`).
Every point of the end `(s, x)`, `s > 0`, flows back into `W` in time `-s`.

## Main results

* `SymplecticGeometry.IsStrongFilling.isMIntegralCurveOn_completionEnd`: the lines of the end are
  integral curves of `Ŷ`.
* `SymplecticGeometry.IsStrongFilling.flowOf_completionField_completionEnd`: on the end, the flow
  of `Ŷ` in time `t` takes `(s, x)` to `(s + t, x)`.
* `SymplecticGeometry.IsStrongFilling.isCompleteVectorField_completionField`: for compact `W`, the
  Liouville field of the completion is complete.
* `SymplecticGeometry.IsStrongFilling.exists_flowOf_completionField_mem_range`: every point of the
  completion flows into `W`.
* `SymplecticGeometry.IsStrongFilling.contMDiffAt_completionEnd_iff_of_eventuallyEq`,
  `SymplecticGeometry.IsStrongFilling.mvfderiv_completionField_completionEnd_of_eventuallyEq`: a
  map on the completion that is `G` on the end, near `(s, x)`, is `C^k` at `(s, x)` exactly
  when `G` is, and its derivative along `Ŷ` there is that of `t ↦ G (t, x)` at `s`.
* `SymplecticGeometry.IsStrongFilling.contMDiff_endCoordComp`: a function of the end coordinate is
  `C^k` when `g` is `C^k` and constant on `(-∞, -ε / 2]`.
* `SymplecticGeometry.IsStrongFilling.mvfderiv_endCoordComp_completionEnd`: its derivative along
  the Liouville field of the completion at `(s, x)` is `g' s`.
* `SymplecticGeometry.IsStrongFilling.setOfPred_endCoordComp_nonpos`: its sublevel `{· ≤ 0}` is the
  image of `W` when, on `(-ε, ∞)`, `g s ≤ 0` holds exactly for `s ≤ 0`.
* `SymplecticGeometry.IsStrongFilling.isSmoothEmbedding_toCompletion_comp`: a smooth embedding
  of a boundaryless manifold into the interior of `W` is still one into the completion.
* `SymplecticGeometry.IsStrongFilling.isMIntegralCurveOn_toCompletion_comp_iff`: a curve in the
  interior of `W` is an integral curve of the restriction of `Y` exactly when its image in the
  completion is one of `Ŷ`.
* `SymplecticGeometry.IsStrongFilling.flowOf_completionField_toCompletion_eq`: the image in the
  completion of such a curve on `[0, ∞)` is, at times `t ≥ 0`, the orbit under the flow of `Ŷ`
  of the image of its initial point.
* `SymplecticGeometry.IsStrongFilling.isLiouvilleCompletion_completion`: the completion of a
  Liouville domain is a completion of `W` in the sense of `TauCeti.IsLiouvilleCompletion`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  the completion on p. 148.
-/

public section

open Bundle Set Function TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W}
  {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

section

variable [CompactSpace ((𝓡∂ (n + 1)).boundary W)] (h : IsStrongFilling σ U Y)

/-! ### The flow of the Liouville field of the completion -/

/-- The lines `s ↦ (s, x)` of the end `(-ε, ∞) × ∂W` are integral curves of the Liouville field
of the completion. -/
theorem isMIntegralCurveOn_completionEnd (x : (𝓡∂ (n + 1)).boundary W) :
    IsMIntegralCurveOn (fun s ↦ h.completionEnd (s, x)) h.completionField
      (Ioi (-h.collarWidth)) := by
  intro t ht
  have hq : (t, x) ∈ Ioi (-h.collarWidth) ×ˢ (univ : Set ((𝓡∂ (n + 1)).boundary W)) :=
    ⟨ht, trivial⟩
  have hd : MDifferentiableAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd (t, x) :=
    (h.contMDiffOn_completionEnd.contMDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq)).mdifferentiableAt (by simp)
  refine ((MDifferentiableAt.curry_left (f := fun s x ↦ h.completionEnd (s, x))
    hd).hasMFDerivAt.congr_mfderiv ?_).hasMFDerivWithinAt
  refine ContinuousLinearMap.ext_ring ?_
  have key := h.mfderiv_completionEnd_apply hq
  rw [Manifold.prodVectorField_constVectorField_zero_apply] at key
  exact (hd.mfderiv_apply_inl_eq_of_eventuallyEq .rfl 1).symm.trans
    (key.trans (one_smul ℝ _).symm)

/-- **Translation along the end.** For `s > -ε` and `s + t > -ε`, `ε = collarWidth`, the flow
of the Liouville field of the completion takes the point `(s, x)` of the end in time `t` to the
point `(s + t, x)`. -/
theorem flowOf_completionField_completionEnd {s t : ℝ} (hs : -h.collarWidth < s)
    (hst : -h.collarWidth < s + t) (x : (𝓡∂ (n + 1)).boundary W) :
    flowOf h.completionField t (h.completionEnd (s, x)) = h.completionEnd (s + t, x) := by
  have key := ((h.isMIntegralCurveOn_completionEnd x).mono Ioo_subset_Ioi_self).flowOf_sub_eq
    (a := -h.collarWidth) (b := |s| + |s + t| + 1) (t₀ := s) (t := s + t)
    (h.contMDiff_completionField.of_le (by simp))
    ⟨hs, by linarith [le_abs_self s, abs_nonneg (s + t)]⟩
    ⟨hst, by linarith [le_abs_self (s + t), abs_nonneg s]⟩
  rwa [add_sub_cancel_left] at key

/-- Along the lines `t ↦ Φ (t, x)` of the collar map, which are integral curves of `Y` on
`(-ε, 0]`, a function `g` on `W` differentiable at `Φ (s, x)` has derivative `dg(Y)` at `s`. -/
theorem hasDerivAt_comp_collarFlow {g : W → ℝ} {s : ℝ} (hs : s ∈ Ioo (-h.collarWidth) 0)
    (x : (𝓡∂ (n + 1)).boundary W)
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) g (h.collarFlow (s, x))) :
    HasDerivAt (fun t ↦ g (h.collarFlow (t, x)))
      (mvfderiv (𝓡∂ (n + 1)) g (h.collarFlow (s, x)) (Y (h.collarFlow (s, x)))) s :=
  Manifold.hasDerivAt_comp_curve hg
    ((h.isMIntegralCurveOn_collarFlow x s ⟨hs.1, hs.2.le⟩).hasMFDerivAt (Ioc_mem_nhds hs.1 hs.2))

/-- Every point of the completion is carried into `W` by the flow of its Liouville field: the
point `(s, x)` of the end, `s > 0`, in time `-s`, and the points of `W` in time `0`. -/
theorem exists_flowOf_completionField_mem_range (z : h.Completion) :
    ∃ t, flowOf h.completionField t z ∈ range h.toCompletion := by
  have hz := h.range_toCompletion_union.symm ▸ mem_univ z
  rcases hz with hz | ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
  · exact ⟨0, by rwa [flowOf_zero]⟩
  · have hε := neg_lt_zero.2 h.collarWidth_pos
    refine ⟨-s, x, ?_⟩
    rw [h.flowOf_completionField_completionEnd (hε.trans hs) (by rwa [add_neg_cancel]) x,
      add_neg_cancel, completionEnd_zero]

/-! ### Functions read through the end map -/

variable {h} {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Let `F` be a map from the completion to a manifold `N` which, read through the end map near a
point `q` of `(-ε, ∞) × ∂W`, `ε = h.collarWidth`, is `G`. Then, for `k ≤ ∞`, `F` is `C^k` at the
image of `q` exactly when `G` is `C^k` at `q`. -/
theorem contMDiffAt_completionEnd_iff_of_eventuallyEq {F : h.Completion → N}
    {G : ℝ × (𝓡∂ (n + 1)).boundary W → N} {k : ℕ∞ω} {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hk : k ≤ ∞) (hq : -h.collarWidth < q.1) (hFG : F ∘ h.completionEnd =ᶠ[𝓝 q] G) :
    ContMDiffAt (𝓡 (n + 1)) I' k F (h.completionEnd q) ↔
      ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) I' k G q := by
  rw [← (h.isLocalDiffeomorphOn_completionEnd ⟨q, hq, trivial⟩).contMDiffAt_comp_iff hk]
  exact hFG.contMDiffAt_iff

/-- Let `F` be a map from the completion to a manifold `N` which, read through the end map near a
point `q` of `(-ε, ∞) × ∂W`, `ε = h.collarWidth`, is `G`. Then `F` is differentiable at the image
of `q` exactly when `G` is differentiable at `q`. -/
theorem mdifferentiableAt_completionEnd_iff_of_eventuallyEq {F : h.Completion → N}
    {G : ℝ × (𝓡∂ (n + 1)).boundary W → N} {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : -h.collarWidth < q.1) (hFG : F ∘ h.completionEnd =ᶠ[𝓝 q] G) :
    MDifferentiableAt (𝓡 (n + 1)) I' F (h.completionEnd q) ↔
      MDifferentiableAt (𝓘(ℝ).prod (𝓡 n)) I' G q := by
  rw [← (h.isLocalDiffeomorphOn_completionEnd ⟨q, hq, trivial⟩).mdifferentiableAt_comp_iff
    (by simp)]
  exact hFG.mdifferentiableAt_iff

/-- Let `F` be a map from the completion to a normed space `E'` which, read through the end map
near a point `q = (s, x)` of `(-ε, ∞) × ∂W`, `ε = h.collarWidth`, is a map `G` differentiable at
`q`. Then the derivative of `F` along the Liouville field of the completion at the image of `q`
is the derivative of `t ↦ G (t, x)` at `s`. -/
theorem mvfderiv_completionField_completionEnd_of_eventuallyEq {F : h.Completion → E'}
    {G : ℝ × (𝓡∂ (n + 1)).boundary W → E'} {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : -h.collarWidth < q.1) (hFG : F ∘ h.completionEnd =ᶠ[𝓝 q] G)
    (hG : MDifferentiableAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E') G q) :
    mvfderiv (𝓡 (n + 1)) F (h.completionEnd q) (h.completionField (h.completionEnd q)) =
      deriv (fun t ↦ G (t, q.2)) q.1 := by
  obtain ⟨s, x⟩ := q
  have hd := (mdifferentiableAt_completionEnd_iff_of_eventuallyEq hq hFG).2 hG
  -- Along the integral curve `t ↦ (t, x)` of the field, `F` is `G (t, x)` near `s`.
  have hγ := ((h.isMIntegralCurveOn_completionEnd x) s hq).hasMFDerivAt
    (isOpen_Ioi.mem_nhds hq)
  have heq : F ∘ (fun t ↦ h.completionEnd (t, x)) =ᶠ[𝓝 s] fun t ↦ G (t, x) :=
    hFG.comp_tendsto ((Continuous.prodMk_left x).tendsto s)
  exact ((Manifold.hasDerivAt_comp_curve hd hγ).congr_of_eventuallyEq heq.symm).deriv.symm

variable (h)

/-! ### Functions of the end coordinate -/

open Classical in
/-- The function `g s` of the end coordinate `s` on the completion: `g s` at the point `(s, x)` of
the end `(-ε, ∞) × ∂W`, `ε = h.collarWidth`, and `g (-ε / 2)` elsewhere. For `g` constant on
`(-∞, -ε / 2]` it is constant off the image of `[-ε / 2, ∞) × ∂W`
(`SymplecticGeometry.IsStrongFilling.endCoordComp_of_notMem`), and `C^k` when `g` is, `k ≤ ∞`
(`SymplecticGeometry.IsStrongFilling.contMDiff_endCoordComp`). -/
noncomputable def endCoordComp (g : ℝ → ℝ) (z : h.Completion) : ℝ :=
  if hz : ∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = z then g hz.choose.1
  else g (-h.collarWidth / 2)

open Classical in
theorem endCoordComp_def (g : ℝ → ℝ) (z : h.Completion) :
    h.endCoordComp g z =
      if hz : ∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = z then g hz.choose.1
      else g (-h.collarWidth / 2) :=
  (rfl)

variable {h}

/-- At the point `(s, x)` of the end, `s > -ε`, a function of the end coordinate is `g s`. -/
theorem endCoordComp_completionEnd (g : ℝ → ℝ) {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : -h.collarWidth < q.1) : h.endCoordComp g (h.completionEnd q) = g q.1 := by
  have hq' : q ∈ Ioi (-h.collarWidth) ×ˢ univ := ⟨hq, trivial⟩
  have hz : ∃ q' ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q' = h.completionEnd q :=
    ⟨q, hq', rfl⟩
  rw [endCoordComp_def, dite_eq_left hz,
    h.injOn_completionEnd hz.choose_spec.1 hq' hz.choose_spec.2]

/-- Off the end, the image of `(-ε, ∞) × ∂W`, a function of the end coordinate takes the value
of `g` at `-ε / 2`. -/
theorem endCoordComp_of_notMem_image_Ioi (g : ℝ → ℝ) {z : h.Completion}
    (hz : z ∉ h.completionEnd '' (Ioi (-h.collarWidth) ×ˢ univ)) :
    h.endCoordComp g z = g (-h.collarWidth / 2) := by
  rw [endCoordComp_def, dite_eq_right fun ⟨q, hq, hqz⟩ ↦ hz ⟨q, hq, hqz⟩]

/-- Off the image of `[-ε / 2, ∞) × ∂W`, a function of the end coordinate that is constant on
`(-∞, -ε / 2]` takes its value at `-ε / 2`. -/
theorem endCoordComp_of_notMem {g : ℝ → ℝ}
    (hg : ∀ s ≤ -h.collarWidth / 2, g s = g (-h.collarWidth / 2)) {z : h.Completion}
    (hz : z ∉ h.completionEnd '' (Ici (-h.collarWidth / 2) ×ˢ univ)) :
    h.endCoordComp g z = g (-h.collarWidth / 2) := by
  by_cases hz' : z ∈ h.completionEnd '' (Ioi (-h.collarWidth) ×ˢ univ)
  · obtain ⟨q, hq, rfl⟩ := hz'
    rw [endCoordComp_completionEnd g hq.1]
    exact hg _ (le_of_not_ge fun hle ↦ hz ⟨q, ⟨hle, trivial⟩, rfl⟩)
  · exact endCoordComp_of_notMem_image_Ioi g hz'

/-- Read on the end, a function of the end coordinate is `g` of the first coordinate. -/
theorem endCoordComp_comp_completionEnd_eventuallyEq (g : ℝ → ℝ)
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : -h.collarWidth < q.1) :
    h.endCoordComp g ∘ h.completionEnd =ᶠ[𝓝 q] fun r ↦ g r.1 :=
  (continuousAt_fst.eventually_const_lt hq).mono fun _ hr ↦ h.endCoordComp_completionEnd g hr

/-- At a point `(s, x)` of the end, a function of the end coordinate is `C^k` when `g` is `C^k`
at `s`. -/
theorem contMDiffAt_endCoordComp_completionEnd {g : ℝ → ℝ} {k : ℕ∞}
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : -h.collarWidth < q.1)
    (hg : ContDiffAt ℝ k g q.1) :
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ) k (h.endCoordComp g) (h.completionEnd q) :=
  (contMDiffAt_completionEnd_iff_of_eventuallyEq (by exact_mod_cast le_top) hq
    (h.endCoordComp_comp_completionEnd_eventuallyEq g hq)).2
    (hg.contMDiffAt.comp q contMDiffAt_fst)

/-- At a point `(s, x)` of the end, a function of the end coordinate is differentiable when `g`
is differentiable at `s`. -/
theorem mdifferentiableAt_endCoordComp_completionEnd {g : ℝ → ℝ}
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : -h.collarWidth < q.1)
    (hg : DifferentiableAt ℝ g q.1) :
    MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) (h.endCoordComp g) (h.completionEnd q) :=
  (mdifferentiableAt_completionEnd_iff_of_eventuallyEq hq
    (h.endCoordComp_comp_completionEnd_eventuallyEq g hq)).2
    (hg.mdifferentiableAt.comp q mdifferentiableAt_fst)

/-- A function of the end coordinate is `C^k` when `g` is `C^k` and constant on
`(-∞, -ε / 2]`. -/
theorem contMDiff_endCoordComp {g : ℝ → ℝ} {k : ℕ∞} (hg : ContDiff ℝ k g)
    (hc : ∀ s ≤ -h.collarWidth / 2, g s = g (-h.collarWidth / 2)) :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) k (h.endCoordComp g) := by
  have hε := h.collarWidth_pos
  intro z
  by_cases hz : ∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = z
  · obtain ⟨q, hq, rfl⟩ := hz
    exact h.contMDiffAt_endCoordComp_completionEnd hq.1 hg.contDiffAt
  obtain ⟨p, hp, rfl⟩ := (h.exists_completionEnd_or_toCompletion z).resolve_left hz
  -- Off the compact image `K` of `[-ε / 2, 0] × ∂W`, the image of the interior of `W` is an open
  -- set on which the function is constant.
  set K := h.completionEnd '' (Icc (-h.collarWidth / 2) 0 ×ˢ univ)
  have hKc : IsClosed K := (h.isCompact_completionEnd_image_Icc (by linarith)).isClosed
  have hO : IsOpen (h.toCompletion '' (𝓡∂ (n + 1)).interior W) := by
    have := (SmoothCollar.WithEnd.interiorPart h.collar).isOpen
    rwa [SmoothCollar.WithEnd.coe_interiorPart, ← toCompletion_def] at this
  have hconst : ∀ w ∈ h.toCompletion '' (𝓡∂ (n + 1)).interior W \ K,
      h.endCoordComp g w = g (-h.collarWidth / 2) := by
    rintro w ⟨⟨p', -, rfl⟩, hwK⟩
    refine endCoordComp_of_notMem hc fun ⟨r, hr, hrw⟩ ↦ ?_
    exact hwK ⟨r, ⟨⟨hr.1, ((h.completionEnd_eq_toCompletion_iff
      (by linarith [mem_Ici.1 hr.1])).1 hrw).1⟩, trivial⟩, hrw⟩
  refine contMDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
    ((hO.sdiff hKc).mem_nhds ⟨⟨p, hp, rfl⟩, ?_⟩) hconst)
  rintro ⟨r, hr, hrp⟩
  exact hz ⟨r, ⟨by simp only [mem_Ioi]; linarith [hr.1.1], trivial⟩, hrp⟩

/-- At a point `(s, x)` of the end, the derivative of a function of the end coordinate along the
Liouville field of the completion is `g' s`, when `g` is differentiable at `s`. -/
theorem mvfderiv_endCoordComp_completionEnd {g : ℝ → ℝ} {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : -h.collarWidth < q.1) (hg : DifferentiableAt ℝ g q.1) :
    mvfderiv (𝓡 (n + 1)) (h.endCoordComp g) (h.completionEnd q)
      (h.completionField (h.completionEnd q)) = deriv g q.1 :=
  mvfderiv_completionField_completionEnd_of_eventuallyEq hq
    (h.endCoordComp_comp_completionEnd_eventuallyEq g hq)
    (hg.mdifferentiableAt.comp q mdifferentiableAt_fst)

/-- The sublevel `{· ≤ 0}` of the function `g s` of the end coordinate is the image of `W`, when
on `(-ε, ∞)` the function `g` is nonpositive exactly on `(-ε, 0]`. -/
theorem setOfPred_endCoordComp_nonpos {g : ℝ → ℝ}
    (hg : ∀ s, -h.collarWidth < s → (g s ≤ 0 ↔ s ≤ 0)) :
    {z | h.endCoordComp g z ≤ 0} = range h.toCompletion := by
  have hε := h.collarWidth_pos
  ext z
  rw [mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · refine (h.range_toCompletion_union.symm ▸ mem_univ z).resolve_right ?_
    rintro ⟨q, ⟨hq, -⟩, rfl⟩
    have hq' : -h.collarWidth < q.1 := (neg_lt_zero.2 hε).trans hq
    rw [endCoordComp_completionEnd _ hq'] at hz
    exact (mem_Ioi.1 hq).not_ge ((hg _ hq').1 hz)
  · rintro ⟨p, rfl⟩
    by_cases hz : ∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = h.toCompletion p
    · obtain ⟨q, hq, hqp⟩ := hz
      rw [← hqp, endCoordComp_completionEnd _ hq.1]
      exact (hg _ hq.1).2 ((h.completionEnd_eq_toCompletion_iff hq.1).1 hqp).1
    · rw [endCoordComp_of_notMem_image_Ioi _ fun ⟨q, hq, hqp⟩ ↦ hz ⟨q, hq, hqp⟩]
      exact (hg _ (by linarith)).2 (by linarith)

variable (h)

/-! ### The function cutting out `W` -/

/-- The function `max s (-ε / 2)` of the end coordinate `s` cuts `W` out of its completion
(`SymplecticGeometry.IsStrongFilling.setOfPred_endCoordComp_nonpos`). At its level `0`, the boundary
of `W`, it is smooth and its derivative along the Liouville field of the completion is `1`. -/
private theorem contMDiffAt_endCoordComp_max_and_mvfderiv {z : h.Completion}
    (hz : h.endCoordComp (max · (-h.collarWidth / 2)) z = 0) :
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ) ∞ (h.endCoordComp (max · (-h.collarWidth / 2))) z ∧
      mvfderiv (𝓡 (n + 1)) (h.endCoordComp (max · (-h.collarWidth / 2))) z
        (h.completionField z) = 1 := by
  have hε := h.collarWidth_pos
  by_cases hE : ∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = z
  swap
  · rw [endCoordComp_of_notMem_image_Ioi _ fun ⟨q, hq, hqz⟩ ↦ hE ⟨q, hq, hqz⟩, max_self] at hz
    linarith
  obtain ⟨⟨s, x⟩, hq, rfl⟩ := hE
  rw [endCoordComp_completionEnd _ hq.1] at hz
  obtain rfl : s = 0 := by
    rcases max_choice s (-h.collarWidth / 2) with hm | hm <;> rw [hm] at hz
    · exact hz
    · linarith
  -- Near `0`, the function `max · (-ε / 2)` is the identity.
  have hid : (max · (-h.collarWidth / 2)) =ᶠ[𝓝 (0 : ℝ)] id :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : -h.collarWidth / 2 < 0))
      fun _ ht ↦ max_eq_left (le_of_lt ht)
  refine ⟨h.contMDiffAt_endCoordComp_completionEnd (k := ⊤) hq.1
    (contDiffAt_id.congr_of_eventuallyEq hid), ?_⟩
  rw [h.mvfderiv_endCoordComp_completionEnd hq.1
    (differentiableAt_id.congr_of_eventuallyEq hid), hid.deriv_eq, deriv_id]

end

/-! ### The interior of `W` in its completion -/

section Interior

variable [CompactSpace ((𝓡∂ (n + 1)).boundary W)] (h : IsStrongFilling σ U Y)

/-- The inclusion of the interior of `W` in the completion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toCompletion_comp_subtypeVal :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (h.toCompletion ∘ Subtype.val : (𝓡∂ (n + 1)).interior W → h.Completion) := fun p ↦
  ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior p).comp
    (hg := h.isLocalDiffeomorphAt_toCompletion p.property)

/-- The inclusion of the interior of `W` in the completion is an open embedding. -/
theorem isOpenEmbedding_toCompletion_comp_subtypeVal :
    Topology.IsOpenEmbedding
      (h.toCompletion ∘ Subtype.val : (𝓡∂ (n + 1)).interior W → h.Completion) :=
  h.isLocalDiffeomorph_toCompletion_comp_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_injective
    (h.injective_toCompletion.comp Subtype.val_injective)

/-- The inclusion of the interior of `W` in the completion is a smooth embedding. -/
theorem isSmoothEmbedding_toCompletion_comp_subtypeVal :
    Manifold.IsSmoothEmbedding (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (h.toCompletion ∘ Subtype.val : (𝓡∂ (n + 1)).interior W → h.Completion) :=
  h.isLocalDiffeomorph_toCompletion_comp_subtypeVal.isSmoothEmbedding (by simp)
    (h.injective_toCompletion.comp Subtype.val_injective)

/-- A smooth embedding `L : M → W`, from a boundaryless manifold, with values in the interior of
`W` stays a smooth embedding when followed by the inclusion of `W` in the completion. -/
theorem isSmoothEmbedding_toCompletion_comp {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : M → W}
    (hL : Manifold.IsSmoothEmbedding I (𝓡∂ (n + 1)) ∞ L)
    (hLint : ∀ x, L x ∈ (𝓡∂ (n + 1)).interior W) :
    Manifold.IsSmoothEmbedding I (𝓡 (n + 1)) ∞ (h.toCompletion ∘ L) := by
  have hLd : MDifferentiable I (𝓡∂ (n + 1)) L := hL.contMDiff.mdifferentiable (by simp)
  refine ⟨(h.contMDiff_toCompletion.comp hL.contMDiff).isImmersion_of_injective_mfderiv
    (by simp) fun x ↦ ?_, ?_⟩
  · rw [mfderiv_comp x ((h.contMDiff_toCompletion.mdifferentiable (by simp)) _) (hLd x),
      ContinuousLinearMap.coe_comp]
    exact ((h.isLocalDiffeomorphAt_toCompletion (hLint x)).isInvertible_mfderiv
      (by simp)).injective.comp (hL.isImmersion.mfderiv_injective (by simp) x)
  · -- `L` factors through the interior, which the completion contains as an open subset.
    exact h.isOpenEmbedding_toCompletion_comp_subtypeVal.isEmbedding.comp
      (hL.isEmbedding.codRestrict _ hLint)

/-- The inclusion of the interior of `W` in the completion sends the restriction of `Y` to the
interior to the Liouville field of the completion. -/
theorem mfderiv_toCompletion_comp_subtypeVal_apply (p : (𝓡∂ (n + 1)).interior W) :
    mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (h.toCompletion ∘ Subtype.val) p
        ((𝓡∂ (n + 1)).restrictInterior Y p) =
      h.completionField (h.toCompletion p) := by
  rw [ModelWithCorners.mfderiv_comp_subtypeVal_interior p
    (h.contMDiff_toCompletion.mdifferentiableAt (by simp)), ModelWithCorners.restrictInterior_apply]
  exact h.mfderiv_toCompletion_apply p.val

/-- **Integral curves in the interior and in the completion.** A curve `Γ` in the interior of `W`
is an integral curve on `s` of the restriction of `Y` to the interior exactly when its image in
the completion is an integral curve on `s` of the Liouville field of the completion. -/
theorem isMIntegralCurveOn_toCompletion_comp_iff {Γ : ℝ → (𝓡∂ (n + 1)).interior W}
    {s : Set ℝ} :
    IsMIntegralCurveOn (h.toCompletion ∘ Subtype.val ∘ Γ) h.completionField s ↔
      IsMIntegralCurveOn Γ ((𝓡∂ (n + 1)).restrictInterior Y) s := by
  refine ⟨fun hΓ ↦ ?_, fun hΓ ↦ ?_⟩
  · refine IsMIntegralCurveOn.of_comp (f := h.toCompletion ∘ Subtype.val) hΓ
      (fun t _ ↦ ((h.isLocalDiffeomorph_toCompletion_comp_subtypeVal (Γ t)).isDiffImmersionAt
        (by simp)).isEmbedding_mfderiv)
      (fun t _ ↦ h.mfderiv_toCompletion_comp_subtypeVal_apply (Γ t)) ?_
    exact h.isOpenEmbedding_toCompletion_comp_subtypeVal.isInducing.continuousOn_iff.2
      hΓ.continuousOn
  · exact hΓ.map_of_mfderiv_eq (f := h.toCompletion ∘ Subtype.val)
      (fun t _ ↦ (h.isLocalDiffeomorph_toCompletion_comp_subtypeVal (Γ t)).mdifferentiableAt
        (by simp))
      fun t _ ↦ h.mfderiv_toCompletion_comp_subtypeVal_apply (Γ t)

/-- **Forward integral curves in the interior are orbits of the completion.** If `Γ` is an
integral curve on `[0, ∞)` of the restriction of `Y` to the interior of `W`, then for `t ≥ 0` the
flow of the Liouville field of the completion takes the image of `Γ 0` in time `t` to the image
of `Γ t`. -/
theorem flowOf_completionField_toCompletion_eq {Γ : ℝ → (𝓡∂ (n + 1)).interior W}
    (hΓ : IsMIntegralCurveOn Γ ((𝓡∂ (n + 1)).restrictInterior Y) (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    flowOf h.completionField t (h.toCompletion (Γ 0)) = h.toCompletion (Γ t) :=
  ((h.isMIntegralCurveOn_toCompletion_comp_iff.2 hΓ).flowOf_eq_of_Ici
    (h.contMDiff_completionField.of_le (by simp)) ht).2

end Interior

/-! ### Compact `W` -/

variable [CompactSpace W]

/-- **The Liouville field of the completion is complete**, for a strong filling with compact
`W`. -/
theorem isCompleteVectorField_completionField (h : IsStrongFilling σ U Y) :
    IsCompleteVectorField h.completionField := by
  have hv : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent 1 (T% h.completionField) :=
    h.contMDiff_completionField.of_le (by simp)
  have hε := h.collarWidth_pos
  -- The flow is defined for a uniform time `δ` on the compact image of `W`.
  have hK : IsCompact (range h.toCompletion) :=
    isCompact_range h.contMDiff_toCompletion.continuous
  obtain ⟨δ, hδ, hball⟩ := hK.exists_pos_forall_norm_lt
    (Q := fun (t : ℝ) z ↦ (t, z) ∈ flowDomain h.completionField) fun z _ ↦
      (isOpen_flowDomain hv).mem_nhds (mem_flowDomain_zero (hv z))
  refine isCompleteVectorField_of_exists_isMIntegralCurveOn (lt_min hδ hε) fun z ↦ ?_
  have hz := h.range_toCompletion_union.symm ▸ mem_univ z
  rcases hz with hz | ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
  · refine ⟨fun t ↦ flowOf h.completionField t z, flowOf_zero _ z,
      (isMIntegralCurveOn_flowOf hv z).mono fun t ht ↦ hball (x := t) ?_ z hz⟩
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨(neg_le_neg (min_le_left δ _)).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
  · refine ⟨fun t ↦ h.completionEnd (t + s, x), by simp, ?_⟩
    refine ((h.isMIntegralCurveOn_completionEnd x).comp_add s).mono fun t ht ↦ ?_
    have : -h.collarWidth < t := (neg_le_neg (min_le_right δ _)).trans_lt ht.1
    rw [mem_ofPred_eq, mem_Ioi]
    linarith [hs.out]

/-- **The completion of a Liouville domain is a Tau Ceti completion.** Let `(W, σ, Y)` be a
Liouville domain: a strong filling whose field `Y` is Liouville on all of `W`, with `W` compact.
Then its completion, with the symplectic form `ω̂` and the primitive `-λ̂`, is a completion of
the image of `W` in the sense of `TauCeti.IsLiouvilleCompletion`. -/
theorem isLiouvilleCompletion_completion (h : IsStrongFilling σ univ Y) :
    IsLiouvilleCompletion h.completionForm (-h.completionPrimitive) (range h.toCompletion) where
  isNondegenerate := h.isSymplectic_completionForm.isNondegenerate
  mextDeriv_eq := by
    rw [NegMemClass.coe_neg, mextDeriv_neg, ← mextDerivₗ_apply, h.mextDerivₗ_completionPrimitive,
      NegMemClass.coe_neg, neg_neg]
  isCompact := isCompact_range h.contMDiff_toCompletion.continuous
  subset_interior := by simp [ModelWithCorners.interior_eq_univ]
  exists_liouville_outward := ⟨h.completionField, h.contMDiff_completionField,
    h.interior_completionField_completionForm, h.endCoordComp (max · (-h.collarWidth / 2)), 0,
    (h.contMDiff_endCoordComp (k := 0) (contDiff_zero.2 (by fun_prop))
      fun _ hs ↦ (max_eq_right hs).trans (max_self _).symm).continuous,
    (h.setOfPred_endCoordComp_nonpos fun _ _ ↦ by
      simp only [max_le_iff, and_iff_left_iff_imp]
      intro
      linarith [h.collarWidth_pos]).symm, fun _ hz ↦
      ⟨(h.contMDiffAt_endCoordComp_max_and_mvfderiv hz).1,
        (h.contMDiffAt_endCoordComp_max_and_mvfderiv hz).2 ▸ one_pos⟩⟩
  exists_isCompleteVectorField := ⟨h.completionField, h.interior_completionField_completionForm,
    h.isCompleteVectorField_completionField, h.exists_flowOf_completionField_mem_range⟩

end IsStrongFilling

end SymplecticGeometry

end
