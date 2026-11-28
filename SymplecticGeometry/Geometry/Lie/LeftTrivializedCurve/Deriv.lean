/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Topology.Algebra.Group.Connected
import SymplecticGeometry.Geometry.Lie.Adjoint.Differential
import SymplecticGeometry.Geometry.Lie.FundamentalVectorField
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy

/-!
# Curves in a Lie group with a prescribed left-trivialized derivative

For a real Lie group `G` with Lie algebra `𝔤 = GroupLieAlgebra I G`, a curve `g : ℝ → G` has
left-trivialized derivative `ξ : ℝ → 𝔤` on a set `s` of times if at each `t ∈ s` it has a
derivative within `s` whose translate to the identity, `d(L_{(g t)⁻¹})_{g t} (g' t)`, is `ξ t`:
in matrix notation, `g⁻¹ g' = ξ`. Equivalently, `g' t` is the value at `g t` of the
left-invariant vector field of `ξ t`, so that `g` is an integral curve of the time-dependent
vector field `(t, x) ↦ dL_x (ξ t)`.

## Main definitions

* `SymplecticGeometry.HasLeftTrivializedDerivOn g ξ s`: the curve `g` has left-trivialized
  derivative `ξ` on `s`.

## Main results

* `SymplecticGeometry.hasLeftTrivializedDerivOn_iff_of_isOpen`,
  `SymplecticGeometry.hasLeftTrivializedDerivOn_univ_iff`: on an open set, the condition with the
  derivative at each point.
* `SymplecticGeometry.hasLeftTrivializedDerivOn_iff`: the condition in terms of Mathlib's
  `mulInvariantVectorField`.
* `SymplecticGeometry.hasLeftTrivializedDerivOn_of_mdifferentiableOn`: a curve differentiable
  within `s` on `s` has as left-trivialized derivative its velocity translated to the identity.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.continuousOn`: such a curve is continuous on `s`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.mdifferentiableAt`,
  `SymplecticGeometry.HasLeftTrivializedDerivOn.mfderiv_inv_mul_curveVelocity`: at a time of which
  `s` is a neighbourhood, the curve is differentiable, and its velocity translated to the identity
  is `ξ t`.
* `SymplecticGeometry.hasLeftTrivializedDerivOn_mulInvariantExp_smul`: the one-parameter subgroup
  `t ↦ exp (t • v)` has constant left-trivialized derivative `v`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.const_mul`: left translates `t ↦ a * g t` of
  such a curve have the same left-trivialized derivative.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.const_mul_comp_inv_smul`: the same for a
  derivative `F ((g t)⁻¹ • a⁻¹ • p)` read off along an orbit, which becomes `F ((a * g t)⁻¹ • p)`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.mul`: the product rule, with left-trivialized
  derivative `Ad((h t)⁻¹) (ξ t) + η t` for `t ↦ g t * h t`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.piecewise`: two such curves on open sets with a
  preconnected intersection, agreeing at one of its points, glue to one on the union.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.eqOn`: two curves with the same left-trivialized
  derivative on a preconnected set that agree at one of its points agree on it. Neither
  continuity of `ξ` nor completeness of the model is needed.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.hasMFDerivWithinAt_inv_smul`,
  `SymplecticGeometry.HasLeftTrivializedDerivOn.hasMFDerivWithinAt_inv_smul_of_contMDiffSMul`:
  for an action of `G` on `M` and `p : M`, the orbit curve `t ↦ (g t)⁻¹ • p` has derivative
  `-ξ_M((g t)⁻¹ • p)`: in matrix notation, if `g⁻¹ g' = ξ`, then `y = g⁻¹ p` solves
  `y' = -X_ξ(y)`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.hasMFDerivWithinAt_smul_of_hasMFDerivWithinAt`,
  `SymplecticGeometry.HasLeftTrivializedDerivOn.hasMFDerivWithinAt_smul`: for a smooth action and
  a curve `y` in `M` with derivative `w`, the curve `t ↦ g t • y t` has derivative
  `d(g t • ·)_{y t} (ξ_M (y t) + w)`; for a fixed point `p`, `d(g t • ·)_p (ξ_M p)`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.fundamentalVectorField_add_eq_zero_of_smul_eq`:
  hence, if `g t • y t` is constant on `s`, then `ξ_M (y t) + w = 0`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.smul_eq_smul_of_fundamentalVectorField_eq_zero`,
  `SymplecticGeometry.HasLeftTrivializedDerivOn.mem_ambientConnectedComponentOfOne_stabilizer`:
  if the fundamental vector field of every `ξ t` vanishes at `x`, then `t ↦ g t • x` is constant
  on a preconnected `s`, and a curve through `1` stays in the identity component of the
  stabilizer of `x`.

## Implementation notes

The derivative is taken within `s`, as in Mathlib's `IsMIntegralCurveOn`; on an open set, and in
particular on `Set.univ`, this is the derivative at each point.

The gluing lemma `piecewise` adapts the proof of Mathlib's `isMIntegralCurveOn_piecewise` from
intervals to open sets, with `eqOn` in place of the uniqueness of integral curves.

The proof of `const_mul` follows that of Tau Ceti's `IsMIntegralCurveOn.map_of_mfderiv_eq`, with
Tau Ceti's `mfderiv_mul_left_mulInvariantVectorField` for the vector fields; so does the private
step that translates a curve to pass through `1`.

For uniqueness, at a time `t` both curves are first translated to pass through `1`, as
`φ u = (g t)⁻¹ * g u` and `ψ u = (h t)⁻¹ * h u`; both then have derivative `ξ t` at `t`. So
`u ↦ φ u * (ψ u)⁻¹` has derivative `ξ t - ξ t = 0` at `t`
(`HasMFDerivWithinAt.mul_inv_of_eq_one`, from Tau Ceti's derivatives of multiplication and
inversion at the identity), and so has its translate `u ↦ g u * (h u)⁻¹`. A curve whose
derivative vanishes on a preconnected subset of `ℝ` is constant on it
(`Convex.apply_eq_of_hasMFDerivWithinAt_zero`).

The derivative of the orbit curve is the chain rule along `g`, with the derivative of
`h ↦ h⁻¹ • p` from `TauCeti.mfderiv_inv_smul_apply`. For the curve `t ↦ g t • y t`, the
derivative of the action `G × M → M` is the sum of its two partial derivatives
(`mfderiv_prod_eq_add_apply`), and Tau Ceti's `mfderiv_smul_mulInvariantVectorField` gives the
one along `G` on the left-invariant vector field. The product rule follows the same pattern for
the multiplication `G × G → G`, translated back to the identity by
`TauCeti.Lie.mfderiv_inv_mul_mfderiv_mul_right` and `TauCeti.Lie.mfderiv_inv_mul_mfderiv_mul_left`.
-/

public section

open Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- A curve `g : ℝ → G` in a Lie group **has left-trivialized derivative** `ξ : ℝ → 𝔤` on a set
`s` of times if, at each `t ∈ s`, it has a derivative `v` within `s` such that
`d(L_{(g t)⁻¹})_{g t} v = ξ t`. -/
def HasLeftTrivializedDerivOn (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ v : TangentSpace I (g t),
    HasMFDerivWithinAt 𝓘(ℝ) I g s t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧
      mfderiv I I ((g t)⁻¹ * ·) (g t) v = ξ t

variable {g h : ℝ → G} {ξ : ℝ → GroupLieAlgebra I G} {s : Set ℝ}

/-- The definition of `HasLeftTrivializedDerivOn`. -/
theorem hasLeftTrivializedDerivOn_def :
    HasLeftTrivializedDerivOn g ξ s ↔ ∀ t ∈ s, ∃ v : TangentSpace I (g t),
      HasMFDerivWithinAt 𝓘(ℝ) I g s t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧
        mfderiv I I ((g t)⁻¹ * ·) (g t) v = ξ t :=
  Iff.rfl

/-- On an open set of times, the condition takes the derivative at each point instead of the
derivative within the set. -/
theorem hasLeftTrivializedDerivOn_iff_of_isOpen (hs : IsOpen s) :
    HasLeftTrivializedDerivOn g ξ s ↔ ∀ t ∈ s, ∃ v : TangentSpace I (g t),
      HasMFDerivAt 𝓘(ℝ) I g t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧
        mfderiv I I ((g t)⁻¹ * ·) (g t) v = ξ t :=
  forall₂_congr fun _ ht ↦ exists_congr fun _ ↦ and_congr_left' ⟨fun h ↦
    h.hasMFDerivAt (hs.mem_nhds ht), HasMFDerivAt.hasMFDerivWithinAt⟩

/-- On all times, the condition takes the derivative at each time. -/
theorem hasLeftTrivializedDerivOn_univ_iff :
    HasLeftTrivializedDerivOn g ξ univ ↔ ∀ t, ∃ v : TangentSpace I (g t),
      HasMFDerivAt 𝓘(ℝ) I g t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧
        mfderiv I I ((g t)⁻¹ * ·) (g t) v = ξ t := by
  simp [hasLeftTrivializedDerivOn_iff_of_isOpen isOpen_univ]

/-- A curve has left-trivialized derivative `ξ` on `s` if and only if, at each `t ∈ s`, its
derivative within `s` is the value at `g t` of the left-invariant vector field of `ξ t`. -/
theorem hasLeftTrivializedDerivOn_iff [ContMDiffMul I 1 G] :
    HasLeftTrivializedDerivOn g ξ s ↔ ∀ t ∈ s, HasMFDerivWithinAt 𝓘(ℝ) I g s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (ξ t) (g t))) := by
  refine ⟨fun hg t ht ↦ ?_, fun hg t ht ↦
    ⟨_, hg t ht, mfderiv_inv_mul_mulInvariantVectorField _ _⟩⟩
  obtain ⟨v, hgv, hv⟩ := hg t ht
  obtain rfl := (mfderiv_inv_mul_injective (g t)
    ((mfderiv_inv_mul_mulInvariantVectorField _ _).trans hv.symm)).symm
  exact hgv

/-- The condition on a set implies it on every subset. -/
theorem HasLeftTrivializedDerivOn.mono (hg : HasLeftTrivializedDerivOn g ξ s) {s' : Set ℝ}
    (hs' : s' ⊆ s) : HasLeftTrivializedDerivOn g ξ s' := fun t ht ↦
  let ⟨v, hgv, hv⟩ := hg t (hs' ht)
  ⟨v, hgv.mono hs', hv⟩

/-- A curve that is differentiable within `s` at each point of `s` has a left-trivialized
derivative on `s`: at `t`, the velocity `mfderivWithin 𝓘(ℝ) I g s t (1 : ℝ)` translated to the
identity by `(g t)⁻¹`. -/
theorem hasLeftTrivializedDerivOn_of_mdifferentiableOn (hg : MDifferentiableOn 𝓘(ℝ) I g s) :
    HasLeftTrivializedDerivOn (I := I) g
      (fun t ↦ mfderiv I I ((g t)⁻¹ * ·) (g t) (mfderivWithin 𝓘(ℝ) I g s t (1 : ℝ))) s :=
  fun t ht ↦ ⟨mfderivWithin 𝓘(ℝ) I g s t (1 : ℝ), (hg t ht).hasMFDerivWithinAt.congr_mfderiv <| by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (ContinuousLinearMap.toSpanSingleton_apply_map_one ℝ _).symm, rfl⟩

/-- Left translation preserves the left-trivialized derivative: if `g` has left-trivialized
derivative `ξ` on `s`, so has `t ↦ a * g t`. -/
theorem HasLeftTrivializedDerivOn.const_mul [ContMDiffMul I 1 G]
    (hg : HasLeftTrivializedDerivOn g ξ s) (a : G) :
    HasLeftTrivializedDerivOn (fun t ↦ a * g t) ξ s := by
  rw [hasLeftTrivializedDerivOn_iff] at hg ⊢
  intro t ht
  have hder : (mfderiv I I (a * ·) (g t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (ξ t) (g t))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (ξ t) (a * g t)) := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.comp_toSpanSingleton, mfderiv_mul_left_mulInvariantVectorField]
  exact (mdifferentiableAt_mul_left.hasMFDerivAt.comp_hasMFDerivWithinAt t (hg t ht)).congr_mfderiv
    hder

/-- Left translation of a curve whose left-trivialized derivative is read off along an orbit:
for an action of `G` on `X`, `F : X → 𝔤`, `a : G` and `p : X`, if `g` has left-trivialized
derivative `F ((g t)⁻¹ • a⁻¹ • p)` on `s`, then `t ↦ a * g t` has left-trivialized derivative
`F ((a * g t)⁻¹ • p)` on `s`. -/
theorem HasLeftTrivializedDerivOn.const_mul_comp_inv_smul [ContMDiffMul I 1 G] {X : Type*}
    [MulAction G X] {F : X → GroupLieAlgebra I G} {a : G} {p : X}
    (hg : HasLeftTrivializedDerivOn g (fun t ↦ F ((g t)⁻¹ • a⁻¹ • p)) s) :
    HasLeftTrivializedDerivOn (fun t ↦ a * g t) (fun t ↦ F ((a * g t)⁻¹ • p)) s := by
  simp only [mul_inv_rev, mul_smul]
  exact hg.const_mul a

/-- **The product rule.** If `g` and `h` have left-trivialized derivatives `ξ` and `η` on `s`,
then `t ↦ g t * h t` has left-trivialized derivative `Ad((h t)⁻¹) (ξ t) + η t` on `s`; in matrix
notation, `(gh)⁻¹(gh)' = Ad_{h⁻¹}(g⁻¹g') + h⁻¹h'`. -/
theorem HasLeftTrivializedDerivOn.mul [LieGroup I 1 G] {η : ℝ → GroupLieAlgebra I G}
    (hg : HasLeftTrivializedDerivOn g ξ s) (hh : HasLeftTrivializedDerivOn h η s) :
    HasLeftTrivializedDerivOn (fun t ↦ g t * h t)
      (fun t ↦ Lie.adjointContinuousLinearMap (I := I) (h t)⁻¹ (ξ t) + η t) s := by
  intro t ht
  obtain ⟨v, hgv, hv⟩ := hg t ht
  obtain ⟨w, hhw, hw⟩ := hh t ht
  have hmul : MDifferentiableAt (I.prod I) I (fun q : G × G ↦ q.1 * q.2) (g t, h t) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  refine ⟨mfderiv I I (· * h t) (g t) v + mfderiv I I (g t * ·) (h t) w,
    (hmul.hasMFDerivAt.comp_hasMFDerivWithinAt t (hgv.prodMk hhw)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_), ?_⟩
  · -- At `1`, the composite sends `1` to `1 • (v, w)`; the tangent spaces involved are model
    -- spaces, which the elaborated terms do not show, so the goal is restated.
    change mfderiv (I.prod I) I (fun q : G × G ↦ q.1 * q.2) (g t, h t) ((1 : ℝ) • (v, w)) =
      (1 : ℝ) • (mfderiv I I (· * h t) (g t) v + mfderiv I I (g t * ·) (h t) w)
    rw [one_smul, one_smul]
    exact mfderiv_prod_eq_add_apply hmul
  · rw [map_add, Lie.mfderiv_inv_mul_mfderiv_mul_right, Lie.mfderiv_inv_mul_mfderiv_mul_left, hv,
      hw]
    -- The left side is a sum in the tangent space at `(g t * h t)⁻¹ * (g t * h t)`, the right
    -- side one in the Lie algebra: both are the model space `E`.
    rfl

/-- The one-parameter subgroup `t ↦ exp (t • v)` has the constant left-trivialized derivative
`v` at every time. -/
theorem hasLeftTrivializedDerivOn_mulInvariantExp_smul [CompleteSpace E]
    [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
    (v : GroupLieAlgebra I G) :
    HasLeftTrivializedDerivOn (fun t : ℝ ↦ mulInvariantExp (I := I) (t • v)) (fun _ ↦ v) univ :=
  have : LieGroup I 1 G := LieGroup.of_le (n := minSmoothness ℝ 3) (by norm_num)
  hasLeftTrivializedDerivOn_iff.2 fun t _ ↦
    (hasMFDerivAt_mulInvariantExp_smul v t).hasMFDerivWithinAt

/-- Translated to pass through `1` at `t`, a curve with left-trivialized derivative `ξ` has
derivative `ξ t` there. -/
private theorem HasLeftTrivializedDerivOn.hasMFDerivWithinAt_inv_mul [ContMDiffMul I 1 G]
    (hg : HasLeftTrivializedDerivOn g ξ s) {t : ℝ} (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ) I (fun u ↦ (g t)⁻¹ * g u) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ t)) := by
  obtain ⟨v, hgv, hv⟩ := hg t ht
  have hder : (mfderiv I I ((g t)⁻¹ * ·) (g t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (ξ t) := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.comp_toSpanSingleton, hv]
    -- The two sides differ only in the tangent space, at `(g t)⁻¹ * g t` or at `1`, that is the
    -- codomain; both are the model space.
    rfl
  exact (mdifferentiableAt_mul_left.hasMFDerivAt.comp_hasMFDerivWithinAt t hgv).congr_mfderiv hder

/-- **Uniqueness.** Two curves with the same left-trivialized derivative on a preconnected set
`s` of times that agree at one point of `s` agree on all of `s`. -/
theorem HasLeftTrivializedDerivOn.eqOn [LieGroup I 1 G] (hg : HasLeftTrivializedDerivOn g ξ s)
    (hh : HasLeftTrivializedDerivOn h ξ s) (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h₀ : g t₀ = h t₀) : EqOn g h s := by
  have hk (t : ℝ) (ht : t ∈ s) :
      HasMFDerivWithinAt 𝓘(ℝ) I (fun u ↦ g u * (h u)⁻¹) s t 0 := by
    have hm := (hg.hasMFDerivWithinAt_inv_mul ht).mul_inv_of_eq_one
      (hh.hasMFDerivWithinAt_inv_mul ht) (inv_mul_cancel _) (inv_mul_cancel _)
      |>.congr_mfderiv (sub_self _)
    have hL := ((contMDiff_mul_left.mul contMDiff_const :
      ContMDiff I I 1 fun x : G ↦ g t * x * (h t)⁻¹).mdifferentiableAt
        one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt t hm
    rw [ContinuousLinearMap.comp_zero] at hL
    convert hL using 1
    · funext u
      simp [mul_assoc]
    -- Both sides are the zero map, into the tangent spaces at the two equal base points.
    · rfl
  intro t ht
  have := hs.convex.apply_eq_of_hasMFDerivWithinAt_zero hk ht ht₀
  rwa [h₀, mul_inv_cancel, mul_inv_eq_one] at this

/-- A curve that agrees on `s` with a curve of left-trivialized derivative `ξ` on `s` has
left-trivialized derivative `ξ` on `s`. -/
theorem HasLeftTrivializedDerivOn.congr (hg : HasLeftTrivializedDerivOn g ξ s) {f : ℝ → G}
    (hfg : EqOn f g s) : HasLeftTrivializedDerivOn f ξ s := by
  intro t ht
  obtain ⟨v, hgv, hv⟩ := hg t ht
  refine ⟨v, (hgv.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hfg)
    (hfg ht)).congr_mfderiv ?_, by rw [hfg ht]; exact hv⟩
  -- `tangentSpaceCast` between the tangent spaces at the equal points `g t` and `f t` is the
  -- identity of the model space.
  ext
  rfl

/-- A curve with left-trivialized derivative on `s` is continuous on `s`. -/
theorem HasLeftTrivializedDerivOn.continuousOn (hg : HasLeftTrivializedDerivOn g ξ s) :
    ContinuousOn g s := fun t ht ↦
  let ⟨_, hgv, _⟩ := hg t ht
  hgv.continuousWithinAt

/-- At a time `t` of which `s` is a neighbourhood, a curve with left-trivialized derivative on
`s` is differentiable. -/
theorem HasLeftTrivializedDerivOn.mdifferentiableAt (hg : HasLeftTrivializedDerivOn g ξ s)
    {t : ℝ} (hs : s ∈ 𝓝 t) : MDifferentiableAt 𝓘(ℝ) I g t :=
  let ⟨_, hgv, _⟩ := hg t (mem_of_mem_nhds hs)
  (hgv.hasMFDerivAt hs).mdifferentiableAt

/-- At a time `t` of which `s` is a neighbourhood, the velocity `Manifold.curveVelocity I g t` of
a curve with left-trivialized derivative `ξ` on `s`, translated to the identity, is `ξ t`. -/
theorem HasLeftTrivializedDerivOn.mfderiv_inv_mul_curveVelocity
    (hg : HasLeftTrivializedDerivOn g ξ s) {t : ℝ} (hs : s ∈ 𝓝 t) :
    mfderiv I I ((g t)⁻¹ * ·) (g t) (Manifold.curveVelocity I g t) = ξ t := by
  obtain ⟨v, hgv, hv⟩ := hg t (mem_of_mem_nhds hs)
  rw [← Manifold.curveVelocityWithin_of_mem_nhds hs,
    Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hgv (uniqueDiffWithinAt_of_mem_nhds hs),
    hv]

/-- On a union of two open sets, the condition holds if it holds on each of them. -/
theorem HasLeftTrivializedDerivOn.union_of_isOpen {s' : Set ℝ}
    (hg : HasLeftTrivializedDerivOn g ξ s) (hg' : HasLeftTrivializedDerivOn g ξ s')
    (hs : IsOpen s) (hs' : IsOpen s') :
    HasLeftTrivializedDerivOn g ξ (s ∪ s') := by
  rw [hasLeftTrivializedDerivOn_iff_of_isOpen hs] at hg
  rw [hasLeftTrivializedDerivOn_iff_of_isOpen hs'] at hg'
  rw [hasLeftTrivializedDerivOn_iff_of_isOpen (hs.union hs')]
  rintro t (ht | ht)
  exacts [hg t ht, hg' t ht]

/-- **Gluing.** Let `g` and `h` have left-trivialized derivative `ξ` on open sets `s` and `s'`
whose intersection is preconnected, and agree at a point of it. Then the curve equal to `g` on
`s` and to `h` elsewhere has left-trivialized derivative `ξ` on `s ∪ s'`. -/
theorem HasLeftTrivializedDerivOn.piecewise [LieGroup I 1 G] {s' : Set ℝ}
    [∀ t, Decidable (t ∈ s)] (hg : HasLeftTrivializedDerivOn g ξ s)
    (hh : HasLeftTrivializedDerivOn h ξ s') (hs : IsOpen s) (hs' : IsOpen s')
    (hss' : IsPreconnected (s ∩ s')) {t₀ : ℝ} (ht₀ : t₀ ∈ s ∩ s') (h₀ : g t₀ = h t₀) :
    HasLeftTrivializedDerivOn (s.piecewise g h) ξ (s ∪ s') := by
  have hgh := (hg.mono inter_subset_left).eqOn (hh.mono inter_subset_right) hss' ht₀ h₀
  refine (hg.congr (piecewise_eqOn s g h)).union_of_isOpen (hh.congr fun t ht ↦ ?_) hs hs'
  by_cases hts : t ∈ s
  · rw [piecewise_eq_of_mem _ _ _ hts]
    exact hgh ⟨hts, ht⟩
  · exact piecewise_eq_of_notMem _ _ _ hts

section InvSMul

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] {p : M}

/-- **The orbit curve.** If `g` has left-trivialized derivative `ξ` on `s` and `h ↦ h⁻¹ • p` is
differentiable at `g t`, for `t ∈ s`, then the curve `u ↦ (g u)⁻¹ • p` has derivative within `s`
at `t` equal to `-ξ_M((g t)⁻¹ • p)`, minus the fundamental vector field of `ξ t`. -/
theorem HasLeftTrivializedDerivOn.hasMFDerivWithinAt_inv_smul [LieGroup I 1 G]
    (hg : HasLeftTrivializedDerivOn g ξ s) {t : ℝ} (ht : t ∈ s)
    (hp : MDifferentiableAt I I' (fun h : G ↦ h⁻¹ • p) (g t)) :
    HasMFDerivWithinAt 𝓘(ℝ) I' (fun u ↦ (g u)⁻¹ • p) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-fundamentalVectorField (I := I) (G := G) I' (ξ t) ((g t)⁻¹ • p))) := by
  obtain ⟨v, hgv, hv⟩ := hg t ht
  refine (hp.hasMFDerivAt.comp_hasMFDerivWithinAt t hgv).congr_mfderiv ?_
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  exact (ContinuousLinearMap.comp_toSpanSingleton (R₁ := ℝ)
    (mfderiv I I' (fun h : G ↦ h⁻¹ • p) (g t)) v).trans (by rw [mfderiv_inv_smul_apply, hv])

/-- **The orbit curve, for a smooth action.** If `g` has left-trivialized derivative `ξ` on `s`
and `G` acts smoothly on `M`, then for `t ∈ s` the curve `u ↦ (g u)⁻¹ • p` has derivative within
`s` at `t` equal to `-ξ_M((g t)⁻¹ • p)`. -/
theorem HasLeftTrivializedDerivOn.hasMFDerivWithinAt_inv_smul_of_contMDiffSMul [LieGroup I 1 G]
    [ContMDiffSMul I I' 1 G M] (hg : HasLeftTrivializedDerivOn g ξ s) {t : ℝ} (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ) I' (fun u ↦ (g u)⁻¹ • p) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-fundamentalVectorField (I := I) (G := G) I' (ξ t) ((g t)⁻¹ • p))) :=
  hg.hasMFDerivWithinAt_inv_smul ht <|
    ((ContMDiffSMul.contMDiff_smul_const p).comp (contMDiff_inv I 1)).mdifferentiableAt
      one_ne_zero

/-- **The orbit curve of a moving point.** If `g` has left-trivialized derivative `ξ` on `s`, `G`
acts smoothly on `M`, and `y : ℝ → M` has derivative `w` within `s` at `t ∈ s`, then the curve
`u ↦ g u • y u` has derivative within `s` at `t` equal to `d(g t • ·)_{y t} (ξ_M (y t) + w)`,
the image under the action of `g t` of the fundamental vector field of `ξ t` at `y t` plus `w`. -/
theorem HasLeftTrivializedDerivOn.hasMFDerivWithinAt_smul_of_hasMFDerivWithinAt [LieGroup I 1 G]
    [ContMDiffSMul I I' 1 G M] {y : ℝ → M} (hg : HasLeftTrivializedDerivOn g ξ s) {t : ℝ}
    (ht : t ∈ s) {w : TangentSpace I' (y t)}
    (hy : HasMFDerivWithinAt 𝓘(ℝ) I' y s t ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    HasMFDerivWithinAt 𝓘(ℝ) I' (fun u ↦ g u • y u) s t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv I' I' (g t • ·) (y t)
        (fundamentalVectorField (I := I) (G := G) I' (ξ t) (y t) + w))) := by
  have hsmul : MDifferentiableAt (I.prod I') I' (fun q : G × M ↦ q.1 • q.2) (g t, y t) :=
    (ContMDiffSMul.contMDiff_smul : ContMDiff (I.prod I') I' 1 fun q : G × M ↦ q.1 • q.2
      ).mdifferentiableAt one_ne_zero
  refine (hsmul.hasMFDerivAt.comp_hasMFDerivWithinAt t
    ((hasLeftTrivializedDerivOn_iff.1 hg t ht).prodMk hy)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
  -- As in `HasLeftTrivializedDerivOn.mul`, the composite at `1`, restated on model spaces.
  change mfderiv (I.prod I') I' (fun q : G × M ↦ q.1 • q.2) (g t, y t)
      ((1 : ℝ) • ((mulInvariantVectorField (ξ t) (g t), w) : TangentSpace (I.prod I') (g t, y t))) =
    (1 : ℝ) • mfderiv I' I' (g t • ·) (y t)
      (fundamentalVectorField (I := I) (G := G) I' (ξ t) (y t) + w)
  rw [one_smul, one_smul, map_add]
  refine (mfderiv_prod_eq_add_apply hsmul).trans ?_
  exact congrArg (· + _) (mfderiv_smul_mulInvariantVectorField (ξ t) (g t) (y t))

/-- **The forward orbit curve.** If `g` has left-trivialized derivative `ξ` on `s` and `G` acts
smoothly on `M`, then for `t ∈ s` the curve `u ↦ g u • p` has derivative within `s` at `t` equal
to `d(g t • ·)_p (ξ_M p)`, the image under the action of `g t` of the fundamental vector field of
`ξ t` at `p`. -/
theorem HasLeftTrivializedDerivOn.hasMFDerivWithinAt_smul [LieGroup I 1 G]
    [ContMDiffSMul I I' 1 G M] (hg : HasLeftTrivializedDerivOn g ξ s) {t : ℝ} (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ) I' (fun u ↦ g u • p) s t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv I' I' (g t • ·) p (fundamentalVectorField (I := I) (G := G) I' (ξ t) p))) := by
  have hp : HasMFDerivWithinAt 𝓘(ℝ) I' (fun _ ↦ p) s t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (0 : TangentSpace I' p)) := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.toSpanSingleton_zero]
    exact hasMFDerivWithinAt_const p s t
  simpa only [add_zero] using hg.hasMFDerivWithinAt_smul_of_hasMFDerivWithinAt ht hp

/-- **Differentiating a constant orbit curve.** If `g` has left-trivialized derivative `ξ` on `s`,
`G` acts smoothly on `M`, `y : ℝ → M` has derivative `w` within `s` at `t ∈ s`, where `s` has
unique derivatives, and `g u • y u` is constant for `u ∈ s`, then `ξ_M (y t) + w = 0`. -/
theorem HasLeftTrivializedDerivOn.fundamentalVectorField_add_eq_zero_of_smul_eq
    [LieGroup I 1 G] [ContMDiffSMul I I' 1 G M] {y : ℝ → M} (hg : HasLeftTrivializedDerivOn g ξ s)
    {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t) {w : TangentSpace I' (y t)}
    (hy : HasMFDerivWithinAt 𝓘(ℝ) I' y s t ((1 : ℝ →L[ℝ] ℝ).smulRight w)) {q : M}
    (hq : ∀ u ∈ s, g u • y u = q) :
    fundamentalVectorField (I := I) (G := G) I' (ξ t) (y t) + w = 0 := by
  have h₀ : HasMFDerivWithinAt 𝓘(ℝ) I' (fun u ↦ g u • y u) s t 0 :=
    (hasMFDerivWithinAt_const q s t).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hq)
      (hq t ht)
  have h := congrArg (· 1) ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs).eq
    (hg.hasMFDerivWithinAt_smul_of_hasMFDerivWithinAt ht hy) h₀)
  -- Both sides evaluated at `1`, restated on the model space.
  change (1 : ℝ) • mfderiv I' I' (g t • ·) (y t)
    (fundamentalVectorField (I := I) (G := G) I' (ξ t) (y t) + w) = 0 at h
  rw [one_smul] at h
  have := ContMDiffSMul.contMDiffConstSMul (I := I) (I' := I') (n := 1) (G := G) (M := M)
  exact ContMDiffConstSMul.injective_mfderiv_const_smul (I := I') one_ne_zero (g t) (y t)
    (h.trans (map_zero _).symm)

end InvSMul

section Isotropy

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' 1 M] [MulAction G M] [LieGroup I 1 G] [ContMDiffSMul I I' 1 G M] {x : M}

/-- **Curves along the isotropy algebra.** For a `C¹` action of `G` on `M`, if `g` has
left-trivialized derivative `ξ` on a preconnected set `s` of times and the fundamental vector
field of each `ξ t`, `t ∈ s`, vanishes at `x`, then `t ↦ g t • x` is constant on `s`. -/
theorem HasLeftTrivializedDerivOn.smul_eq_smul_of_fundamentalVectorField_eq_zero
    (hg : HasLeftTrivializedDerivOn g ξ s) (hs : IsPreconnected s)
    (hξ : ∀ t ∈ s, fundamentalVectorField (I := I) (G := G) I' (ξ t) x = 0) {t t₀ : ℝ}
    (ht : t ∈ s) (ht₀ : t₀ ∈ s) : g t • x = g t₀ • x := by
  -- The derivative of `u ↦ g u • x` at `t` is the image of `X_{ξ t} x = 0`.
  have hd (t : ℝ) (ht : t ∈ s) : HasMFDerivWithinAt 𝓘(ℝ) I' (fun u ↦ g u • x) s t 0 := by
    refine (hg.hasMFDerivWithinAt_smul ht).congr_mfderiv ?_
    rw [hξ t ht, map_zero, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact ContinuousLinearMap.toSpanSingleton_zero ℝ
  exact hs.convex.apply_eq_of_hasMFDerivWithinAt_zero hd ht ht₀

/-- **Curves along the isotropy algebra stay in the identity component of the stabilizer.** For
a `C¹` action of `G` on `M`, if `g` has left-trivialized derivative `ξ` on a preconnected set `s`
of times, passes through `1` at some `t₀ ∈ s`, and the fundamental vector field of each `ξ t`,
`t ∈ s`, vanishes at `x`, then `g t` lies in the identity component of the stabilizer of `x` for
every `t ∈ s`. -/
theorem HasLeftTrivializedDerivOn.mem_ambientConnectedComponentOfOne_stabilizer
    [IsTopologicalGroup G] (hg : HasLeftTrivializedDerivOn g ξ s) (hs : IsPreconnected s)
    (hξ : ∀ t ∈ s, fundamentalVectorField (I := I) (G := G) I' (ξ t) x = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) (h₀ : g t₀ = 1) {t : ℝ} (ht : t ∈ s) :
    g t ∈ (MulAction.stabilizer G x).ambientConnectedComponentOfOne := by
  have hmaps : MapsTo g s (MulAction.stabilizer G x) := fun u hu ↦ by
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      hg.smul_eq_smul_of_fundamentalVectorField_eq_zero hs hξ hu ht₀, h₀, one_smul]
  rw [← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne, ← h₀]
  exact (hs.image g hg.continuousOn).subset_connectedComponentIn (mem_image_of_mem g ht₀)
    hmaps.image_subset (mem_image_of_mem g ht)

end Isotropy

end SymplecticGeometry

end
