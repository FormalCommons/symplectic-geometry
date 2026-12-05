/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Order.Sublevel
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Rescale
import SymplecticGeometry.Analysis.Calculus.ConvexBlowUp
import SymplecticGeometry.Geometry.Manifold.Flow.TimeChange
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Topology.Maps.Proper
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import SymplecticGeometry.Geometry.Symplectic.Liouville.TimeChange
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Attachment
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Rescale

/-!
# The end of a Weinstein manifold without critical points

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, with flow `Φ`, whose
critical points all lie in `{f < l}`, and let `κ : ℝ → ℝ` be smooth on `(-∞, c)` and the identity
on `(-∞, l]`, with `κ'` nondecreasing on `(-∞, c)` (that is, `κ` convex there) and `κ' → ∞` at
`c` from the left, such as the reparametrization of
`SymplecticGeometry.exists_contDiffOn_Iio_tendsto_atTop`. On the open sublevel `O_c = {f < c}`
put `τ = log (κ' ∘ f)`. This file shows that the time change `x ↦ Φ (τ x) x` is a smooth
diffeomorphism from `O_c` onto `M`, the identity on `{f ≤ l}`, which pulls the Liouville form
`λ = ι_X ω` back to `(κ' ∘ f) • λ` on `O_c`, since `e ^ τ = κ' ∘ f`.
When the Weinstein structure is also a Stein structure for an almost complex structure `J` on an
open set containing `{f < c}`, it then shows that pulling `J` back along the inverse of this
diffeomorphism gives a Stein structure on all of `M` with the same `ω` and `X` and the function
`κ ∘ f` read through the inverse, and that the pulled-back structure agrees with `J` on
`{f ≤ l}`. Finally, the straight line from `f` to that function, with `ω` and `X` fixed, is a
Weinstein homotopy that ends at a Stein structure on all of `M`.

The diffeomorphism is `TauCeti.globalFlowTimeChangeOpensDiffeomorph`; this file checks its
hypotheses.
* `κ'` equals `1` on `(-∞, l]`, so `κ' ≥ 1` and `τ ≥ 0` on `O_c`; and `τ` is nondecreasing along
  each orbit inside `O_c`, as `f` is and `κ'` is on `(-∞, c)`.
* `0 < 1 + dτ(X)` on `O_c`, since `dτ(X)` is the derivative of `τ` along the orbit, which is
  nonnegative as `τ` is nondecreasing there.
* Along the orbit of `x`, the times `s` with `Φ s x ∈ O_c` form a lower set, since `f` is
  monotone along orbits. It is not empty: the backward orbit of every point enters `{f < c}`
  (`SymplecticGeometry.IsWeinsteinStructure.exists_flow_apply_neg`, as no critical point lies in
  `f ⁻¹' Icc l (f x)`).
* The reparametrization `s ↦ s + τ (Φ s x)` maps these times onto `ℝ`. Going backwards it is at
  most `s + τ (Φ s₀ x)`, which tends to `-∞`. Going forwards, if it stayed below some `y`, then
  `κ'` would stay bounded along the orbit, so the orbit would stay below a level `c' < c` and in
  `O_c` for all later times, where the reparametrization is at least `s` since `τ ≥ 0`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.one_add_mvfderiv_log_deriv_comp_pos` and
  `SymplecticGeometry.IsWeinsteinStructure.surjOn_add_log_deriv_comp_flow`: the hypotheses of the
  time change on `0 < 1 + dτ(X)` and on the reparametrizations of the orbits.
* `SymplecticGeometry.IsWeinsteinStructure.sublevelTimeChangeDiffeomorph`: the time change, as a
  smooth diffeomorphism from `{f < c}` onto `M`, with its value
  (`SymplecticGeometry.IsWeinsteinStructure.sublevelTimeChangeDiffeomorph_apply`).
* `SymplecticGeometry.IsWeinsteinStructure.sublevelTimeChangeDiffeomorph_apply_of_le` and
  `SymplecticGeometry.IsWeinsteinStructure.coe_sublevelTimeChangeDiffeomorph_symm_apply_of_le`:
  it and its inverse are the identity on `{f ≤ l}`.
* `SymplecticGeometry.IsWeinsteinStructure.mfderiv_sublevelTimeChangeDiffeomorph_apply_of_le`: its
  differential is the identity at each point of `{f ≤ l}`, where `τ` and `dτ` vanish.
* `SymplecticGeometry.IsWeinsteinStructure.mpullback_flow_log_deriv_comp_apply`: the time change
  pulls `λ = ι_X ω` back to `(κ' ∘ f) • λ` on `{f < c}`.
* `SymplecticGeometry.IsWeinsteinStructure.mpullback_sublevelTimeChangeDiffeomorph_eq_rescaledForm`
  and
  `SymplecticGeometry.IsWeinsteinStructure.mpullback_sublevelTimeChangeDiffeomorph_eq_rescaledField`
  say that, with `h = κ' ∘ f` on `{f < c}`, the diffeomorphism pulls `ω` back to the rescaled form
  `d(h λ)` and `X` back to the rescaled field `(h / (h + dh(X))) X`
  (`SymplecticGeometry.rescaledForm`, `SymplecticGeometry.rescaledField`). The first follows from
  the pullback of `λ`, as pullback commutes with `d`. For the second, the differential of the
  time change sends `X x` to `(1 + dτ(X x)) X` at the image point
  (`TauCeti.mfderiv_flowOf_timeChange_apply_self`), so the diffeomorphism pulls `X` back to
  `(1 + dτ(X))⁻¹ X`
  (`SymplecticGeometry.IsWeinsteinStructure.mpullback_sublevelTimeChangeDiffeomorph_apply`), which
  is the rescaled field for `h = exp ∘ τ` (`SymplecticGeometry.rescaledField_exp_comp_apply`).
* `SymplecticGeometry.IsWeinsteinStructure.contMDiff_comp_sublevelTimeChangeDiffeomorph_symm`,
  `SymplecticGeometry.IsWeinsteinStructure.isProperMap_comp_sublevelTimeChangeDiffeomorph_symm`,
  `SymplecticGeometry.IsWeinsteinStructure.bddBelow_range_comp_sublevelTimeChangeDiffeomorph_symm`,
  `SymplecticGeometry.IsWeinsteinStructure.eqOn_comp_sublevelTimeChangeDiffeomorph_symm` and
  `SymplecticGeometry.IsWeinsteinStructure.lt_comp_sublevelTimeChangeDiffeomorph_symm`: the
  function `g = κ ∘ f`, carried from `{f < c}` to `M` by the diffeomorphism, is smooth, proper
  once `κ → ∞` at `c` from the left (`IsProperMap.comp_of_tendsto_nhdsLT`), and bounded below;
  it equals `f` on `{f ≤ l}`, and `l < g` where `l < f`, as `t ≤ κ t` on `(-∞, c)`
  (`SymplecticGeometry.le_apply_of_monotoneOn_deriv`).
* `SymplecticGeometry.IsWeinsteinStructure.isGradientLike_comp_sublevelTimeChangeDiffeomorph_symm`:
  `X` is gradient-like for `κ ∘ f` carried to `M` by the inverse of the time change. The
  pullback of `X` is `(1 + dτ(X))⁻¹ X`, a positive multiple of `X` on `{f < c}`, so it is
  gradient-like for `f` there (`SymplecticGeometry.IsGradientLike.smul`) and then for `κ ∘ f`
  (`SymplecticGeometry.IsGradientLike.comp_of_contDiffOn`, as `κ' ≥ 1`); pulling it back along
  the inverse of the time change gives `X` (`SymplecticGeometry.IsGradientLike.mpullback`).
* `SymplecticGeometry.IsWeinsteinStructure.criticalPoints_comp_sublevelTimeChangeDiffeomorph_symm`:
  that function has the same critical points as `f`, the zeros of `X`.
* `SymplecticGeometry.IsWeinsteinStructure.comp_sublevelTimeChangeDiffeomorph_symm`:
  `(ω, X, g)` is a Weinstein structure once `κ → ∞` at `c` from the left. The form and the field
  are those of `(ω, X, f)`; `g` is generalized Morse
  (`SymplecticGeometry.IsGeneralizedMorse.of_forall_eventuallyEq`) since its critical points lie
  in the open set `{f < l}`, where `g = f`.
* `isSteinStructureOn_top_comp_sublevelTimeChangeDiffeomorph_symm`, in the namespace
  `SymplecticGeometry.IsWeinsteinStructure`:
  if the Weinstein structure is also a Stein structure for `J` on an open set containing
  `{f < c}`, then, for `Ψ` the inverse of the time change followed by the inclusion of `{f < c}`,
  `(Ψ^* J, ω, X, κ ∘ f ∘ Ψ)` is a Stein structure on all of `M`. The proof restricts the Stein
  structure to `{f < c}` (`SymplecticGeometry.IsSteinStructureOn.pullback`), rescales it there by
  `κ` (`SymplecticGeometry.IsSteinStructureOn.rescale_comp`), pulls the result back to `M` along
  the inverse of the time change, and recognizes `ω` and `X` in the pulled-back form and field by
  `mpullback_sublevelTimeChangeDiffeomorph_eq_rescaledForm` and
  `mpullback_sublevelTimeChangeDiffeomorph_eq_rescaledField`.
* `localPullback_sublevelTimeChangeDiffeomorph_symm_toEndomorphism_of_le`, in the same namespace:
  `Ψ^* J` agrees with `J` on `{f ≤ l}`.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_top`:
  for a Weinstein structure that is Stein for `J` near `{f ≤ l}`, with every critical point in
  `{f < l}`, a Weinstein homotopy with the form and the field fixed, from `f` to a function that
  is Stein on all of `M` for an almost complex structure equal to `J` near `{f ≤ a}`, `a < l`.
  It takes a level `c > l` with `{f ≤ c}` inside the Stein region, the reparametrization `κ` of
  `SymplecticGeometry.exists_contDiffOn_Iio_tendsto_atTop` for a level `l'` between `l` and `c`,
  and the straight-line homotopy
  `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_one_sub_mul_add_mul` from `f` to
  the function `κ ∘ f ∘ Ψ` above, whose time-independent barrier is the given sequence `b`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Remark 11.16, for the reparametrization by a convex function blowing up at a level. This file
  is a step of the plan in the maintainer's addendum to the proposal on issue #14209 of this
  repository,
  <https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>.
-/

public section

open Filter Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f) {κ : ℝ → ℝ} {l c : ℝ}
  (hκ : ContDiffOn ℝ (⊤ : ℕ∞) κ (Iio c)) (hκl : ∀ t ≤ l, κ t = t)
  (hmono : MonotoneOn (deriv κ) (Iio c)) (hκc : Tendsto (deriv κ) (𝓝[<] c) atTop)
  (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l)

/-! ### The time `τ = log (κ' ∘ f)` -/

section Time

include hW hκ hκl hmono

omit [T2Space M] in
/-- The time `log (κ' ∘ f)` is smooth on `{f < c}`. -/
theorem contMDiffOn_log_deriv_comp :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ Real.log (deriv κ (f x)))
      (hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c) :=
  ((hκ.deriv_of_isOpen isOpen_Iio (by simp)).log fun _ ht ↦
    (zero_lt_one.trans_le (one_le_deriv_of_monotoneOn_deriv
      (hκ.differentiableOn (by simp)) hκl hmono ht)).ne').contMDiffOn.comp
    hW.isGeneralizedMorse.contMDiff.contMDiffOn fun _ hx ↦ (Continuous.mem_sublevelOpens _).1 hx

omit [T2Space M] in
/-- The time `log (κ' ∘ f)` is differentiable at each point of `{f < c}`. -/
theorem mdifferentiableAt_log_deriv_comp {x : M} (hx : f x < c) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun x ↦ Real.log (deriv κ (f x))) x :=
  ((hW.contMDiffOn_log_deriv_comp hκ hκl hmono).contMDiffAt
    ((hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c).isOpen.mem_nhds
      (Continuous.mem_sublevelOpens _ |>.2 hx))).mdifferentiableAt (by simp)

/-- At each point `y` of `{f < c}`, the time `τ = log (κ' ∘ f)` satisfies `0 < 1 + dτ(X)`:
`dτ(X)` is the derivative of `τ` along the orbit of `y`, where `τ` is nondecreasing, as `f` is
nondecreasing along orbits and `κ'` on `(-∞, c)`. -/
theorem one_add_mvfderiv_log_deriv_comp_pos {y : M} (hy : f y < c) :
    0 < 1 + mvfderiv 𝓘(ℝ, E) (fun x ↦ Real.log (deriv κ (f x))) y (X y) := by
  have h := hW.hasDerivAt_comp_flow (t := 0) (y := y)
    (by rw [Flow.map_zero_apply]; exact hW.mdifferentiableAt_log_deriv_comp hκ hκl hmono hy)
  rw [Flow.map_zero_apply] at h
  have hS : {s | f (hW.flow s y) < c} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (hW.isGeneralizedMorse.contMDiff.continuous.comp
      (hW.isMIntegralCurve_flow y).continuous) continuous_const).mem_nhds
      (show f (hW.flow 0 y) < c by rwa [Flow.map_zero_apply])
  have hm : MonotoneOn (fun s ↦ Real.log (deriv κ (f (hW.flow s y)))) {s | f (hW.flow s y) < c} :=
    fun _ _ _ ht hst ↦ monotoneOn_log_deriv (hκ.differentiableOn (by simp)) hκl hmono
      ((hW.monotone_comp_flow y hst).trans_lt ht) ht (hW.monotone_comp_flow y hst)
  have := h.hasDerivWithinAt.nonneg_of_monotoneOn
    (accPt_iff_frequently_nhdsNE.2 (eventually_nhdsWithin_of_eventually_nhds hS).frequently) hm
  linarith

include hκc in
/-- **The reparametrization of an orbit is onto `ℝ`.** If every critical point of `f` lies in
`{f < l}`, then along the orbit of any `x` the map `s ↦ s + log (κ' (f (Φ s x)))` takes every
real value at some time `s` with `f (Φ s x) < c`. -/
theorem surjOn_add_log_deriv_comp_flow (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l)
    (x : M) :
    SurjOn (fun s ↦ s + Real.log (deriv κ (f (hW.flow s x)))) {s | f (hW.flow s x) < c} univ := by
  have hfc : Continuous fun s ↦ f (hW.flow s x) :=
    hW.isGeneralizedMorse.contMDiff.continuous.comp (hW.isMIntegralCurve_flow x).continuous
  have hmonof := hW.monotone_comp_flow x
  have hone {t : ℝ} (ht : t < c) : 1 ≤ deriv κ t :=
    one_le_deriv_of_monotoneOn_deriv (hκ.differentiableOn (by simp)) hκl hmono ht
  -- The backward orbit of `x` enters `{f < c}`, as no critical point lies in `Icc l (f x)`.
  have hK : {z | f z ≤ l} ∪ ⋃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc l (f x),
      hW.flow.stableSet p ⊆ {z | f z - c < 0} := by
    have hlc : l < c :=
      lt_of_forall_le_eq_self_of_tendsto_deriv (hκ.differentiableOn (by simp)) hκl hκc
    rintro z (hz | hz)
    · simp only [mem_ofPred_eq] at hz ⊢
      linarith
    · simp only [mem_iUnion] at hz
      obtain ⟨p, ⟨hp, hpl⟩, -⟩ := hz
      exact ((hcrit hp).not_ge hpl.1).elim
  obtain ⟨s₀, -, hs₀⟩ := hW.exists_flow_apply_neg (g := fun z ↦ f z - c)
    (hW.isGeneralizedMorse.contMDiff.continuous.sub continuous_const) hK le_rfl
  replace hs₀ : f (hW.flow s₀ x) < c := by linarith
  intro y _
  -- A time `s₁ ≤ s₀` at which the reparametrization is below `y`.
  set s₁ := min s₀ (y - Real.log (deriv κ (f (hW.flow s₀ x)))) - 1
  have hs₁ : s₁ ≤ s₀ := by linarith [min_le_left s₀ (y - Real.log (deriv κ (f (hW.flow s₀ x))))]
  have h₁c : f (hW.flow s₁ x) < c := (hmonof hs₁).trans_lt hs₀
  have hG₁ : s₁ + Real.log (deriv κ (f (hW.flow s₁ x))) < y := by
    have := monotoneOn_log_deriv (hκ.differentiableOn (by simp)) hκl hmono h₁c hs₀ (hmonof hs₁)
    linarith [min_le_right s₀ (y - Real.log (deriv κ (f (hW.flow s₀ x))))]
  -- A later time `s₂` in `{f < c}` at which it is at least `y`.
  obtain ⟨s₂, hs₂, hs₁₂, hG₂⟩ : ∃ s₂, f (hW.flow s₂ x) < c ∧ s₁ ≤ s₂ ∧
      y ≤ s₂ + Real.log (deriv κ (f (hW.flow s₂ x))) := by
    by_contra! h
    -- Otherwise `κ'` stays below `exp (y - s₁)` after `s₁`, so `f` stays below a level `c' < c`,
    -- and the orbit stays in `{f < c}` for all later times.
    obtain ⟨c', hc'c : c' < c, hc'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (hκc.eventually_ge_atTop (Real.exp (y - s₁)))
    have hle : ∀ s, f (hW.flow s x) < c → s₁ ≤ s → f (hW.flow s x) ≤ c' := by
      intro s hs hs1
      by_contra! hlt
      have hb : Real.exp (y - s₁) ≤ deriv κ (f (hW.flow s x)) := hc' ⟨hlt, hs⟩
      have : y - s₁ ≤ Real.log (deriv κ (f (hW.flow s x))) := by
        simpa using Real.log_le_log (Real.exp_pos _) hb
      linarith [h s hs hs1]
    have hall : ∀ s, s₁ ≤ s → f (hW.flow s x) < c := by
      intro s hs
      by_contra! hcs
      obtain ⟨s', hs', hfs'⟩ := intermediate_value_Icc hs hfc.continuousOn
        (show (c' + c) / 2 ∈ Icc (f (hW.flow s₁ x)) (f (hW.flow s x)) from
          ⟨by linarith [hle s₁ h₁c le_rfl], by linarith⟩)
      simp only at hfs'
      linarith [hle s' (by linarith) hs'.1]
    have h' := h (max s₁ y) (hall _ (le_max_left _ _)) (le_max_left _ _)
    have := Real.log_nonneg (hone (hall _ (le_max_left s₁ y)))
    linarith [le_max_right s₁ y]
  -- The intermediate value theorem between `s₁` and `s₂`.
  have hsub : MapsTo (fun s ↦ hW.flow s x) (Icc s₁ s₂)
      (hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c) :=
    fun s hs ↦ Continuous.mem_sublevelOpens _ |>.2 ((hmonof hs.2).trans_lt hs₂)
  obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc hs₁₂
    (continuousOn_id.add ((hW.contMDiffOn_log_deriv_comp hκ hκl hmono).continuousOn.comp
      (hW.isMIntegralCurve_flow x).continuous.continuousOn hsub)) ⟨hG₁.le, hG₂⟩
  exact ⟨s, (Continuous.mem_sublevelOpens _).1 (hsub hs), hGs⟩

end Time

/-! ### The diffeomorphism -/

section Diffeomorph

include hW hκ hκl hmono hκc hcrit

/-- **The open sublevel `{f < c}` is diffeomorphic to `M` along the Liouville flow.** Let
`(ω, X, f)` be a Weinstein structure with flow `Φ` and all critical points in `{f < l}`, and let
`κ` be smooth on `(-∞, c)` and the identity on `(-∞, l]`, with `κ'` nondecreasing on `(-∞, c)`
and tending to `∞` at `c` from the left. Then the time change `x ↦ Φ (log (κ' (f x))) x` is a
smooth diffeomorphism from `{f < c}` onto `M` (`sublevelTimeChangeDiffeomorph_apply`). -/
noncomputable def sublevelTimeChangeDiffeomorph :
    hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c
      ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
  globalFlowTimeChangeOpensDiffeomorph hW.isCompleteVectorField le_top hW.contMDiff_field
    (hW.contMDiffOn_log_deriv_comp hκ hκl hmono)
    (fun _ hy ↦ hW.one_add_mvfderiv_log_deriv_comp_pos hκ hκl hmono
      ((Continuous.mem_sublevelOpens _).1 hy))
    (fun x ↦ by
      simp only [Continuous.mem_sublevelOpens]
      rw [← hW.flow_def]
      exact ((IsLowerSet.Iio c).preimage (hW.monotone_comp_flow x)).ordConnected)
    (fun x ↦ by
      simp only [Continuous.mem_sublevelOpens]
      rw [← hW.flow_def]
      exact hW.surjOn_add_log_deriv_comp_flow hκ hκl hmono hκc hcrit x)

/-- The diffeomorphism `sublevelTimeChangeDiffeomorph` moves `x` along the flow for the time
`log (κ' (f x))`. -/
@[simp]
theorem sublevelTimeChangeDiffeomorph_apply
    (x : hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c) :
    hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit x =
      hW.flow (Real.log (deriv κ (f x))) x := by
  rw [sublevelTimeChangeDiffeomorph, globalFlowTimeChangeOpensDiffeomorph_apply, flow_def]

/-- The diffeomorphism `sublevelTimeChangeDiffeomorph` is the identity on `{f ≤ l}`. -/
theorem sublevelTimeChangeDiffeomorph_apply_of_le
    (x : hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c) (hx : f x ≤ l) :
    hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit x = x := by
  rw [sublevelTimeChangeDiffeomorph_apply, deriv_eq_one_of_forall_le_eq_self
    ((hκ.differentiableOn (by simp)).differentiableAt
      (Iio_mem_nhds (Continuous.mem_sublevelOpens _ |>.1 x.property))) hκl hx,
    Real.log_one, Flow.map_zero_apply]

/-- The inverse of `sublevelTimeChangeDiffeomorph` is the identity on `{f ≤ l}`. -/
theorem coe_sublevelTimeChangeDiffeomorph_symm_apply_of_le {x : M} (hx : f x ≤ l) :
    ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x : M) = x := by
  have hxc : f x < c := hx.trans_lt
    (lt_of_forall_le_eq_self_of_tendsto_deriv (hκ.differentiableOn (by simp)) hκl hκc)
  have h := congrArg (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm
    (hW.sublevelTimeChangeDiffeomorph_apply_of_le hκ hκl hmono hκc hcrit
      ⟨x, (Continuous.mem_sublevelOpens _).2 hxc⟩ hx)
  rw [Diffeomorph.symm_apply_apply] at h
  rw [← h]

/-- The diffeomorphism `sublevelTimeChangeDiffeomorph` is the restriction to `{f < c}` of the time
change `z ↦ Φ (log (κ' (f z))) z` of `M`. -/
theorem coe_sublevelTimeChangeDiffeomorph :
    ⇑(hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit) =
      (fun z ↦ hW.flow (Real.log (deriv κ (f z))) z) ∘ Subtype.val :=
  funext (hW.sublevelTimeChangeDiffeomorph_apply hκ hκl hmono hκc hcrit)

/-- The diffeomorphism `sublevelTimeChangeDiffeomorph` has the identity as its differential at each
point of `{f ≤ l}`: there the time `τ = log (κ' ∘ f)` vanishes, and so does its differential, as
`τ` vanishes on `{f ≤ l}` and is differentiable. -/
theorem mfderiv_sublevelTimeChangeDiffeomorph_apply_of_le
    (x : hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c) (hx : f x ≤ l)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit) x w = w := by
  have hxc : f x < c := (Continuous.mem_sublevelOpens _).1 x.property
  have hlc : l < c :=
    lt_of_forall_le_eq_self_of_tendsto_deriv (hκ.differentiableOn (by simp)) hκl hκc
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X) := hW.contMDiff_field.of_le (by simp)
  have hτ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ Real.log (deriv κ (f z))) x :=
    hW.mdifferentiableAt_log_deriv_comp hκ hκl hmono hxc
  -- `log ∘ κ'` vanishes on `(-∞, l]`, where `κ' = 1`.
  have hφ {t : ℝ} (ht : t ≤ l) : Real.log (deriv κ t) = 0 := by
    rw [deriv_eq_one_of_forall_le_eq_self ((hκ.differentiableOn (by simp)).differentiableAt
      (Iio_mem_nhds (ht.trans_lt hlc))) hκl ht, Real.log_one]
  -- So its derivative vanishes at `f x ≤ l`, as it is differentiable there.
  have hdφ : DifferentiableAt ℝ (fun t ↦ Real.log (deriv κ t)) (f x) :=
    (((hκ.deriv_of_isOpen isOpen_Iio (by simp) : ContDiffOn ℝ (⊤ : ℕ∞) (deriv κ) (Iio c)
      ).differentiableOn (by simp)).differentiableAt
      (Iio_mem_nhds hxc)).log (by rw [deriv_eq_one_of_forall_le_eq_self
        ((hκ.differentiableOn (by simp)).differentiableAt (Iio_mem_nhds hxc)) hκl hx]; simp)
  have hd : deriv (fun t ↦ Real.log (deriv κ t)) (f x) = 0 := by
    rw [← hdφ.derivWithin (uniqueDiffOn_Iic l _ hx),
      derivWithin_congr (f := fun _ : ℝ ↦ (0 : ℝ)) (s := Iic l) (fun _ ht ↦ hφ ht) (hφ hx),
      derivWithin_fun_const, Pi.zero_apply]
  have hdτ (v : TangentSpace 𝓘(ℝ, E) (x : M)) :
      mvfderiv 𝓘(ℝ, E) (fun z ↦ Real.log (deriv κ (f z))) x v = 0 := by
    rw [show (fun z ↦ Real.log (deriv κ (f z))) = (fun t ↦ Real.log (deriv κ t)) ∘ f from rfl,
      mvfderiv_comp_apply_of_differentiableAt hdφ
        (hW.isGeneralizedMorse.contMDiff.mdifferentiableAt (by simp)), fderiv_eq_smul_deriv, hd,
      smul_zero]
  -- The tangent spaces of `{f < c}` and of `M` at `x` are the same, so `w` is a vector of both.
  suffices h : ∀ v : TangentSpace 𝓘(ℝ, E) (x : M),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ flowOf X (Real.log (deriv κ (f z))) z) x v = v by
    rw [coe_sublevelTimeChangeDiffeomorph, Manifold.mfderiv_comp_subtype_val_apply,
      ← hW.flowOf_eq_flow]
    exact h w
  intro v
  rw [mfderiv_flowOf_timeChange_apply hv hτ (hW.isCompleteVectorField.mem_flowDomain _ x), hdτ,
    zero_smul, zero_add]
  -- The time `τ x` is `0`, and the time-`0` map is the identity.
  exact (hφ hx).symm ▸ mfderiv_flowOf_zero_apply_eq_self X x v

end Diffeomorph

include hW hκ hκl hmono in
/-- **The time change scales the Liouville form by `κ' ∘ f`.** Let `κ` be smooth on `(-∞, c)`
and the identity on `(-∞, l]`, with `κ'` nondecreasing on `(-∞, c)`. Then the time change
`z ↦ Φ (log (κ' (f z))) z` along the flow of a Weinstein structure pulls the Liouville form
`λ = ι_X ω` back to `κ' (f x) • λ` at every point `x` of `{f < c}`. -/
theorem mpullback_flow_log_deriv_comp_apply {x : M} (hx : f x < c) :
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ hW.flow (Real.log (deriv κ (f z))) z)
        (RoughForm.interior X ω.val) x =
      deriv κ (f x) • RoughForm.interior X ω.val x := by
  have hα : IsSmoothForm 𝓘(ℝ, E) (⊤ : ℕ∞) (RoughForm.interior X ω.val) :=
    (ω.isSmoothForm.of_le (by simp)).interior hW.contMDiff_field
  rw [flow_def, mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq _
    (hα.contMDiff.mdifferentiable (by simp)) hW.mextDeriv_interior rfl _
    (hW.mdifferentiableAt_log_deriv_comp hκ hκl hmono hx),
    Real.exp_log (zero_lt_one.trans_le (one_le_deriv_of_monotoneOn_deriv
      (hκ.differentiableOn (by simp)) hκl hmono hx))]

/-! ### The time change carries the rescaled data on `{f < c}` to `(ω, X)` -/

section Rescaled

include hW hκ hκl hmono hκc hcrit

/-- **The time change pulls `ω` back to the rescaled form.** Let `σ`, `Y` and `h` be the
restrictions to `O_c = {f < c}` of `ω`, of `X` and of `κ' ∘ f`. Then the diffeomorphism
`sublevelTimeChangeDiffeomorph : O_c → M` pulls `ω` back to the rescaled form `d(h ι_Y σ)`
(`SymplecticGeometry.rescaledForm σ Y h`). -/
theorem mpullback_sublevelTimeChangeDiffeomorph_eq_rescaledForm
    {σ : SmoothTwoForm 𝓘(ℝ, E) (hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c)}
    (hσ : σ.val = mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val ω.val)
    {Y : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E)
      (M := hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c)⟯}
    (hY : ∀ x, Y x = X x)
    {h : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c; ℝ⟯}
    (hh : ∀ x, h x = deriv κ (f x)) :
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit) ω.val =
      (rescaledForm σ Y h).val := by
  have hα : IsSmoothForm 𝓘(ℝ, E) (⊤ : ℕ∞) (RoughForm.interior X ω.val) :=
    (ω.isSmoothForm.of_le (by simp)).interior hW.contMDiff_field
  -- The time change pulls `λ = ι_X ω` back to `h • ι_Y σ`.
  have hlam : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit)
      (RoughForm.interior X ω.val) = fun x ↦ h x • RoughForm.interior Y σ.val x := by
    funext x
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun z ↦ hW.flow (Real.log (deriv κ (f z))) z) x := by
      refine Manifold.mdifferentiableAt_comp_subtype_val_iff.1 ?_
      rw [← coe_sublevelTimeChangeDiffeomorph]
      exact ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).contMDiff x
        ).mdifferentiableAt (by simp)
    -- `Y` is `Subtype.val`-related to `X`, so `ι_Y σ` is the restriction of `ι_X ω`.
    have hYX (y : hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c) :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val y (Y y) = X y := by
      rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        Manifold.tangentSpaceOpenEquiv_apply, hY]
    rw [coe_sublevelTimeChangeDiffeomorph, mpullback_comp_at
        (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) hd,
      mpullback_subtype_val_apply, mpullback_flow_log_deriv_comp_apply hW hκ hκl hmono
        ((Continuous.mem_sublevelOpens _).1 x.property), hh, hσ,
      ← mpullback_interior Subtype.val (⇑Y) X ω.val hYX, mpullback_subtype_val_apply]
    -- The two sides differ only in how the fibre at `x` is written, as a fibre over `O_c` or
    -- over `M`; both are the same space of covectors.
    rfl
  rw [coe_rescaledForm, ← hlam]
  conv_lhs => rw [← hW.mextDeriv_interior]
  funext x
  exact mpullback_mextDeriv_at
    ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).contMDiff.contMDiffAt.of_le
      (by simp)) (hα.contMDiff.contMDiffAt.of_le (by simp))

/-- **The time change pulls `X` back to a positive multiple of `X`.** Let `Y` be the restriction
of `X` to `O_c = {f < c}`, and `τ` that of `log (κ' ∘ f)`. Then the diffeomorphism
`sublevelTimeChangeDiffeomorph : O_c → M` pulls `X` back to `(1 + dτ(Y))⁻¹ Y`. -/
theorem mpullback_sublevelTimeChangeDiffeomorph_apply
    (x : hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
        (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit) X x =
      (1 + mvfderiv 𝓘(ℝ, E) ((fun z ↦ Real.log (deriv κ (f z))) ∘ Subtype.val) x
          (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val X x))⁻¹ •
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val X x := by
  have hxc : f x < c := (Continuous.mem_sublevelOpens _).1 x.property
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X) := hW.contMDiff_field.of_le (by simp)
  have hτ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ Real.log (deriv κ (f z))) x :=
    hW.mdifferentiableAt_log_deriv_comp hκ hκl hmono hxc
  have hd : mvfderiv 𝓘(ℝ, E) ((fun z ↦ Real.log (deriv κ (f z))) ∘ Subtype.val) x
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val X x) =
      mvfderiv 𝓘(ℝ, E) (fun z ↦ Real.log (deriv κ (f z))) x (X x) := by
    rw [Manifold.mvfderiv_comp_subtype_val]
    exact congrArg _ (VectorField.mpullback_subtypeVal_apply X x)
  rw [hd, VectorField.mpullback_apply_eq_iff
      (((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).isLocalDiffeomorph x
        ).isInvertible_mfderiv (by simp)), map_smul, coe_sublevelTimeChangeDiffeomorph,
    Manifold.mfderiv_comp_subtype_val_apply, Function.comp_apply, ← hW.flowOf_eq_flow,
    VectorField.mpullback_subtypeVal_apply, mfderiv_flowOf_timeChange_apply_self hv hτ
      (hW.isCompleteVectorField.mem_flowDomain (Real.log (deriv κ (f x))) x), smul_smul,
    inv_mul_cancel₀ (hW.one_add_mvfderiv_log_deriv_comp_pos hκ hκl hmono hxc).ne', one_smul]

/-- **The time change pulls `X` back to the rescaled field.** Let `Y` and `h` be the restrictions
to `O_c = {f < c}` of `X` and of `κ' ∘ f`. Then the diffeomorphism
`sublevelTimeChangeDiffeomorph : O_c → M` pulls `X` back to the rescaled field
`(h / (h + dh(Y))) Y` (`SymplecticGeometry.rescaledField Y h`). -/
theorem mpullback_sublevelTimeChangeDiffeomorph_eq_rescaledField
    {Y : (x : hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c) →
      TangentSpace 𝓘(ℝ, E) x}
    (hY : ∀ x, Y x = X x)
    {h : hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c → ℝ}
    (hh : ∀ x, h x = deriv κ (f x)) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
        (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit) X =
      rescaledField Y h := by
  obtain rfl : Y = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val X :=
    funext fun x ↦ (hY x).trans (VectorField.mpullback_subtypeVal_apply X x).symm
  funext x
  have hτ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ Real.log (deriv κ (f z))) x :=
    hW.mdifferentiableAt_log_deriv_comp hκ hκl hmono ((Continuous.mem_sublevelOpens _).1 x.property)
  -- `h = exp ∘ τ` on `{f < c}`, for `τ = log (κ' ∘ f)`, since `κ' ≥ 1` there.
  have hexp : h = Real.exp ∘ (fun z ↦ Real.log (deriv κ (f z))) ∘ Subtype.val := funext fun y ↦ by
    rw [hh, Function.comp_apply, Function.comp_apply, Real.exp_log (zero_lt_one.trans_le
      (one_le_deriv_of_monotoneOn_deriv (hκ.differentiableOn (by simp)) hκl hmono
        ((Continuous.mem_sublevelOpens _).1 y.property)))]
  rw [hexp, rescaledField_exp_comp_apply _ (Manifold.mdifferentiableAt_comp_subtype_val_iff.2 hτ),
    mpullback_sublevelTimeChangeDiffeomorph_apply]

end Rescaled

/-! ### The function `κ ∘ f` carried to `M` -/

section EndFunction

include hW hκ hκl hmono hκc hcrit

/-- The function `κ ∘ f` on `{f < c}`, carried to `M` by the time change
`sublevelTimeChangeDiffeomorph`, is smooth. -/
theorem contMDiff_comp_sublevelTimeChangeDiffeomorph_symm :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞)
      fun x ↦ κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x)) :=
  (hκ.contMDiffOn.comp_contMDiff (hW.isGeneralizedMorse.contMDiff.comp contMDiff_subtypeVal)
    fun x ↦ hW.isGeneralizedMorse.contMDiff.continuous.mem_sublevelOpens.1 x.property).comp
    (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm.contMDiff

/-- If moreover `κ → ∞` at `c` from the left, then the function `κ ∘ f` on `{f < c}`, carried to
`M` by the time change `sublevelTimeChangeDiffeomorph`, is proper. -/
theorem isProperMap_comp_sublevelTimeChangeDiffeomorph_symm (hκt : Tendsto κ (𝓝[<] c) atTop) :
    IsProperMap
      fun x ↦ κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x)) := by
  have h := hW.isProperMap.comp_of_tendsto_nhdsLT hW.bddBelow hκ.continuousOn hκt
  -- The general lemma is stated on the subtype `f ⁻¹' Iio c`; `T.symm` lands in `{f < c}`.
  rw [← Continuous.coe_sublevelOpens _ c] at h
  exact h.comp
    (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm.toHomeomorph.isProperMap

/-- The function `κ ∘ f` on `{f < c}`, carried to `M` by the time change
`sublevelTimeChangeDiffeomorph`, is bounded below, as `f` is and `t ≤ κ t` on `(-∞, c)`. -/
theorem bddBelow_range_comp_sublevelTimeChangeDiffeomorph_symm :
    BddBelow (range
      fun x ↦ κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x))) := by
  obtain ⟨m, hm⟩ := hW.bddBelow
  refine ⟨m, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (hm (mem_range_self _)).trans (le_apply_of_monotoneOn_deriv (hκ.differentiableOn
    (by simp)) hκl hmono ((Continuous.mem_sublevelOpens _).1
      ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x).property))

/-- The function `κ ∘ f` on `{f < c}`, carried to `M` by the time change
`sublevelTimeChangeDiffeomorph`, equals `f` on `{f ≤ l}`. -/
theorem eqOn_comp_sublevelTimeChangeDiffeomorph_symm :
    EqOn (fun x ↦ κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x))) f
      (f ⁻¹' Iic l) := by
  intro x (hx : f x ≤ l)
  simp only [hW.coe_sublevelTimeChangeDiffeomorph_symm_apply_of_le hκ hκl hmono hκc hcrit hx,
    hκl _ hx]

/-- The function `κ ∘ f` on `{f < c}`, carried to `M` by the time change
`sublevelTimeChangeDiffeomorph`, stays above `l` where `f` does: the time change is the identity
on `{f ≤ l}`, so it maps `{l < f < c}` onto `{l < f}`, and `t ≤ κ t` on `(-∞, c)`. -/
theorem lt_comp_sublevelTimeChangeDiffeomorph_symm {x : M} (hx : l < f x) :
    l < κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x)) := by
  set T := hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit
  have hx' := hx
  rw [← T.apply_symm_apply x] at hx'
  have hly : l < f (T.symm x) := by
    by_contra! hy
    rw [hW.sublevelTimeChangeDiffeomorph_apply_of_le hκ hκl hmono hκc hcrit _ hy] at hx'
    exact hy.not_gt hx'
  exact hly.trans_le (le_apply_of_monotoneOn_deriv (hκ.differentiableOn (by simp)) hκl hmono
    ((Continuous.mem_sublevelOpens _).1 (T.symm x).property))

end EndFunction

/-! ### The field `X` is gradient-like for the end function -/

section GradientLike

include hW hκ hκl hmono hκc hcrit

/-- **`X` is gradient-like for the end function.** The function `κ ∘ f` on `O_c = {f < c}`,
carried to `M` by the time change `T = sublevelTimeChangeDiffeomorph : O_c → M`, has `X` as a
gradient-like field. Indeed `T` pulls `X` back to the rescaled field of the restriction of `X`
to `O_c`, which is a positive multiple of that restriction, hence gradient-like for `f`, and so
for `κ ∘ f`, as `κ' ≥ 1` below `c`. -/
theorem isGradientLike_comp_sublevelTimeChangeDiffeomorph_symm :
    IsGradientLike
      (fun x ↦ κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x))) X := by
  set O := hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c
  set T := hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit
  have hO (x : O) : f x < c := (Continuous.mem_sublevelOpens _).1 x.property
  set Y := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : O → M) X
  have hY (x : O) : Y x = X x := VectorField.mpullback_subtypeVal_apply X x
  -- The restriction `Y` of `X` to `O_c` is gradient-like for `f`.
  have hYg : IsGradientLike (f ∘ Subtype.val) Y :=
    hW.isGradientLike.mpullback contMDiff_subtypeVal fun x ↦
      (isLocalDiffeomorph_subtype_val (n := 1) x).isInvertible_mfderiv one_ne_zero
  -- The time `τ = log (κ' ∘ f)` on `O_c`, and the factor `(1 + dτ(Y))⁻¹` of the rescaled field.
  set τ : O → ℝ := (fun z ↦ Real.log (deriv κ (f z))) ∘ Subtype.val
  have hτ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) τ :=
    (hW.contMDiffOn_log_deriv_comp hκ hκl hmono).comp_contMDiff contMDiff_subtypeVal
      fun x ↦ x.property
  have hpos (x : O) : 0 < 1 + mvfderiv 𝓘(ℝ, E) τ x (Y x) := by
    rw [Manifold.mvfderiv_comp_subtype_val, hY]
    exact hW.one_add_mvfderiv_log_deriv_comp_pos hκ hκl hmono (hO x)
  have hYs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% Y) :=
    VectorField.contMDiff_mpullback_subtypeVal hW.contMDiff_field.contMDiffOn
  have hcont : Continuous fun x ↦ (1 + mvfderiv 𝓘(ℝ, E) τ x (Y x))⁻¹ :=
    (continuous_const.add (hτ.mvfderiv hYs (by simp)).continuous).inv₀ fun x ↦ (hpos x).ne'
  -- `T` pulls `X` back to `(1 + dτ(Y))⁻¹ • Y`.
  have hT : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) T X =
      fun x ↦ (1 + mvfderiv 𝓘(ℝ, E) τ x (Y x))⁻¹ • Y x :=
    funext <| hW.mpullback_sublevelTimeChangeDiffeomorph_apply hκ hκl hmono hκc hcrit
  have hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ Subtype.val : O → ℝ) :=
    (hW.isGeneralizedMorse.contMDiff.comp contMDiff_subtypeVal).mdifferentiable (by simp)
  have hκY : IsGradientLike (κ ∘ f ∘ Subtype.val) (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) T X) :=
    hT ▸ (hYg.smul hcont fun x ↦ inv_pos.2 (hpos x)).comp_of_contDiffOn hf isOpen_Iio
      (hκ.of_le (by simp)) hO fun x ↦ zero_lt_one.trans_le
        (one_le_deriv_of_monotoneOn_deriv (hκ.differentiableOn (by simp)) hκl hmono (hO x))
  -- Pull back along `T⁻¹`.
  have := hκY.mpullback T.symm.contMDiff fun x ↦ T.symm.isInvertible_mfderiv (by simp)
  rw [VectorField.mpullback_symm_mpullback T (by simp)] at this
  simpa only [Function.comp_def] using this

/-- The end function `κ ∘ f ∘ T⁻¹`, for the time change `T = sublevelTimeChangeDiffeomorph`, has
the same critical points as `f`: both are the zeros of `X`. -/
theorem criticalPoints_comp_sublevelTimeChangeDiffeomorph_symm :
    criticalPoints 𝓘(ℝ, E)
        (fun x ↦ κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x))) =
      criticalPoints 𝓘(ℝ, E) f := by
  ext x
  rw [← (hW.isGradientLike_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc
    hcrit).eq_zero_iff, hW.isGradientLike.eq_zero_iff]

end GradientLike

/-! ### The Weinstein structure of the end function -/

section Structure

include hW hκ hκl hmono hκc hcrit

/-- **The end function is a Weinstein function for `(ω, X)`.** If moreover `κ → ∞` at `c` from
the left, then `(ω, X, κ ∘ f ∘ T⁻¹)` is a Weinstein structure, for the time change
`T = sublevelTimeChangeDiffeomorph` from `{f < c}` onto `M`. The function is smooth, proper and
bounded below, `X` is gradient-like for it, and it is generalized Morse because its critical
points are those of `f`, which lie in the open set `{f < l}`, where it equals `f`. -/
theorem comp_sublevelTimeChangeDiffeomorph_symm
    (hκt : Tendsto κ (𝓝[<] c) atTop) :
    IsWeinsteinStructure ω X
      fun x ↦ κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x)) := by
  refine ⟨hW.isSymplectic, hW.contMDiff_field, hW.isLiouvilleVectorField,
    hW.isCompleteVectorField,
    hW.isProperMap_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit hκt,
    hW.bddBelow_range_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit,
    hW.isGeneralizedMorse.of_forall_eventuallyEq (s := ∅)
      (hW.contMDiff_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit)
      (fun x _ hx ↦ ?_) (by simp),
    hW.isGradientLike_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit⟩
  -- A critical point lies in the open set `{f < l}`, on which the end function is `f`.
  rw [hW.criticalPoints_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit] at hx
  exact Filter.eventuallyEq_of_mem
    ((isOpen_Iio.preimage hW.isGeneralizedMorse.contMDiff.continuous).mem_nhds (hcrit hx))
    ((hW.eqOn_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit).mono
      fun _ hy ↦ le_of_lt hy)

end Structure

end IsWeinsteinStructure

end Real

/-! ### The Stein structure on the end -/

section Stein

open TopologicalSpace SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f) {κ : ℝ → ℝ} {l c : ℝ}
  (hκ : ContDiffOn ℝ (⊤ : ℕ∞) κ (Iio c)) (hκl : ∀ t ≤ l, κ t = t)
  (hmono : MonotoneOn (deriv κ) (Iio c)) (hκc : Tendsto (deriv κ) (𝓝[<] c) atTop)
  (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l)

include hW hκ hκl hmono hκc hcrit

/-- **The end is Stein for the pulled-back almost complex structure.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold `M`, with all critical points in `{f < l}`, that is
a Stein structure for `J` on an open set `O ⊇ {f < c}`, and let `κ` be smooth on `(-∞, c)` and
the identity on `(-∞, l]`, with `κ'` nondecreasing on `(-∞, c)` and tending to `∞` at `c` from
the left. Let `Ψ : M → M` be the inverse of the time change `sublevelTimeChangeDiffeomorph` from
`{f < c}` onto `M`, followed by the inclusion of `{f < c}`. Then `(Ψ^* J, ω, X, κ ∘ f ∘ Ψ)` is a
Stein structure on all of `M`. -/
theorem isSteinStructureOn_top_comp_sublevelTimeChangeDiffeomorph_symm
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : Opens M}
    (hS : IsSteinStructureOn J ω X f O) (hO : f ⁻¹' Iio c ⊆ O) :
    IsSteinStructureOn
      (localPullback (Diffeomorph.isLocalDiffeomorph_subtypeVal_comp
        (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm) J)
      ω X (fun x ↦ κ (f ((hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm x)))
      ⊤ := by
  set Oc := hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c
  set T := hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit
  have hval : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) (Subtype.val : Oc → M) :=
    TauCeti.isLocalDiffeomorph_subtype_val
  have hfc (x : Oc) : f x < c := (Continuous.mem_sublevelOpens _).1 x.property
  -- Restrict the structure to `O_c = {f < c}`.
  have h₁ := (hS.pullback hval).mono (O' := ⊤) fun x _ ↦ hO (hfc x)
  obtain ⟨Y, hY⟩ : ∃ Y : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := Oc)⟯,
      ⇑Y = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val X :=
    ⟨⟨_, VectorField.contMDiff_mpullback_subtypeVal hW.contMDiff_field.contMDiffOn⟩, rfl⟩
  rw [← hY] at h₁
  have hYX (x : Oc) : Y x = X x := by rw [hY, VectorField.mpullback_subtypeVal_apply]
  -- Rescale it by `κ` on `O_c`, with `h = κ' ∘ f`.
  have hκ' : ContDiffOn ℝ (⊤ : ℕ∞) (deriv κ) (Iio c) := hκ.deriv_of_isOpen isOpen_Iio (by simp)
  obtain ⟨h, hh⟩ : ∃ h : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), Oc; ℝ⟯, ∀ x, h x = deriv κ (f x) :=
    ⟨⟨fun x ↦ deriv κ (f x), (hκ'.contMDiffOn.comp
      (hW.isGeneralizedMorse.contMDiff.contMDiffOn (s := f ⁻¹' Iio c)) fun _ hx ↦ hx).comp_contMDiff
      contMDiff_subtypeVal hfc⟩, fun _ ↦ rfl⟩
  -- `κ'' ≥ 0` on `(-∞, c)`, as `κ'` is nondecreasing there.
  have hκ₂ (t : ℝ) (ht : t ∈ Iio c) : 0 ≤ iteratedDeriv 2 κ t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← derivWithin_of_isOpen isOpen_Iio ht]
    exact hmono.derivWithin_nonneg
  have h₂ := h₁.rescale_comp isOpen_Iio (fun x _ ↦ hfc x) hκ
    (fun t ht ↦ zero_lt_one.trans_le (one_le_deriv_of_monotoneOn_deriv
      (hκ.differentiableOn (by simp)) hκl hmono ht)) hκ₂ fun x _ ↦ hh x
  -- Pull it back to `M` along `T⁻¹`.
  have h₃ := (h₂.pullback T.symm.isLocalDiffeomorph).mono (O' := ⊤) fun _ _ ↦ trivial
  have hform := hW.mpullback_sublevelTimeChangeDiffeomorph_eq_rescaledForm hκ hκl hmono hκc hcrit
    (σ := SmoothForm.mpullback Subtype.val hval.contMDiff ω) (SmoothForm.coe_mpullback _ _ _) hYX hh
  have hfield := hW.mpullback_sublevelTimeChangeDiffeomorph_eq_rescaledField hκ hκl hmono hκc
    hcrit (Y := ⇑Y) hYX (h := ⇑h) hh
  refine h₃.congr (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x _ ↦ ?_) fun x _ ↦ rfl
  · rw [localPullback_comp T.symm.isLocalDiffeomorph hval]
  · rw [SmoothForm.coe_mpullback, ← hform, ← TauCeti.mpullback_comp
      (T.symm.contMDiff.mdifferentiable (by simp)) (T.contMDiff.mdifferentiable (by simp)),
      show ⇑T ∘ ⇑T.symm = id from funext T.apply_symm_apply, TauCeti.mpullback_id]
  · rw [← hfield, VectorField.mpullback_symm_mpullback_apply T (by simp)]

/-- The pulled-back almost complex structure of
`isSteinStructureOn_top_comp_sublevelTimeChangeDiffeomorph_symm` agrees with `J` on `{f ≤ l}`:
there `Ψ`, the inverse of the time change followed by the inclusion of `{f < c}`, fixes the point
and has the identity as its differential. -/
theorem localPullback_sublevelTimeChangeDiffeomorph_symm_toEndomorphism_of_le
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) {x : M} (hx : f x ≤ l) :
    (localPullback (Diffeomorph.isLocalDiffeomorph_subtypeVal_comp
      (hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit).symm) J).toEndomorphism x =
      J.toEndomorphism x := by
  have hlc : l < c :=
    lt_of_forall_le_eq_self_of_tendsto_deriv (hκ.differentiableOn (by simp)) hκl hκc
  set y : hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c :=
    ⟨x, (Continuous.mem_sublevelOpens _).2 (hx.trans_lt hlc)⟩
  have hdT := hW.mfderiv_sublevelTimeChangeDiffeomorph_apply_of_le hκ hκl hmono hκc hcrit y hx
  have hTy : hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit y = x :=
    hW.sublevelTimeChangeDiffeomorph_apply_of_le hκ hκl hmono hκc hcrit y hx
  set T := hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit
  have hq := Diffeomorph.isLocalDiffeomorph_subtypeVal_comp T.symm
  have hqx : (T.symm x : M) = x :=
    hW.coe_sublevelTimeChangeDiffeomorph_symm_apply_of_le hκ hκl hmono hκc hcrit hx
  -- `Ψ ∘ T` is the inclusion of `{f < c}`, and `dT = id` at `y`, so `dΨ = id` at `T y = x`.
  have hdq (v : TangentSpace 𝓘(ℝ, E) y) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ (T.symm z : M)) (T y) v = v := by
    have h := mfderiv_comp_apply (I' := 𝓘(ℝ, E)) y
      ((hq.contMDiff (T y)).mdifferentiableAt (by simp))
      ((T.contMDiff y).mdifferentiableAt (by simp)) v
    rw [hdT,
      show (fun z ↦ (T.symm z : M)) ∘ T = Subtype.val from funext fun z ↦ by simp,
      Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply] at h
    exact h.symm
  rw [hTy] at hdq
  -- The tangent spaces of `{f < c}` at `y` and of `M` at `x` are both `E`, so `hdq` applies to
  -- the vectors tangent to `M` at `x`.
  exact localPullback_toEndomorphism_of_mfderiv_eq_id hq J hqx fun v ↦ hdq v

end IsWeinsteinStructure

/-! ### The homotopy to a Stein structure on all of `M` -/

/-- **The end without critical points.** Let `(ω, X, f)` be a Weinstein structure on a Hausdorff
manifold `M` that is a Stein structure for `J` on an open set `O`, let `l` be a level with
`{f ≤ l} ⊆ O` such that every critical point of `f` lies in `{f < l}`, let `a < l`, and let `b`
be a strictly increasing sequence tending to infinity with `l < b 0`. Then there is a Weinstein
homotopy `ft` from `f`, with the form `ω` and the field `X` fixed, such that
* every `ft t` equals `f` on a neighbourhood of `{f ≤ a}` that does not depend on `t`;
* every `ft t` maps `{f > a}` into `(a, ∞)`;
* `ft` has a regular barrier `c` with `c k 0 = b k` and `a < c k t`;
* `(J', ω, X, ft 1)` is a Stein structure on all of `M` for an almost complex structure `J'` that
  agrees with `J` on an open set containing `{f ≤ a}`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_top
    (hW : IsWeinsteinStructure ω X f) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : Opens M}
    (hS : IsSteinStructureOn J ω X f O) {l : ℝ} (hlO : f ⁻¹' Iic l ⊆ O)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l) {a : ℝ} (ha : a < l) {b : ℕ → ℝ}
    (hb : StrictMono b) (hbt : Tendsto b atTop atTop) (hlb : l < b 0) :
    ∃ ft : unitInterval → M → ℝ,
      IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) ft ∧ ft 0 = f ∧
      (∃ U ∈ 𝓝ˢ (f ⁻¹' Iic a), ∀ t, ∀ x ∈ U, ft t x = f x) ∧
      (∀ t, MapsTo (ft t) (f ⁻¹' Ioi a) (Ioi a)) ∧
      (∃ c : ℕ → unitInterval → ℝ, IsRegularBarrier E ft c ∧ (∀ k, c k 0 = b k) ∧
        ∀ k t, a < c k t) ∧
      ∃ J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M, IsSteinStructureOn J' ω X (ft 1) ⊤ ∧
        ∃ G : Opens M, f ⁻¹' Iic a ⊆ G ∧ ∀ x ∈ G, J'.toEndomorphism x = J.toEndomorphism x := by
  have hf := hW.isGeneralizedMorse.contMDiff.continuous
  -- A level `c > l` with `{f ≤ c} ⊆ O`, and a level `l'` above `l` and below `c` and `b 0`.
  obtain ⟨c, ⟨hlc, -⟩, hcO, -⟩ := exists_mem_Ioo_preimage_Iic_subset hf (lt_add_one l)
    (hW.isProperMap.isCompact_preimage_Iic hW.bddBelow _) O.isOpen hlO
  obtain ⟨l', hll', hl'⟩ := exists_between (lt_min hlc hlb)
  have hl'c : l' < c := hl'.trans_le (min_le_left _ _)
  have hl'b : l' < b 0 := hl'.trans_le (min_le_right _ _)
  have hcrit' : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l' := fun x hx ↦
    (show f x < l from hcrit hx).trans hll'
  -- The convex reparametrization `κ`, the identity on `(-∞, l']`, blowing up at `c`.
  obtain ⟨κ, hκ, hκl, -, -, hmono, -, hκt, hκc⟩ := exists_contDiffOn_Iio_tendsto_atTop hl'c
  have hg := hW.comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit' hκt
  have hfg := (hW.eqOn_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit').symm
  obtain ⟨hH, hbar⟩ := hW.isWeinsteinHomotopy_one_sub_mul_add_mul hg hfg hcrit'
  obtain ⟨U, hU, hUf⟩ := exists_mem_nhdsSet_forall_one_sub_mul_add_mul_eq hf hfg (ha.trans hll')
  refine ⟨_, hH, funext fun x ↦ by simp, ⟨U, hU, fun t ↦ hUf t⟩, fun t ↦
    mapsTo_one_sub_mul_add_mul_preimage_Ioi hfg
      (fun x ↦ hW.lt_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit')
      (ha.trans hll').le t.property,
    ⟨fun k _ ↦ b k, hbar b hb hbt hl'b, fun _ ↦ rfl, fun k _ ↦
      (ha.trans hll').trans (hl'b.trans_le (hb.monotone k.zero_le))⟩, _, ?_,
    hf.sublevelOpens l', fun x (hx : f x ≤ a) ↦ (Continuous.mem_sublevelOpens _).2
      (hx.trans_lt (ha.trans hll')), fun x hx ↦
      hW.localPullback_sublevelTimeChangeDiffeomorph_symm_toEndomorphism_of_le hκ hκl hmono hκc
        hcrit' J ((Continuous.mem_sublevelOpens _).1 hx).le⟩
  -- At time `1` the function is the end function, which is Stein on `⊤` for the pulled-back
  -- almost complex structure.
  simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  exact hW.isSteinStructureOn_top_comp_sublevelTimeChangeDiffeomorph_symm hκ hκl hmono hκc hcrit'
    hS fun x (hx : f x < c) ↦ hcO hx.le

end Stein

end SymplecticGeometry

end
