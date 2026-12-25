/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Lie.LeftTrivializedCurve.Deriv
import SymplecticGeometry.Geometry.Lie.LeftTrivializedCurve.LocalExistence
import SymplecticGeometry.Topology.Order.LocalToGlobal

/-!
# Global curves with a prescribed left-trivialized derivative

Let `G` be a real Lie group of class `C²` modelled on a complete space with a boundaryless model,
and let `ξ : ℝ → 𝔤` be a continuous curve in its Lie algebra `𝔤 = GroupLieAlgebra I G`. For
every `g₀ : G` there is exactly one curve `g : ℝ → G` with `g 0 = g₀` and left-trivialized
derivative `ξ` at every time, `g⁻¹ g' = ξ` in matrix notation. This file proves this and defines
that curve, `leftTrivializedCurve ξ g₀`.

## Main definitions

* `SymplecticGeometry.leftTrivializedCurve ξ g₀`: the curve through `g₀` at time `0` with
  left-trivialized derivative `ξ`.

## Main results

* `SymplecticGeometry.existsUnique_hasLeftTrivializedDerivOn_univ`: existence and uniqueness of
  the curve.
* `SymplecticGeometry.leftTrivializedCurve_zero`,
  `SymplecticGeometry.hasLeftTrivializedDerivOn_leftTrivializedCurve`: its value at `0` and its
  derivative.
* `SymplecticGeometry.eq_leftTrivializedCurve`: every curve with these two properties is it.
* `SymplecticGeometry.leftTrivializedCurve_mul`: the curve from `a * g₀` is the left translate by
  `a` of the curve from `g₀`.
* `SymplecticGeometry.leftTrivializedCurve_const`: for a constant `ξ = v`, the curve is Tau Ceti's
  `mulInvariantIntegralCurve v g₀`, the integral curve of the left-invariant vector field of `v`.

## Implementation notes

The local existence theorem
`exists_pos_forall_mem_Icc_exists_hasMFDerivAt_mfderiv_inv_mul_eq` gives, for a compact interval
of times, a time `ε > 0` such that solutions through `1` starting at any time of the interval
exist for a time `ε`. Translated on the left (`HasLeftTrivializedDerivOn.const_mul`), they give
around each time an open interval on which solutions through every value at every time of it
exist. Together with uniqueness (`HasLeftTrivializedDerivOn.eqOn`), this is what the gluing
lemma `exists_forall_of_locally_exists_of_unique` needs, for the property of having
left-trivialized derivative `ξ` on a neighbourhood of a time; it gives the global solution.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013), Lemma
  9.15.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {ξ : ℝ → GroupLieAlgebra I G}

/-- Near each time `t` there is an open interval around `t` such that, through every value at
every time of it, some curve has left-trivialized derivative `ξ` on all of it. -/
private theorem exists_pos_forall_mem_Ioo_exists_hasLeftTrivializedDerivOn [CompleteSpace E]
    [I.Boundaryless] {n : ℕ∞ω} [LieGroup I n G] (hn : 2 ≤ n) (hξ : Continuous ξ) (t : ℝ) :
    ∃ δ > 0, ∀ t' ∈ Ioo (t - δ) (t + δ), ∀ x : G, ∃ g : ℝ → G, g t' = x ∧
      HasLeftTrivializedDerivOn g ξ (Ioo (t - δ) (t + δ)) := by
  have : LieGroup I 1 G := LieGroup.of_le (le_trans (by norm_num) hn)
  obtain ⟨ε, hε, hloc⟩ :=
    exists_pos_forall_mem_Icc_exists_hasMFDerivAt_mfderiv_inv_mul_eq hn hξ (t - 1) (t + 1)
  refine ⟨min 1 (ε / 2), by positivity, fun t' ht' x ↦ ?_⟩
  have h1 := min_le_left 1 (ε / 2)
  have h2 := min_le_right 1 (ε / 2)
  obtain ⟨γ, hγ₀, hγ⟩ := hloc t' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  refine ⟨fun s ↦ x * γ s, by simp [hγ₀], ?_⟩
  refine (((hasLeftTrivializedDerivOn_iff_of_isOpen isOpen_Ioo).2 hγ).const_mul x).mono ?_
  exact Ioo_subset_Ioo (by linarith [ht'.2]) (by linarith [ht'.1])

/-- **Existence.** For a continuous curve `ξ` in the Lie algebra of a Lie group of class `C²`
modelled on a complete space with a boundaryless model, and `g₀ : G`, some curve `g : ℝ → G`
with `g 0 = g₀` has left-trivialized derivative `ξ` at every time. -/
theorem exists_hasLeftTrivializedDerivOn_univ [CompleteSpace E] [I.Boundaryless] {n : ℕ∞ω}
    [LieGroup I n G] (hn : 2 ≤ n) (hξ : Continuous ξ) (g₀ : G) :
    ∃ g : ℝ → G, g 0 = g₀ ∧ HasLeftTrivializedDerivOn g ξ univ := by
  have : LieGroup I 1 G := LieGroup.of_le (le_trans (by norm_num) hn)
  -- The property glued: `g` has left-trivialized derivative `ξ` on a neighbourhood of `r`.
  let p : ℝ → (ℝ → G) → Prop := fun r g ↦ ∃ U ∈ 𝓝 r, HasLeftTrivializedDerivOn g ξ U
  -- On an open set, having the property at each point is having the derivative on the set.
  have hpOn {s : Set ℝ} (hs : IsOpen s) {g : ℝ → G} (hg : ∀ r ∈ s, p r g) :
      HasLeftTrivializedDerivOn g ξ s := by
    refine (hasLeftTrivializedDerivOn_iff_of_isOpen hs).2 fun r hr ↦ ?_
    obtain ⟨U, hU, hgU⟩ := hg r hr
    exact (hasLeftTrivializedDerivOn_iff_of_isOpen isOpen_interior).1
      (hgU.mono interior_subset) r (mem_interior_iff_mem_nhds.2 hU)
  have hp (r : ℝ) (f g : ℝ → G) (hfg : ∀ᶠ s in 𝓝 r, f s = g s) (hf : p r f) : p r g := by
    obtain ⟨U, hU, hfU⟩ := hf
    exact ⟨U ∩ {s | f s = g s}, inter_mem hU hfg,
      (hfU.mono inter_subset_left).congr fun s hs ↦ hs.2.symm⟩
  have hex (t : ℝ) : ∃ U ∈ 𝓝 t, ∀ t' ∈ U, ∀ g : ℝ → G, p t' g →
      ∃ f : ℝ → G, f t' = g t' ∧ ∀ r ∈ U, p r f := by
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_mem_Ioo_exists_hasLeftTrivializedDerivOn hn hξ t
    refine ⟨Ioo (t - δ) (t + δ), Ioo_mem_nhds (by linarith) (by linarith), fun t' ht' g _ ↦ ?_⟩
    obtain ⟨f, hft', hf⟩ := h t' ht' (g t')
    exact ⟨f, hft', fun r hr ↦ ⟨_, isOpen_Ioo.mem_nhds hr, hf⟩⟩
  have huniq (a b : ℝ) (f g : ℝ → G) (hf : ∀ r ∈ Ioo a b, p r f) (hg : ∀ r ∈ Ioo a b, p r g)
      (t : ℝ) (ht : t ∈ Ioo a b) (hfg : f t = g t) : ∀ r ∈ Ioo a b, f r = g r :=
    (hpOn isOpen_Ioo hf).eqOn (hpOn isOpen_Ioo hg) isPreconnected_Ioo ht hfg
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_mem_Ioo_exists_hasLeftTrivializedDerivOn hn hξ 0
  obtain ⟨f₀, hf₀, hf₀δ⟩ := h 0 ⟨by linarith, by linarith⟩ g₀
  obtain ⟨g, hg₀, hg⟩ := exists_forall_of_locally_exists_of_unique hp hex huniq
    (⟨Ioo (0 - δ) (0 + δ), Ioo_mem_nhds (by linarith) (by linarith), hf₀δ⟩ : p 0 f₀)
  exact ⟨g, hg₀.trans hf₀, hpOn isOpen_univ fun r _ ↦ hg r⟩

/-- **Existence and uniqueness.** For a continuous curve `ξ` in the Lie algebra of a Lie group of
class `C²` modelled on a complete space with a boundaryless model, and `g₀ : G`, exactly one curve
`g : ℝ → G` with `g 0 = g₀` has left-trivialized derivative `ξ` at every time. -/
theorem existsUnique_hasLeftTrivializedDerivOn_univ [CompleteSpace E] [I.Boundaryless]
    {n : ℕ∞ω} [LieGroup I n G] (hn : 2 ≤ n) (hξ : Continuous ξ) (g₀ : G) :
    ∃! g : ℝ → G, g 0 = g₀ ∧ HasLeftTrivializedDerivOn g ξ univ := by
  have : LieGroup I 1 G := LieGroup.of_le (le_trans (by norm_num) hn)
  obtain ⟨g, hg₀, hg⟩ := exists_hasLeftTrivializedDerivOn_univ hn hξ g₀
  refine ⟨g, ⟨hg₀, hg⟩, fun h ⟨hh₀, hh⟩ ↦ funext fun t ↦ ?_⟩
  exact hh.eqOn hg isPreconnected_univ (mem_univ 0) (hh₀.trans hg₀.symm) (mem_univ t)

/-- The curve `g : ℝ → G` with `g 0 = g₀` and left-trivialized derivative `ξ` at every time,
`g⁻¹ g' = ξ`. It exists, and is unique, when `G` is a Lie group of class `C²` modelled on a
complete space with a boundaryless model and `ξ` is continuous
(`existsUnique_hasLeftTrivializedDerivOn_univ`); otherwise it is an arbitrary curve. -/
def leftTrivializedCurve (ξ : ℝ → GroupLieAlgebra I G) (g₀ : G) : ℝ → G :=
  Classical.epsilon fun g : ℝ → G ↦ g 0 = g₀ ∧ HasLeftTrivializedDerivOn g ξ univ

/-- The definition of `leftTrivializedCurve`. -/
theorem leftTrivializedCurve_def (g₀ : G) : leftTrivializedCurve ξ g₀ =
    Classical.epsilon fun g : ℝ → G ↦ g 0 = g₀ ∧ HasLeftTrivializedDerivOn g ξ univ :=
  (rfl)

variable [CompleteSpace E] [I.Boundaryless] {n : ℕ∞ω} [LieGroup I n G]

/-- `leftTrivializedCurve ξ g₀` takes the value `g₀` at `0` and has left-trivialized derivative
`ξ` at every time. -/
theorem leftTrivializedCurve_spec (hn : 2 ≤ n) (hξ : Continuous ξ) (g₀ : G) :
    leftTrivializedCurve ξ g₀ 0 = g₀ ∧
      HasLeftTrivializedDerivOn (leftTrivializedCurve ξ g₀) ξ univ :=
  Classical.epsilon_spec (exists_hasLeftTrivializedDerivOn_univ hn hξ g₀)

/-- `leftTrivializedCurve ξ g₀` takes the value `g₀` at time `0`. -/
theorem leftTrivializedCurve_zero (hn : 2 ≤ n) (hξ : Continuous ξ) (g₀ : G) :
    leftTrivializedCurve ξ g₀ 0 = g₀ :=
  (leftTrivializedCurve_spec hn hξ g₀).1

/-- `leftTrivializedCurve ξ g₀` has left-trivialized derivative `ξ` at every time. -/
theorem hasLeftTrivializedDerivOn_leftTrivializedCurve (hn : 2 ≤ n) (hξ : Continuous ξ)
    (g₀ : G) : HasLeftTrivializedDerivOn (leftTrivializedCurve ξ g₀) ξ univ :=
  (leftTrivializedCurve_spec hn hξ g₀).2

/-- **Uniqueness.** A curve with value `g₀` at time `0` and left-trivialized derivative `ξ` at
every time is `leftTrivializedCurve ξ g₀`. -/
theorem eq_leftTrivializedCurve (hn : 2 ≤ n) (hξ : Continuous ξ) {g : ℝ → G} {g₀ : G}
    (hg₀ : g 0 = g₀) (hg : HasLeftTrivializedDerivOn g ξ univ) :
    g = leftTrivializedCurve ξ g₀ :=
  (existsUnique_hasLeftTrivializedDerivOn_univ hn hξ g₀).unique ⟨hg₀, hg⟩
    (leftTrivializedCurve_spec hn hξ g₀)

/-- **Left translation.** The curve from `a * g₀` is the left translate by `a` of the curve from
`g₀`. -/
theorem leftTrivializedCurve_mul (hn : 2 ≤ n) (hξ : Continuous ξ) (a g₀ : G) :
    leftTrivializedCurve ξ (a * g₀) = fun t ↦ a * leftTrivializedCurve ξ g₀ t := by
  have : LieGroup I 1 G := LieGroup.of_le (le_trans (by norm_num) hn)
  exact (eq_leftTrivializedCurve hn hξ (by rw [leftTrivializedCurve_zero hn hξ])
    ((hasLeftTrivializedDerivOn_leftTrivializedCurve hn hξ g₀).const_mul a)).symm

/-- The curve from `g₀` is the left translate by `g₀` of the curve from `1`. -/
theorem leftTrivializedCurve_apply_eq_mul (hn : 2 ≤ n) (hξ : Continuous ξ) (g₀ : G) (t : ℝ) :
    leftTrivializedCurve ξ g₀ t = g₀ * leftTrivializedCurve ξ 1 t := by
  rw [← congrFun (leftTrivializedCurve_mul hn hξ g₀ 1) t, mul_one]

/-- For a constant curve `ξ = v` in the Lie algebra, `leftTrivializedCurve` is Tau Ceti's
`mulInvariantIntegralCurve v g₀`, the integral curve through `g₀` of the left-invariant vector
field of `v`. -/
theorem leftTrivializedCurve_const [LieGroup I (minSmoothness ℝ 3) G] [T2Space G]
    (v : GroupLieAlgebra I G) (g₀ : G) :
    leftTrivializedCurve (fun _ ↦ v) g₀ = mulInvariantIntegralCurve v g₀ := by
  have : LieGroup I 1 G := LieGroup.of_le (n := minSmoothness ℝ 3) (by norm_num)
  refine (eq_leftTrivializedCurve (n := minSmoothness ℝ 3) (by norm_num) continuous_const
    (mulInvariantIntegralCurve_zero v g₀) (hasLeftTrivializedDerivOn_iff.2 fun t _ ↦ ?_)).symm
  exact (isMIntegralCurve_mulInvariantIntegralCurve v g₀ t).hasMFDerivWithinAt

end SymplecticGeometry

end
