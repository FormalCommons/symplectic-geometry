/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Small perturbations of an adapted pseudo-gradient supported away from the critical points

Let `X₀` be a pseudo-gradient adapted to a `C¹` function `f` (`TauCeti.IsAdaptedPseudoGradient`),
and let `Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x` be a finite family of smooth vector fields,
each vanishing outside a compact set `K` on which `f` has no critical point. For `s : ι → ℝ`
consider the field `X₀ + ∑ i, s i • Y i`. Off `K` it is `X₀`, so it is `X₀` near every critical
point; on `K` the derivative `df(X₀)` is negative and bounded away from `0` by compactness, while
each `df(Y i)` is bounded. So for small `s` the field is again an adapted pseudo-gradient.

This is the first step of a transversality argument after Audin and Damian, in which the
pseudo-gradient is perturbed in a region that contains no critical point.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.of_eventuallyEq`: a smooth field that agrees with an adapted
  pseudo-gradient near each critical point, and along which `f` strictly decreases at the
  regular points, is an adapted pseudo-gradient. The Morse chart at a critical point is that of
  the given field, restricted to an open set on which the two fields agree, as in Tau Ceti's
  `TauCeti.IsAdaptedPseudoGradient.rateDampedField`.
* `SymplecticGeometry.add_sum_smul_apply_of_notMem`, `SymplecticGeometry.eqOn_add_sum_smul_compl`:
  the perturbed field is `X₀` off `K`.
* `TauCeti.IsAdaptedPseudoGradient.exists_pos_forall_norm_lt_add_sum_smul`: there is `ε > 0` such
  that `X₀ + ∑ i, s i • Y i` is an adapted pseudo-gradient for every `s` with `‖s‖ < ε`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Definition 2.2.1
  (pseudo-gradient fields) and Theorem 2.2.5 (the Smale condition holds for a perturbed
  pseudo-gradient)
-/

public section

open Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **Changing an adapted pseudo-gradient away from the critical points.** Let `X` be a
pseudo-gradient adapted to `f`. A smooth field `X'` that agrees with `X` near each critical point
of `f`, and along which `f` strictly decreases at each regular point, is a pseudo-gradient adapted
to `f`. -/
theorem IsAdaptedPseudoGradient.of_eventuallyEq (hX : IsAdaptedPseudoGradient f X)
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X' x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hdf : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) f x (X' x) < 0)
    (heq : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → X' =ᶠ[𝓝 x] X) :
    IsAdaptedPseudoGradient f X' where
  contMDiff := hX'
  mvfderiv_apply_lt_zero := hdf
  exists_morseChart x hx := by
    obtain ⟨φ, hφ⟩ := hX.exists_morseChart x hx
    obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 (heq x hx)
    refine ⟨φ.restr hso hxs, fun y hy ↦ ?_⟩
    rw [MorseChart.restr_source] at hy
    rw [MorseChart.restr_toChart, OpenPartialHomeomorph.restr_apply, MorseChart.restr_coord,
      MorseChart.restr_weight, hs y hy.2]
    exact hφ y hy.1

end TauCeti

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x} {K : Set M}

/-- At a point where every field of the family `Y` vanishes, the field `X₀ + ∑ i, s i • Y i`
is `X₀`. -/
theorem add_sum_smul_apply_of_forall_eq_zero (s : ι → ℝ) {x : M} (hx : ∀ i, Y i x = 0) :
    (X₀ + ∑ i, s i • Y i) x = X₀ x := by
  simp [Finset.sum_apply, hx]

/-- If every field of the family `Y` vanishes outside `K`, the field `X₀ + ∑ i, s i • Y i` is
`X₀` at each point outside `K`. -/
theorem add_sum_smul_apply_of_notMem (hY : ∀ i, ∀ x ∉ K, Y i x = 0) (s : ι → ℝ) {x : M}
    (hx : x ∉ K) : (X₀ + ∑ i, s i • Y i) x = X₀ x :=
  add_sum_smul_apply_of_forall_eq_zero s fun i ↦ hY i x hx

/-- If every field of the family `Y` vanishes outside `K`, the field `X₀ + ∑ i, s i • Y i`
agrees with `X₀` on the complement of `K`. -/
theorem eqOn_add_sum_smul_compl (hY : ∀ i, ∀ x ∉ K, Y i x = 0) (s : ι → ℝ) :
    EqOn (X₀ + ∑ i, s i • Y i) X₀ Kᶜ :=
  fun _ hx ↦ add_sum_smul_apply_of_notMem hY s hx

end SymplecticGeometry

namespace TauCeti

open SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x} {K : Set M}

/-- **Small perturbations supported away from the critical points stay adapted.** Let `X₀` be a
pseudo-gradient adapted to a `C¹` function `f`, and let `Y` be a finite family of smooth vector
fields, each vanishing outside a compact set `K` that contains no critical point of `f`. Then there
is `ε > 0` such that `X₀ + ∑ i, s i • Y i` is a pseudo-gradient adapted to `f` for every
`s : ι → ℝ` of sup norm `‖s‖ < ε`. -/
theorem IsAdaptedPseudoGradient.exists_pos_forall_norm_lt_add_sum_smul [T2Space M]
    (hX₀ : IsAdaptedPseudoGradient f X₀) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f)
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hK : IsCompact K) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    (hKf : ∀ x ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) :
    ∃ ε > 0, ∀ s : ι → ℝ, ‖s‖ < ε → IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i) := by
  -- The derivative of `f` along a smooth field is continuous.
  have hcont : ∀ {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) M)) →
      Continuous fun x ↦ mvfderiv 𝓘(ℝ, E) f x (Z x) := fun hZ ↦
    ((hf.contMDiff_mvfderiv_apply (m := 0) (by simp)).comp (hZ.of_le (by simp))).continuous
  -- On `K`, `df(X₀) ≤ -c` for some `c > 0`, and `|df(Y i)| ≤ B` for every `i`.
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K, mvfderiv 𝓘(ℝ, E) f x (X₀ x) ≤ -c := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne (hcont hX₀.contMDiff).continuousOn
    exact ⟨-mvfderiv 𝓘(ℝ, E) f x₀ (X₀ x₀),
      neg_pos.2 (hX₀.mvfderiv_apply_lt_zero x₀ (hKf x₀ hx₀)), fun x hx ↦ by
        simpa using hmax hx⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, ∀ x ∈ K, ‖mvfderiv 𝓘(ℝ, E) f x (Y i x)‖ ≤ B := by
    choose B hB using fun i ↦ hK.exists_bound_of_continuousOn (hcont (hY i)).continuousOn
    exact ⟨∑ i, |B i|, fun i x hx ↦ (hB i x hx).trans <| (le_abs_self _).trans <|
      Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)⟩
  set C : ℝ := Fintype.card ι * |B|
  refine ⟨c / (C + 1), by positivity, fun s hs ↦ hX₀.of_eventuallyEq ?_ (fun x hx ↦ ?_) ?_⟩
  · have hsum : (∑ i, s i • Y i) = fun x ↦ ∑ i, s i • Y i x := by
      funext x; simp [Finset.sum_apply]
    rw [hsum]
    exact ContMDiff.add_section hX₀.contMDiff
      (ContMDiff.sum_section fun i _ ↦ (hY i).const_smul_section)
  · by_cases hxK : x ∈ K
    · have hsC : ‖s‖ * C < c := by
        calc ‖s‖ * C ≤ ‖s‖ * (C + 1) := by gcongr; linarith
          _ < c := (lt_div_iff₀ (by positivity)).1 hs
      have hle : ∑ i, s i * mvfderiv 𝓘(ℝ, E) f x (Y i x) ≤ ‖s‖ * C := by
        calc ∑ i, s i * mvfderiv 𝓘(ℝ, E) f x (Y i x)
            ≤ ∑ _i : ι, ‖s‖ * |B| := Finset.sum_le_sum fun i _ ↦ by
              refine (le_abs_self _).trans ?_
              rw [abs_mul]
              exact mul_le_mul (by simpa using norm_le_pi_norm s i)
                ((Real.norm_eq_abs _ ▸ hB i x hxK).trans (le_abs_self B))
                (abs_nonneg _) (norm_nonneg s)
          _ = ‖s‖ * C := by simp [C]; ring
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, map_smul,
        smul_eq_mul]
      linarith [hcK x hxK]
    · rw [add_sum_smul_apply_of_notMem hYK s hxK]
      exact hX₀.mvfderiv_apply_lt_zero x hx
  · intro x hx
    have hxK : x ∈ Kᶜ := fun hxK ↦ hKf x hxK hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact add_sum_smul_apply_of_notMem hYK s hy

end TauCeti
