/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Spanning
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Surjective

/-!
# One family of slab perturbations that spans along a compact set of orbits

Let `X₀` be a pseudo-gradient adapted to a function `f` on a compact Hausdorff manifold
modelled on a finite-dimensional space, `c₁ < c₂` two values, `T > 0` a time, and `C` a compact set
of regular points of `f` such that, for every `x ∈ C`, `c₁ < f x` and `f (flowOf X₀ T x) < c₂`.
This file finds one finite family `Y` of smooth vector fields, all vanishing outside one compact
subset of the slab `f⁻¹(c₁, c₂)`, such that at every `x ∈ C` the range of the derivative at
`s = 0` of `s ↦ flowOf (X₀ + ∑ i, s i • Y i) T x` and the line of `X₀` at `flowOf X₀ T x` together
span the tangent space there, and such that this persists, with the perturbed field and end point,
for all parameters `s` of small norm. It is the step of transversality by perturbation in one slab:
for levels `c < c₁ < c₂ < c₃` such that `f⁻¹[c, c₃]` has no critical point, `C` a compact
subset of `f⁻¹(c₃)` and `T` such that `flowOf X₀ T` carries `C` into `f⁻¹(c, c₁)`, the hypotheses
hold, and the slab `f⁻¹(c₁, c₂)` contains no critical point, so that small perturbations by `Y`
stay adapted (`TauCeti.IsAdaptedPseudoGradient.exists_pos_forall_norm_lt_add_sum_smul`).

The proof assembles three results. Since `f` strictly decreases along the orbit of a regular point
(`TauCeti.IsAdaptedPseudoGradient.strictAnti_flow_of_mfderiv_ne_zero`), the orbit of each `x ∈ C`
takes a value of `(c₁, c₂)` at some time `σ₀ ∈ [0, T]`, by intermediate values, and passes through
that point only once. So `TauCeti.exists_range_mfderiv_flowOf_add_sum_smul_eq_top` gives a family
supported in the slab whose parameter derivative at `x` is onto. Finitely many of these families
cover `C`, and their union spans at every point of `C`
(`TauCeti.exists_forall_range_mfderiv_flowOf_add_sum_smul_zero_sup_span_eq_top`). The
persistence is `TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top`.

This is the analogue on a manifold, for perturbations of the field rather than of a function, of
Tau Ceti's `TauCeti.exists_admissible_forall_mem_range_fderiv_perturbedFlow_sup_span_eq_top`
(`TauCeti/Analysis/Calculus/Morse/MorseSmale/Surjective.lean`), whose covering of a compact set by
finitely many families the proof follows, and of the slab step
`TauCeti.exists_slab_admissible_family`
(`TauCeti/Analysis/Calculus/Morse/MorseSmale/Generic/Basic.lean`).

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top`:
  one finite family of fields supported in a compact subset of the slab spans at every point of
  `C`, and keeps spanning for small parameters.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **One family of slab perturbations spans along a compact set of orbits, and keeps spanning.**
On a compact Hausdorff manifold modelled on a finite-dimensional space, let `X₀` be a
pseudo-gradient adapted to a function `f`, `c₁ < c₂`, `T > 0`, and `C` a compact set of
regular points of `f` with `c₁ < f x` and `f (flowOf X₀ T x) < c₂` for every `x ∈ C`. Then there
are finitely many smooth vector fields `Y i`, all vanishing outside one compact subset `K` of the
slab `f⁻¹(c₁, c₂)`, such that

* for every `x ∈ C`, the range of the derivative at `s = 0` of
  `s ↦ flowOf (X₀ + ∑ i, s i • Y i) T x` and the line of `X₀` at `flowOf X₀ T x` together span the
  tangent space there;
* for some `δ > 0`, every parameter `s` with `‖s‖ < δ` and every `x ∈ C`, the range of the
  derivative at `s` and the line of `X₀ + ∑ i, s i • Y i` at `flowOf (X₀ + ∑ i, s i • Y i) T x`
  together span the tangent space there.

This is the analogue, for perturbations of the field on a manifold, of Tau Ceti's
`TauCeti.exists_admissible_forall_mem_range_fderiv_perturbedFlow_sup_span_eq_top`, where the
perturbations are those of a function on a vector space. -/
theorem IsAdaptedPseudoGradient.exists_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top
    (hX₀ : IsAdaptedPseudoGradient f X₀) {c₁ c₂ T : ℝ} (hc : c₁ < c₂)
    (hT : 0 < T) {C : Set M} (hC : IsCompact C)
    (hCreg : ∀ x ∈ C, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) (hC₁ : ∀ x ∈ C, c₁ < f x)
    (hC₂ : ∀ x ∈ C, f (flowOf X₀ T x) < c₂) :
    ∃ (n : ℕ) (Y : Fin n → (p : M) → TangentSpace 𝓘(ℝ, E) p) (K : Set M),
      IsCompact K ∧ K ⊆ f ⁻¹' Ioo c₁ c₂ ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun p ↦ (⟨p, Y i p⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧
      (∀ i, ∀ p ∉ K, Y i p = 0) ∧
      (∀ x ∈ C, LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
          (fun s : Fin n → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤) ∧
      ∃ δ > 0, ∀ s : Fin n → ℝ, ‖s‖ < δ → ∀ x ∈ C,
        LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
            (fun s : Fin n → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) s).toLinearMap ⊔
          (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) T x)) = ⊤ := by
  have hW : IsOpen (f ⁻¹' Ioo c₁ c₂) := isOpen_Ioo.preimage hX₀.mdifferentiable.continuous
  -- For each `x ∈ C`, a family supported in the slab whose parameter derivative at `x` is onto;
  -- then one family for all of `C`.
  obtain ⟨n, Y, K, hK, hKW, hY, hYK, hspan⟩ :=
    exists_forall_range_mfderiv_flowOf_add_sum_smul_zero_sup_span_eq_top (m := ∞) (by simp)
      (hX₀.contMDiff.of_le (by simp)) hC
      fun x hx ↦ by
        obtain ⟨σ₀, hσ₀, hslab, hret⟩ := hX₀.exists_mem_Icc_apply_flowOf_mem_Ioo hc hT
          (hCreg x hx) (hC₁ x hx) (hC₂ x hx)
        obtain ⟨n, Y, K, hK, hKW, hY, hYK, hsurj⟩ := exists_range_mfderiv_flowOf_add_sum_smul_eq_top
          hX₀.contMDiff hT hσ₀ hret (hW.mem_nhds hslab)
        exact ⟨n, Y, K, hK, hKW, hY, hYK, by rw [hsurj, top_sup_eq]⟩
  exact ⟨n, Y, K, hK, hKW, hY, hYK, hspan,
    exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top
      (hX₀.contMDiff.of_le (by simp)) (fun i ↦ (hY i).of_le (by simp)) hC hspan⟩

end TauCeti

end
