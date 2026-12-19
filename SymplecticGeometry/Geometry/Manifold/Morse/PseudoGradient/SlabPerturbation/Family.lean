/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Spanning
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Surjective
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow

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
supported in the slab whose parameter derivative at `x` is onto. Spanning is an open condition in
the start point (`TauCeti.isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`),
so finitely many of these families cover `C`; their union spans at every point of `C`, since
enlarging a family enlarges the range (`TauCeti.range_mfderiv_flowOf_add_sum_smul_le`). The
persistence is `TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`.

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

/-- The orbit of a regular point `x` with `c₁ < f x` and `f (flowOf X₀ T x) < c₂` meets the slab
`f⁻¹(c₁, c₂)` at a time `σ₀ ∈ [0, T]`, and passes through that point only at `σ₀`. -/
private theorem IsAdaptedPseudoGradient.exists_mem_Icc_apply_flowOf_mem_Ioo
    (hX₀ : IsAdaptedPseudoGradient f X₀) {c₁ c₂ T : ℝ} (hc : c₁ < c₂)
    (hT : 0 < T) {x : M} (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) (hx₁ : c₁ < f x)
    (hx₂ : f (flowOf X₀ T x) < c₂) :
    ∃ σ₀ ∈ Icc 0 T, f (flowOf X₀ σ₀ x) ∈ Ioo c₁ c₂ ∧
      ∀ u ∈ Icc 0 T, flowOf X₀ u x = flowOf X₀ σ₀ x → u = σ₀ := by
  rw [hX₀.flowOf_eq_flow] at hx₂ ⊢
  set g : ℝ → ℝ := fun t ↦ f (hX₀.flow t x)
  have hanti : StrictAnti g := hX₀.strictAnti_flow_of_mfderiv_ne_zero hx
  have hg0 : g 0 = f x := by simp [g]
  have hg : Continuous g :=
    hX₀.mdifferentiable.continuous.comp
      (hX₀.contMDiff_flow_uncurry.continuous.comp (continuous_id.prodMk continuous_const))
  have hgT : g T < g 0 := hanti hT
  -- A value of `(c₁, c₂)` between `g T` and `g 0`.
  set v := (max c₁ (g T) + min c₂ (g 0)) / 2
  have hlt : max c₁ (g T) < min c₂ (g 0) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hc, hg0 ▸ hx₁⟩, hx₂, hgT⟩
  have hv₁ : max c₁ (g T) < v := by simp only [v]; linarith
  have hv₂ : v < min c₂ (g 0) := by simp only [v]; linarith
  obtain ⟨σ₀, hσ₀, hgσ₀⟩ := intermediate_value_Icc' hT.le hg.continuousOn
    ⟨(le_max_right _ _).trans hv₁.le, hv₂.le.trans (min_le_right _ _)⟩
  refine ⟨σ₀, hσ₀, ?_, fun u _ hu ↦ hanti.injective (congrArg f hu)⟩
  -- The goal is about `f (hX₀.flow σ₀ x)`, which is `g σ₀` by the definition of `g`.
  change g σ₀ ∈ Ioo c₁ c₂
  rw [hgσ₀]
  exact ⟨(le_max_left _ _).trans_lt hv₁, hv₂.trans_le (min_le_left _ _)⟩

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
  classical
  have hW : IsOpen (f ⁻¹' Ioo c₁ c₂) := isOpen_Ioo.preimage hX₀.mdifferentiable.continuous
  -- The results of `Spanning.lean` compose the parameter derivative with a map `L` into the
  -- parameter space; here `L` is the identity. The parameter derivative's domain is a tangent
  -- space of the parameter space, which `ContinuousLinearMap.comp_id` sees as another type, so
  -- `erw` is needed to unfold it.
  have hid : ∀ {k : ℕ} {s : Fin k → ℝ} {p : M}
      (A : TangentSpace 𝓘(ℝ, Fin k → ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, E) p),
      LinearMap.range (A.comp (ContinuousLinearMap.id ℝ (Fin k → ℝ))).toLinearMap =
        LinearMap.range A.toLinearMap := fun A ↦ by
    erw [A.comp_id]
    rfl
  -- For each `x ∈ C`, a family supported in the slab whose parameter derivative at `x` is onto.
  have hpt : ∀ x : C, ∃ (n : ℕ) (Y : Fin n → (p : M) → TangentSpace 𝓘(ℝ, E) p) (K : Set M),
      IsCompact K ∧ K ⊆ f ⁻¹' Ioo c₁ c₂ ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun p ↦ (⟨p, Y i p⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧
      (∀ i, ∀ p ∉ K, Y i p = 0) ∧
      LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
        (fun s : Fin n → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).toLinearMap = ⊤ := fun x ↦ by
    obtain ⟨σ₀, hσ₀, hslab, hret⟩ := hX₀.exists_mem_Icc_apply_flowOf_mem_Ioo hc hT
      (hCreg x x.property) (hC₁ x x.property)
      (hC₂ x x.property)
    exact exists_range_mfderiv_flowOf_add_sum_smul_eq_top hX₀.contMDiff hT hσ₀ hret
      (hW.mem_nhds hslab)
  choose n Y K hK hKW hY hYK hsurj using hpt
  -- The start points near which the family of `x` spans at the parameter `0`.
  set U : C → Set M := fun x ↦ {x' | ((T, x', 0) : ℝ × M × (Fin (n x) → ℝ)) ∈
    {q : ℝ × M × (Fin (n x) → ℝ) |
      LinearMap.range ((mfderiv 𝓘(ℝ, Fin (n x) → ℝ) 𝓘(ℝ, E)
          (fun s ↦ flowOf (X₀ + ∑ i, s i • Y x i) q.1 q.2.1) q.2.2).comp
            (ContinuousLinearMap.id ℝ _)).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, q.2.2 i • Y x i) (flowOf (X₀ + ∑ i, q.2.2 i • Y x i) q.1 q.2.1)) = ⊤}}
  have hU : ∀ x : C, U x ∈ 𝓝 (x : M) := fun x ↦ by
    refine ((isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top hX₀.contMDiff
      (hY x) (ContinuousLinearMap.id ℝ _)).preimage
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).mem_nhds ?_
    simp only [mem_preimage, mem_ofPred_eq, id_eq, hid]
    rw [hsurj x, top_sup_eq]
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun x hx ↦ U ⟨x, hx⟩) fun x hx ↦ hU ⟨x, hx⟩
  -- The union of the families of the points of `t`, indexed by `Fin N`.
  let e := Fintype.equivFin (Σ j : t, Fin (n j))
  let Z : Fin (Fintype.card (Σ j : t, Fin (n j))) → (p : M) → TangentSpace 𝓘(ℝ, E) p :=
    fun k ↦ Y (e.symm k).1 (e.symm k).2
  have hZ : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun p ↦ (⟨p, Z k p⟩ : TangentBundle 𝓘(ℝ, E) M)) := fun k ↦ hY _ _
  have hspan : ∀ x ∈ C, LinearMap.range
      (mfderiv 𝓘(ℝ, Fin (Fintype.card (Σ j : t, Fin (n j))) → ℝ) 𝓘(ℝ, E)
        (fun s : Fin (Fintype.card (Σ j : t, Fin (n j))) → ℝ ↦
          flowOf (X₀ + ∑ i, s i • Z i) T x) 0).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤ := fun x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
    have hle := range_mfderiv_flowOf_add_sum_smul_le (Z := Y j) hX₀.contMDiff hZ
      (fun i ↦ e ⟨⟨j, hj⟩, i⟩) (fun i ↦ by dsimp only [Z]; rw [e.symm_apply_apply]) T x
    have hxj' : LinearMap.range (mfderiv 𝓘(ℝ, Fin (n j) → ℝ) 𝓘(ℝ, E)
        (fun s : Fin (n j) → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y j i) T x) 0).toLinearMap ⊔
          (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤ := by
      have h0 : X₀ + ∑ i, (0 : Fin (n j) → ℝ) i • Y j i = X₀ := by simp
      simp only [U, mem_ofPred_eq, Subtype.coe_eta, ContinuousLinearMap.comp_id] at hxj
      rwa [h0] at hxj
    exact eq_top_iff.2 (hxj' ▸ sup_le_sup_right hle _)
  obtain ⟨δ, hδ, hδspan⟩ :=
    exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top hX₀.contMDiff hZ
      (ContinuousLinearMap.id ℝ _) hC (by simpa only [hid] using hspan)
  refine ⟨_, Z, ⋃ j : t, K j, isCompact_iUnion fun j ↦ hK j, iUnion_subset fun j ↦ hKW j, hZ,
    fun k p hp ↦ hYK _ _ p fun h ↦ hp (mem_iUnion.2 ⟨_, h⟩), hspan, δ, hδ, fun s hs x hx ↦ ?_⟩
  simpa only [hid] using hδspan s hs x hx

end TauCeti

end
