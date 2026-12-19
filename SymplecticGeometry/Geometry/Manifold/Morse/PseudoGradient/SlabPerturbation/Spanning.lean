/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Parametric
import SymplecticGeometry.Geometry.Manifold.Submersion.Family
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Basic

/-!
# Spanning by the parameter derivative of a family of perturbations of a vector field

Let `X₀` and `Y : ι → _` be smooth vector fields on a compact Hausdorff manifold `M` modelled on
a finite-dimensional space, `φₛ = flowOf (X₀ + ∑ i, s i • Y i)` for `s : ι → ℝ`, and
`Dₛ(t, x)` the derivative of `s ↦ φₛ(t, x)` at `s`, a linear map from `ι → ℝ` to the tangent
space at `φₛ(t, x)`. Transversality by perturbation asks that, for a family `Y` chosen well, the
range of `Dₛ(t, x)` and the line of the field `X₀ + ∑ i, s i • Y i` at `φₛ(t, x)` together span
that tangent space. This file shows that this condition is stable:

* it is open in the time, the start point and the parameter, also when `Dₛ(t, x)` is restricted
  to the directions of a continuous linear map `L` into the parameter space;
* if it holds at the parameter `0` and a time `T` at every point of a compact set, it holds there
  for every parameter of small norm;
* enlarging the family only enlarges the range of the derivative at the parameter `0`, so a family
  that contains one that spans also spans;
* if at each point of a compact set some finite family spans at the parameter `0`, one finite
  family does so at every point of the set, with supports in the union of theirs.

The forms without `L` are the case `L = id`.

The openness is that of spanning for any jointly `C¹` family of maps out of a vector space
(`ContMDiffAt.eventually_range_mfderiv_comp_sup_span_eq_top`), applied to the smooth flow
`TauCeti.contMDiff_flowOf_add_sum_smul` seen as a family of maps of the parameter indexed by
`(t, x, s)`, and restricted to the diagonal `(t, x, s) ↦ ((t, x, s), s)`.

These are the analogues, for perturbations of a vector field on a manifold rather than of a
function on a vector space, of Tau Ceti's
`TauCeti.isOpen_setOf_range_fderiv_perturbedFlow_comp_sup_span_eq_top`,
`TauCeti.exists_pos_forall_range_fderiv_perturbedFlow_comp_sup_span_eq_top` and
`TauCeti.range_fst_fderiv_perturbedFlow_inr_le`, whose proofs the first two follow; the third is
proved here by the chain rule, since the flow of the enlarged family restricts to that of the
smaller one. The forms without `L` follow Tau Ceti's
`TauCeti.isOpen_setOf_range_fderiv_perturbedFlow_sup_span_eq_top`,
`TauCeti.isOpen_setOf_range_fderiv_perturbedFlow_zero_sup_span_eq_top` and
`TauCeti.exists_pos_forall_range_fderiv_perturbedFlow_sup_span_eq_top`, and the covering of a
compact set follows the proof of
`TauCeti.exists_admissible_forall_mem_range_fderiv_perturbedFlow_sup_span_eq_top`
(all in `TauCeti/Analysis/Calculus/Morse/MorseSmale/Surjective.lean`).

## Main results

* `TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`: spanning is an
  open condition on the time, the start point and the parameter;
  `TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top` is the case
  `L = id`, and `TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_zero_sup_span_eq_top`
  its restriction to the start point at the parameter `0`.
* `TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`: spanning at
  the parameter `0` on a compact set of start points persists for small parameters, and
  `TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top` is the case
  `L = id`.
* `TauCeti.range_mfderiv_flowOf_add_sum_smul_le`: if every field of a family `Z` is a field of
  `Y`, the range of the derivative at `0` for `Z` lies in that for `Y`.
* `TauCeti.exists_forall_range_mfderiv_flowOf_add_sum_smul_zero_sup_span_eq_top`: families that
  span at the points of a compact set give one family that spans along all of it.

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
  [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Composing a derivative from the tangent space at `s` with the identity of `ι → ℝ` does not
change its range. The domain is `ι → ℝ` only up to unfolding `TangentSpace`, so
`ContinuousLinearMap.comp_id` does not rewrite the forms with `L` at `L = id`. -/
private theorem range_comp_id {s : ι → ℝ} {p : M}
    (A : TangentSpace 𝓘(ℝ, ι → ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, E) p) :
    LinearMap.range (A.comp (ContinuousLinearMap.id ℝ (ι → ℝ))).toLinearMap =
      LinearMap.range A.toLinearMap :=
  LinearMap.range_comp_of_range_eq_top _ LinearMap.range_id

/-- **Spanning by the parameter derivative is an open condition.** On a compact Hausdorff manifold
modelled on a finite-dimensional space, let `X₀` and every `Y i` be smooth vector fields, write
`φₛ = flowOf (X₀ + ∑ i, s i • Y i)`, and let `L : V →L[ℝ] (ι → ℝ)` be a continuous linear map.
The triples `(t, x, s)` at which the range of the derivative at `s` of `s' ↦ φₛ'(t, x)`,
composed with `L`, and the line of `X₀ + ∑ i, s i • Y i` at `φₛ(t, x)` together span the tangent
space at `φₛ(t, x)` form an open subset of `ℝ × M × (ι → ℝ)`. -/
theorem isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] (ι → ℝ)) :
    IsOpen {q : ℝ × M × (ι → ℝ) |
      LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s ↦ flowOf (X₀ + ∑ i, s i • Y i) q.1 q.2.1) q.2.2).comp L).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, q.2.2 i • Y i) (flowOf (X₀ + ∑ i, q.2.2 i • Y i) q.1 q.2.1)) = ⊤} := by
  -- The flow, as a family of maps of the parameter indexed by `(t, x, s)`, is smooth; spanning is
  -- open near `(q₀, q₀.2.2)`, and `q ↦ (q, q.2.2)` is continuous.
  have hF : ContMDiff ((𝓘(ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ι → ℝ))).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, E) ∞
      (fun p : (ℝ × M × (ι → ℝ)) × (ι → ℝ) ↦ flowOf (X₀ + ∑ i, p.2 i • Y i) p.1.1 p.1.2.1) :=
    (contMDiff_flowOf_add_sum_smul le_top hX₀ hY).comp
      (contMDiff_snd.prodMk (contMDiff_fst.fst.prodMk contMDiff_fst.snd.fst))
  have hv : Continuous fun p : (ℝ × M × (ι → ℝ)) × (ι → ℝ) ↦
      (⟨flowOf (X₀ + ∑ i, p.2 i • Y i) p.1.1 p.1.2.1,
        (X₀ + ∑ i, p.2 i • Y i) (flowOf (X₀ + ∑ i, p.2 i • Y i) p.1.1 p.1.2.1)⟩ :
        TangentBundle 𝓘(ℝ, E) M) :=
    ((hX₀.add_sum_smul_param hY).comp (contMDiff_snd.prodMk hF)).continuous
  refine isOpen_iff_mem_nhds.2 fun q₀ hq₀ ↦ ?_
  have hdiag : Continuous fun q : ℝ × M × (ι → ℝ) ↦ (q, q.2.2) :=
    continuous_id.prodMk continuous_snd.snd
  have key := ContMDiffAt.eventually_range_mfderiv_comp_sup_span_eq_top (t₀ := q₀) (x₀ := q₀.2.2)
    (F := fun q s ↦ flowOf (X₀ + ∑ i, s i • Y i) q.1 q.2.1)
    (v := fun p ↦ (X₀ + ∑ i, p.2 i • Y i) (flowOf (X₀ + ∑ i, p.2 i • Y i) p.1.1 p.1.2.1))
    hF.contMDiffAt (by simp) L hv.continuousAt hq₀
  exact hdiag.continuousAt.preimage_mem_nhds key

/-- **Spanning by the parameter derivative is an open condition.** The case `L = id` of
`TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`: the triples
`(t, x, s)` at which the range of the derivative at `s` of `s' ↦ φₛ'(t, x)` and the line of
`X₀ + ∑ i, s i • Y i` at `φₛ(t, x)` together span the tangent space at `φₛ(t, x)` form an open
subset of `ℝ × M × (ι → ℝ)`. -/
theorem isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    IsOpen {q : ℝ × M × (ι → ℝ) |
      LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s ↦ flowOf (X₀ + ∑ i, s i • Y i) q.1 q.2.1) q.2.2).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, q.2.2 i • Y i) (flowOf (X₀ + ∑ i, q.2.2 i • Y i) q.1 q.2.1)) = ⊤} := by
  simpa only [range_comp_id] using
    isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top hX₀ hY
      (ContinuousLinearMap.id ℝ (ι → ℝ))

/-- **Spanning at the parameter `0` is an open condition on the start point.** In the setting of
`TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top`, for a time `T`, the
points `x` at which the range of the derivative at `0` of `s ↦ φₛ(T, x)` and the line of `X₀` at
`flowOf X₀ T x` together span the tangent space there form an open subset of `M`. -/
theorem isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_zero_sup_span_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) (T : ℝ) :
    IsOpen {x : M |
      LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤} := by
  have h0 : X₀ + ∑ i, (0 : ι → ℝ) i • Y i = X₀ := by simp
  have := (isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top hX₀ hY).preimage
    (continuous_const.prodMk (continuous_id.prodMk continuous_const) :
      Continuous fun x : M ↦ ((T, x, 0) : ℝ × M × (ι → ℝ)))
  convert this using 1
  ext x
  rw [preimage_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, h0]

/-- **Spanning at the parameter `0` persists for small parameters.** In the setting of
`TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`, let `C` be a
compact set and `T` a time such that, for every `x ∈ C`, the range of the derivative at `0` of
`s ↦ φₛ(T, x)`, composed with `L`, and the line of `X₀` at `φ₀(T, x) = flowOf X₀ T x` together
span the tangent space there. Then there is `δ > 0` such that for every parameter `s` with
`‖s‖ < δ` and every `x ∈ C`, the range of the derivative at `s`, composed with `L`, and the line
of `X₀ + ∑ i, s i • Y i` at `φₛ(T, x)` together span the tangent space at `φₛ(T, x)`. -/
theorem exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] (ι → ℝ))
    {C : Set M} (hC : IsCompact C) {T : ℝ}
    (hspan : ∀ x ∈ C, LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).comp L).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤) :
    ∃ δ > 0, ∀ s : ι → ℝ, ‖s‖ < δ → ∀ x ∈ C,
      LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) s).comp L).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) T x)) = ⊤ := by
  have hS := isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top hX₀ hY L
  have h0 : X₀ + ∑ i, (0 : ι → ℝ) i • Y i = X₀ := by simp
  have hcont : Continuous fun z : (ι → ℝ) × M ↦ ((T, z.2, z.1) : ℝ × M × (ι → ℝ)) :=
    continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  -- The condition holds near `(0, x)` for each `x ∈ C`, hence for small `s` uniformly on `C`.
  have hev := hC.eventually_forall_of_forall_eventually (x₀ := (0 : ι → ℝ))
    (P := fun s x ↦ ((T, x, s) : ℝ × M × (ι → ℝ)) ∈ _) fun x hx ↦
    hcont.continuousAt.preimage_mem_nhds (hS.mem_nhds (by
      simp only [Set.mem_ofPred_eq]; rw [h0]; exact hspan x hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ, hδ, fun s hs ↦ hball (by rwa [dist_zero_right])⟩

/-- **Spanning at the parameter `0` persists for small parameters.** The case `L = id` of
`TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`: if, for a
compact set `C` and a time `T`, the range of the derivative at `0` of `s ↦ φₛ(T, x)` and the line
of `X₀` at `flowOf X₀ T x` together span the tangent space there for every `x ∈ C`, then there is
`δ > 0` such that for every parameter `s` with `‖s‖ < δ` and every `x ∈ C`, the range of the
derivative at `s` and the line of `X₀ + ∑ i, s i • Y i` at `φₛ(T, x)` together span the tangent
space at `φₛ(T, x)`. -/
theorem exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {C : Set M} (hC : IsCompact C) {T : ℝ}
    (hspan : ∀ x ∈ C, LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤) :
    ∃ δ > 0, ∀ s : ι → ℝ, ‖s‖ < δ → ∀ x ∈ C,
      LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) s).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) T x)) = ⊤ := by
  simpa only [range_comp_id] using
    exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top hX₀ hY
      (ContinuousLinearMap.id ℝ (ι → ℝ)) hC (by simpa only [range_comp_id] using hspan)

/-- **Enlarging the family enlarges the range of the parameter derivative.** Let `X₀` and every
`Y i` be smooth vector fields, as in
`TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`, and `Z : κ → _`
a finite family of fields of `Y`: `Z k = Y (e k)` for a map `e : κ → ι`.
Then for every time `T` and point `x`, the range of the derivative at `0` of
`s ↦ flowOf (X₀ + ∑ k, s k • Z k) T x` is contained in that of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) T x`. For `Y = Sum.elim Z W` and `e = Sum.inl`, a family that
contains `Z` has a parameter derivative at `0` whose range contains that for `Z`. -/
theorem range_mfderiv_flowOf_add_sum_smul_le {κ : Type*} [Fintype κ]
    {Z : κ → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (e : κ → ι) (he : ∀ k, Z k = Y (e k)) (T : ℝ) (x : M) :
    LinearMap.range (mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, E)
        (fun s : κ → ℝ ↦ flowOf (X₀ + ∑ k, s k • Z k) T x) 0).toLinearMap ≤
      LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
        (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).toLinearMap := by
  classical
  -- A parameter for `Z` acts as the parameter for `Y` that sums its entries over each fibre of `e`.
  let R : (κ → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ∑ k with e k = i, ContinuousLinearMap.proj k
  have hfield : ∀ s : κ → ℝ, X₀ + ∑ k, s k • Z k = X₀ + ∑ i, R s i • Y i := fun s ↦ by
    have hR : ∀ i, R s i = ∑ k with e k = i, s k := fun i ↦ by simp [R]
    simp_rw [hR, Finset.sum_smul, he]
    rw [← Finset.sum_fiberwise Finset.univ e (fun k ↦ s k • Y (e k))]
    refine congrArg (X₀ + ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [(Finset.mem_filter.1 hk).2]
  have hfun : (fun s : κ → ℝ ↦ flowOf (X₀ + ∑ k, s k • Z k) T x) =
      (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) ∘ R :=
    funext fun s ↦ by simp only [Function.comp_apply, hfield]
  rw [hfun, mfderiv_comp (0 : κ → ℝ) (mdifferentiable_flowOf_add_sum_smul le_top hX₀ hY T x _)
    R.mdifferentiableAt, R.mfderiv_eq, map_zero]
  exact LinearMap.range_comp_le_range _ _

/-- **One family spans along a compact set.** Let `X₀` be a smooth vector field, `T` a time, `W` a
set and `C` a compact set such that every `x ∈ C` has a finite family `Y` of smooth vector fields,
all vanishing outside one compact subset of `W`, for which the range of the derivative at `0` of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) T x` and the line of `X₀` at `flowOf X₀ T x` together span the
tangent space there. Then one finite family of smooth vector fields, all vanishing outside one
compact subset of `W`, does this at every point of `C`.

Each family spans on an open set of start points
(`TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_zero_sup_span_eq_top`); finitely many
of these cover `C`, and the union of their families spans wherever one of them does
(`TauCeti.range_mfderiv_flowOf_add_sum_smul_le`). -/
theorem exists_forall_range_mfderiv_flowOf_add_sum_smul_zero_sup_span_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {T : ℝ} {W C : Set M} (hC : IsCompact C)
    (hloc : ∀ x ∈ C, ∃ (n : ℕ) (Y : Fin n → (p : M) → TangentSpace 𝓘(ℝ, E) p) (K : Set M),
      IsCompact K ∧ K ⊆ W ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun p ↦ (⟨p, Y i p⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧
      (∀ i, ∀ p ∉ K, Y i p = 0) ∧
      LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
          (fun s : Fin n → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤) :
    ∃ (n : ℕ) (Y : Fin n → (p : M) → TangentSpace 𝓘(ℝ, E) p) (K : Set M),
      IsCompact K ∧ K ⊆ W ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun p ↦ (⟨p, Y i p⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧
      (∀ i, ∀ p ∉ K, Y i p = 0) ∧
      ∀ x ∈ C, LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
          (fun s : Fin n → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤ := by
  choose n Y K hK hKW hY hYK hspan using fun x : C ↦ hloc x x.property
  -- Each family spans on an open set of start points, and finitely many of these cover `C`.
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun x : C ↦ {y : M | LinearMap.range (mfderiv 𝓘(ℝ, Fin (n x) → ℝ) 𝓘(ℝ, E)
          (fun s : Fin (n x) → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y x i) T y) 0).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T y)) = ⊤})
    (fun x ↦ isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_zero_sup_span_eq_top hX₀ (hY x) T)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hspan ⟨x, hx⟩⟩
  -- The union of the families of the points of `t`, reindexed by a `Fin`.
  let e := Fintype.equivFin (Σ j : t, Fin (n j))
  have hZ : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun p ↦ (⟨p, Y (e.symm k).1 (e.symm k).2 p⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    fun k ↦ hY _ _
  refine ⟨_, fun k ↦ Y (e.symm k).1 (e.symm k).2, ⋃ j : t, K j, isCompact_iUnion fun j ↦ hK j,
    iUnion_subset fun j ↦ hKW j, hZ, fun k p hp ↦ hYK _ _ p fun h ↦ hp (mem_iUnion.2 ⟨_, h⟩),
    fun x hx ↦ ?_⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
  rw [mem_ofPred_eq] at hxj
  refine top_unique (hxj.symm.le.trans (sup_le_sup_right ?_ _))
  exact range_mfderiv_flowOf_add_sum_smul_le hX₀ hZ (fun i ↦ e ⟨⟨j, hj⟩, i⟩)
    (fun i ↦ by rw [e.symm_apply_apply]) T x

end TauCeti

end
