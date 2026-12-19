/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Parametric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Flow
import TauCeti.Analysis.Normed.Operator.Surjective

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
  that contains one that spans also spans.

The tangent spaces at different end points are compared through the trivialization of the
tangent bundle at one end point: read there, the derivative depends continuously on `(t, x, s)`
by `ContMDiffAt.mfderiv` applied to the smooth flow `TauCeti.contMDiff_flowOf_add_sum_smul`, and
spanning becomes the surjectivity of a continuous family of linear maps, an open condition
(`TauCeti.isOpen_setOf_surjective`).

These are the analogues, for perturbations of a vector field on a manifold rather than of a
function on a vector space, of Tau Ceti's
`TauCeti.isOpen_setOf_range_fderiv_perturbedFlow_comp_sup_span_eq_top`,
`TauCeti.exists_pos_forall_range_fderiv_perturbedFlow_comp_sup_span_eq_top` and
`TauCeti.range_fst_fderiv_perturbedFlow_inr_le`, whose proofs the first two follow; the third is
proved here by the chain rule, since the flow of the enlarged family restricts to that of the
smaller one.

## Main results

* `TauCeti.isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`: spanning is an
  open condition on the time, the start point and the parameter.
* `TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`: spanning at
  the parameter `0` on a compact set of start points persists for small parameters.
* `TauCeti.range_mfderiv_flowOf_add_sum_smul_le`: if every field of a family `Z` is a field of
  `Y`, the range of the derivative at `0` for `Z` lies in that for `Y`.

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

/-- **Spanning by the parameter derivative is an open condition.** On a compact Hausdorff manifold
modelled on a finite-dimensional space, let `X₀` and every `Y i` be smooth vector fields, write
`φₛ = flowOf (X₀ + ∑ i, s i • Y i)`, and let `L : V →L[ℝ] (ι → ℝ)` be a continuous linear map.
The triples `(t, x, s)` at which the range of the derivative at `s` of `s' ↦ φₛ'(t, x)`,
composed with `L`, and the line of `X₀ + ∑ i, s i • Y i` at `φₛ(t, x)` together span the tangent
space at `φₛ(t, x)` form an open subset of `ℝ × M × (ι → ℝ)`. -/
theorem isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] (ι → ℝ)) :
    IsOpen {q : ℝ × M × (ι → ℝ) |
      LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s ↦ flowOf (X₀ + ∑ i, s i • Y i) q.1 q.2.1) q.2.2).comp L).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, q.2.2 i • Y i) (flowOf (X₀ + ∑ i, q.2.2 i • Y i) q.1 q.2.1)) = ⊤} := by
  set Φ : ℝ × M × (ι → ℝ) → M := fun q ↦ flowOf (X₀ + ∑ i, q.2.2 i • Y i) q.1 q.2.1
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ι → ℝ))) 𝓘(ℝ, E) ∞ Φ :=
    (contMDiff_flowOf_add_sum_smul hX₀ hY).comp
      (contMDiff_snd.snd.prodMk (contMDiff_fst.prodMk contMDiff_snd.fst))
  refine isOpen_iff_mem_nhds.2 fun q₀ hq₀ ↦ ?_
  let τ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (Φ q₀)
  have hbase : ∀ᶠ q in 𝓝 q₀, Φ q ∈ τ.baseSet :=
    hΦ.continuous.continuousAt.preimage_mem_nhds
      (τ.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
  let D : ℝ × M × (ι → ℝ) → (ι → ℝ) →L[ℝ] E := fun q ↦
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s ↦ flowOf (X₀ + ∑ i, s i • Y i) q.1 q.2.1) q.2.2
  let v : ℝ × M × (ι → ℝ) → E := fun q ↦
    (X₀ + ∑ i, q.2.2 i • Y i) (Φ q)
  let P : ℝ × M × (ι → ℝ) → E →L[ℝ] E := fun q ↦
    τ.continuousLinearMapAt ℝ (Φ q)
  -- The derivative, read in the trivialization at the end point of `q₀`, is continuous at `q₀`.
  have hPD : ContinuousAt (fun q ↦ P q ∘L D q) q₀ := by
    have h := ContMDiffAt.mfderiv (x₀ := q₀) (m := 0) (n := ∞)
      (fun (q : ℝ × M × (ι → ℝ)) (s : ι → ℝ) ↦ flowOf (X₀ + ∑ i, s i • Y i) q.1 q.2.1)
      (fun q ↦ q.2.2)
      (((contMDiff_flowOf_add_sum_smul hX₀ hY).comp
        (contMDiff_snd.prodMk (contMDiff_fst.fst.prodMk contMDiff_fst.snd.fst))).contMDiffAt
          (x := (q₀, q₀.2.2)))
      (contMDiff_snd.snd.contMDiffAt (x := q₀)) (by simp)
    refine h.continuousAt.congr (Eventually.of_forall fun q ↦ ?_)
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.symmL_model_space,
      ContinuousLinearMap.one_def]
    exact congrArg (P q ∘L ·) (D q).comp_id
  -- So is the field at the end point, read in the same trivialization.
  have hPv : ContinuousAt (fun q ↦ P q (v q)) q₀ := by
    have hF : Continuous fun q : ℝ × M × (ι → ℝ) ↦
        (⟨Φ q, v q⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      ((hX₀.add_sum_smul_param hY).comp (contMDiff_snd.snd.prodMk hΦ)).continuous
    have hτ : ContinuousAt (fun q ↦ (τ ⟨Φ q, v q⟩).2) q₀ :=
      ((FiberBundle.continuousAt_totalSpace E _).1 hF.continuousAt).2
    exact hτ.congr (hbase.mono fun q hq ↦
      (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) τ hq _).symm)
  let A : ℝ × M × (ι → ℝ) → (V × ℝ) →L[ℝ] E := fun q ↦
    ((P q ∘L D q) ∘L L).coprod (ContinuousLinearMap.toSpanSingleton ℝ (P q (v q)))
  have hA : ContinuousAt A q₀ :=
    (ContinuousLinearMap.coprodEquivL (S := ℝ) (𝕜 := ℝ) (E := V) (F := ℝ)
      (G := E)).continuous.continuousAt.comp
      ((hPD.clm_comp continuousAt_const).prodMk
        ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.continuousAt.comp
          hPv))
  -- Where the end point lies in the base of the trivialization, the condition is surjectivity.
  have hiff : ∀ q, Φ q ∈ τ.baseSet → (Function.Surjective (A q) ↔
      LinearMap.range ((D q).comp L).toLinearMap ⊔ (ℝ ∙ v q) = ⊤) := by
    intro q hq
    have hA' : A q =
        P q ∘L ((D q).comp L).coprod (ContinuousLinearMap.toSpanSingleton ℝ (v q)) := by
      ext <;> simp [A]
    have hP : Function.Bijective (P q) := by
      have h := (τ.continuousLinearEquivAt ℝ (Φ q) hq).bijective
      rwa [τ.coe_continuousLinearEquivAt_eq hq] at h
    rw [hA', ContinuousLinearMap.coe_comp, Function.Surjective.of_comp_iff' hP,
      ContinuousLinearMap.surjective_coprod_toSpanSingleton_iff]
  filter_upwards [hbase, hA.preimage_mem_nhds
    (isOpen_setOf_surjective.mem_nhds ((hiff q₀ (FiberBundle.mem_baseSet_trivializationAt' _)).2
      hq₀))] with q h1 h2
  exact (hiff q h1).1 h2

/-- **Spanning at the parameter `0` persists for small parameters.** In the setting of
`TauCeti.isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`, let `C` be a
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
  have hS := isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top hX₀ hY L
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

/-- **Enlarging the family enlarges the range of the parameter derivative.** Let `X₀` and every
`Y i` be smooth vector fields, as in
`TauCeti.isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`, and `Z : κ → _`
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
  rw [hfun, mfderiv_comp (0 : κ → ℝ) (mdifferentiable_flowOf_add_sum_smul hX₀ hY T x _)
    R.mdifferentiableAt, R.mfderiv_eq, map_zero]
  exact LinearMap.range_comp_le_range _ _

end TauCeti

end
