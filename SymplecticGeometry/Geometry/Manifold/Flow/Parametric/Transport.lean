/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Duhamel

/-!
# The parameter derivative of a perturbed flow after the orbit leaves the supports

On a compact Hausdorff `C²` manifold `M` with a boundaryless model in a finite-dimensional
space, let `X₀` and `Y : ι → _` be `C¹` vector fields, `Xₛ = X₀ + ∑ i, s i • Y i` and
`φₛ = flowOf Xₛ` for `s : ι → ℝ`, and let `Dₛ(t, x)` be the derivative at `s` of
`s' ↦ φₛ'(t, x)`. If between the times `T` and `T + t` the orbit `φₛ(·, x)` stays where every
field `Y i` with `w i ≠ 0` vanishes, then `Dₛ(T + t, x) w` is `Dₛ(T, x) w` carried by the
differential of `φₛ(t, ·)` at `φₛ(T, x)`. That differential is invertible and carries `Xₛ` to
itself, so if the range of `Dₛ(T, x) ∘ L` and the line of `Xₛ` span the tangent space at
`φₛ(T, x)`, the same holds at the time `T + t`, as long as the orbit stays where the fields
moved by the directions of `L` vanish.

The first result is proved by moving the parameter to `0`
(`TauCeti.mfderiv_flowOf_add_sum_smul_eq_mfderiv_zero`) and applying Duhamel's formula
(`TauCeti.mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral`): after the time `T` the
integrand vanishes. The two results are the analogues, for perturbations of a vector field on a
manifold rather than of a function on a vector space, of Tau Ceti's
`TauCeti.fst_fderiv_perturbedFlow_add_apply` and
`TauCeti.range_fderiv_perturbedFlow_add_comp_sup_span_eq_top`
(`TauCeti/Analysis/Calculus/Morse/MorseSmale/Perturbation.lean`). The first follows the proof of
Tau Ceti's; for the second, the final step here splits a preimage vector along the span at `T`
instead of mapping spans.

## Main results

* `TauCeti.mfderiv_flowOf_add_sum_smul_add_apply`: once the orbit stays where the fields of a
  direction vanish, the parameter derivative in that direction is carried by the flow.
* `TauCeti.range_mfderiv_flowOf_add_sum_smul_add_comp_sup_span_eq_top`: spanning by the parameter
  derivative is kept after the orbit has left the supports of the fields moved by `L`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I 2 M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace I x}
  {Y : ι → (x : M) → TangentSpace I x}

/-- **The parameter derivative once the orbit has left the supports.** On a compact Hausdorff
`C²` manifold with a boundaryless model in a finite-dimensional space, let `X₀` and every `Y i`
be `C¹` vector fields. Fix a parameter `s`, write `Xₛ = X₀ + ∑ i, s i • Y i` and
`φₛ = flowOf Xₛ`, and let `w` be a parameter direction. If, for every time `σ` between `T` and
`T + t`, every field `Y i` with `w i ≠ 0` vanishes at `φₛ(σ, x)`, then the derivative at `s` of
`s' ↦ φₛ'(T + t, x)` in the direction `w` is the image under the differential of `φₛ(t, ·)` at
`φₛ(T, x)` of the derivative at `s` of `s' ↦ φₛ'(T, x)` in the direction `w`. -/
theorem mfderiv_flowOf_add_sum_smul_add_apply
    (hX₀ : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M)))
    (s : ι → ℝ) (x : M) (w : ι → ℝ) {T t : ℝ}
    (hw : ∀ σ ∈ uIcc T (T + t), ∀ i, w i ≠ 0 → Y i (flowOf (X₀ + ∑ i, s i • Y i) σ x) = 0) :
    (mfderiv 𝓘(ℝ, ι → ℝ) I
        (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) (T + t) x) s w : E) =
      mfderiv I I (flowOf (X₀ + ∑ i, s i • Y i) t)
        (flowOf (X₀ + ∑ i, s i • Y i) T x)
        (mfderiv 𝓘(ℝ, ι → ℝ) I
          (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) T x) s w) := by
  have e1 := DFunLike.congr_fun (mfderiv_flowOf_add_sum_smul_eq_mfderiv_zero (X₀ := X₀) (Y := Y)
    s (T + t) x) w
  have e2 := DFunLike.congr_fun (mfderiv_flowOf_add_sum_smul_eq_mfderiv_zero (X₀ := X₀) (Y := Y)
    s T x) w
  set Xs := X₀ + ∑ i, s i • Y i
  have hXs : ContMDiff I I.tangent 1
      (fun y ↦ (⟨y, Xs y⟩ : TangentBundle I M)) :=
    (hX₀.add_sum_smul_param hY).comp (contMDiff_const.prodMk contMDiff_id)
  have hdom := isCompleteVectorField_of_compactSpace hXs
  have d1 := mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral hXs hY
    (hdom.mem_flowDomain (T + t) x) w
  have d2 := mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral hXs hY
    (hdom.mem_flowDomain T x) w
  -- The transported perturbation is continuous and vanishes between `T` and `T + t`.
  set g : ℝ → E := fun u ↦ (mfderiv I I (flowOf Xs (-u)) (flowOf Xs u x)
    (∑ i, w i • Y i (flowOf Xs u x)) : E)
  have hg : Continuous g := by
    have h := continuousOn_mfderiv_flowOf_neg_apply_sum_smul hXs hY x w
    exact continuousOn_univ.1 (h.mono fun u _ ↦ hdom.mem_flowDomain u x)
  have hzero : ∀ u ∈ uIcc T (T + t), g u = 0 := fun u hu ↦ by
    have hsum : ∑ i, w i • Y i (flowOf Xs u x) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_cases hwi : w i = 0
      · simp [hwi]
      · rw [hw u hu i hwi, smul_zero]
    simp only [g, hsum]
    -- The zero of the tangent space is that of `E` only up to unfolding `TangentSpace`.
    exact map_zero _
  have hsplit : ∫ u in (0 : ℝ)..T + t, g u = ∫ u in (0 : ℝ)..T, g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 T)
      (hg.intervalIntegrable T (T + t)), intervalIntegral.integral_congr hzero,
      intervalIntegral.integral_zero, add_zero]
  -- After the time `T` the integral no longer changes, and `dφ_{T + t} = dφ_t ∘ dφ_T`.
  refine e1.trans (d1.trans ?_)
  refine (congrArg (mfderiv I I (flowOf Xs (T + t)) x) hsplit).trans ?_
  refine (mfderiv_flowOf_add_apply hXs (hdom.mem_flowDomain T x) rfl
    (hdom.mem_flowDomain t _) _).symm.trans ?_
  exact congrArg (mfderiv I I (flowOf Xs t) (flowOf Xs T x)) (d2.symm.trans e2.symm)

/-- **Spanning by the parameter derivative is kept after the orbit leaves the supports.** In the
setting of `TauCeti.mfderiv_flowOf_add_sum_smul_add_apply`, fix a parameter `s`, write
`Xₛ = X₀ + ∑ i, s i • Y i` and `φₛ = flowOf Xₛ`, and let `L : V →L[ℝ] (ι → ℝ)` be a continuous
linear map. Suppose that, for every time `σ` between `T` and `T + t`, every field `Y i`
such that `L v i ≠ 0` for some `v` vanishes at `φₛ(σ, x)`. If the range of the derivative at `s`
of `s' ↦ φₛ'(T, x)`, composed with `L`, and the line of `Xₛ` at `φₛ(T, x)` together span the
tangent space there, then the same holds at the time `T + t`: the differential
of `φₛ(t, ·)` at `φₛ(T, x)` is invertible and carries the one span onto the other. -/
theorem range_mfderiv_flowOf_add_sum_smul_add_comp_sup_span_eq_top
    (hX₀ : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M)))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] (ι → ℝ)) (s : ι → ℝ)
    (x : M) {T t : ℝ}
    (hL : ∀ σ ∈ uIcc T (T + t), ∀ v i, L v i ≠ 0 →
      Y i (flowOf (X₀ + ∑ i, s i • Y i) σ x) = 0)
    (hspan : LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) I
          (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) T x) s).comp L).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) T x)) = ⊤) :
    LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) I
          (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) (T + t) x) s).comp L).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) (T + t) x)) = ⊤ := by
  set Xs := X₀ + ∑ i, s i • Y i
  have hXs : ContMDiff I I.tangent 1
      (fun y ↦ (⟨y, Xs y⟩ : TangentBundle I M)) :=
    (hX₀.add_sum_smul_param hY).comp (contMDiff_const.prodMk contMDiff_id)
  have hdom := isCompleteVectorField_of_compactSpace hXs
  have hpt : flowOf Xs (T + t) x = flowOf Xs t (flowOf Xs T x) :=
    (flowOf_add hXs (hdom.mem_flowDomain T x) (hdom.mem_flowDomain t _)).2.symm
  -- Every tangent vector at `φₛ(T + t, x)` is the image under `dφₛ(t, ·)` of one at `φₛ(T, x)`,
  -- which splits along the span at `T`; `dφₛ(t, ·)` carries each part into the span at `T + t`.
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨z, rfl⟩ := (bijective_mfderiv_flowOf hXs (hdom.mem_flowDomain t (flowOf Xs T x))).2 y
  obtain ⟨a, ⟨v, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top (x := z))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  rw [map_add, map_smul]
  refine Submodule.add_mem_sup ⟨v, ?_⟩ (Submodule.mem_span_singleton.2 ⟨c, ?_⟩)
  · exact mfderiv_flowOf_add_sum_smul_add_apply hX₀ hY s x (L v) fun σ hσ i hi ↦ hL σ hσ v i hi
  · rw [mfderiv_flowOf_apply_self hXs (hdom.mem_flowDomain t _), hpt]

end TauCeti

end
