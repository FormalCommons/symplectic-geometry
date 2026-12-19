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

Let `X₀` and `Y : ι → _` be smooth vector fields on a compact Hausdorff manifold `M` modelled on
a finite-dimensional space, `Xₛ = X₀ + ∑ i, s i • Y i` and `φₛ = flowOf Xₛ` for `s : ι → ℝ`. This
file shows two facts about the derivative `Dₛ(t, x)` of `s ↦ φₛ(t, x)` at `s`, used together with
`SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Spanning` to apply
transversality by perturbation at later and later times.

* **After the supports.** If between the times `T` and `T + t` the orbit `φₛ(·, x)` stays where
  every field `Y i` with `w i ≠ 0` vanishes, then `Dₛ(T + t, x) w` is `Dₛ(T, x) w` carried by the
  differential of `φₛ(t, ·)` at `φₛ(T, x)`. That differential is invertible and carries `Xₛ` to
  itself, so if the range of `Dₛ(T, x) ∘ L` and the line of `Xₛ` span the tangent space at
  `φₛ(T, x)`, the same holds at the time `T + t`, as long as the orbit stays where the fields
  moved by the directions of `L` vanish.
* **A family written through another.** If `∑ k, r k • Z k = ∑ i, R r i • Y i` for a continuous
  linear map `R` of the parameters, the derivative at `r` for `Z` is that at `R r` for `Y`
  composed with `R`; for `R` the inclusion of the parameters of a subfamily, the derivative at
  `0` for the whole family, in the directions of the subfamily, is that of the subfamily.

The first fact is proved by moving the parameter to `0`
(`TauCeti.mfderiv_flowOf_add_sum_smul_eq_mfderiv_zero`) and applying Duhamel's formula
(`TauCeti.mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral`): after the time `T` the
integrand vanishes. These are the analogues, for perturbations of a vector field on a manifold
rather than of a function on a vector space, of Tau Ceti's
`TauCeti.fst_fderiv_perturbedFlow_add_apply`,
`TauCeti.range_fderiv_perturbedFlow_add_comp_sup_span_eq_top` and
`TauCeti.fst_fderiv_perturbedFlow_inr_eq`
(`TauCeti/Analysis/Calculus/Morse/MorseSmale/Perturbation.lean`). The first follows the proof of
Tau Ceti's; for the second, the final step here splits a preimage vector along the span at `T`
instead of mapping spans; the third is proved by the chain rule, since the flow of one family is
that of the other composed with `R`, where Tau Ceti compares the two Duhamel integrals.

## Main results

* `TauCeti.mfderiv_flowOf_add_sum_smul_add_apply`: once the orbit stays where the fields of a
  direction vanish, the parameter derivative in that direction is carried by the flow.
* `TauCeti.range_mfderiv_flowOf_add_sum_smul_add_comp_sup_span_eq_top`: spanning by the parameter
  derivative is kept after the orbit has left the supports of the fields moved by `L`.
* `TauCeti.mfderiv_flowOf_add_sum_smul_comp_eq`: the parameter derivative for a family whose
  combinations are those of `Y` under a linear map `R` is that for `Y` composed with `R`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **The parameter derivative once the orbit has left the supports.** On a compact Hausdorff
manifold modelled on a finite-dimensional space, let `X₀` and every `Y i` be smooth vector
fields. Fix a parameter `s`, write `Xₛ = X₀ + ∑ i, s i • Y i` and `φₛ = flowOf Xₛ`, and
let `w` be a parameter direction. If, for every time `σ` between `T` and `T + t`, every field
`Y i` with `w i ≠ 0` vanishes at `φₛ(σ, x)`, then the derivative at `s` of
`s' ↦ φₛ'(T + t, x)` in the direction `w` is the image under the differential of `φₛ(t, ·)` at
`φₛ(T, x)` of the derivative at `s` of `s' ↦ φₛ'(T, x)` in the direction `w`. -/
theorem mfderiv_flowOf_add_sum_smul_add_apply
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (s : ι → ℝ) (x : M) (w : ι → ℝ) {T t : ℝ}
    (hw : ∀ σ ∈ uIcc T (T + t), ∀ i, w i ≠ 0 → Y i (flowOf (X₀ + ∑ i, s i • Y i) σ x) = 0) :
    (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
        (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) (T + t) x) s w : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf (X₀ + ∑ i, s i • Y i) t)
        (flowOf (X₀ + ∑ i, s i • Y i) T x)
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) T x) s w) := by
  have e1 := DFunLike.congr_fun (mfderiv_flowOf_add_sum_smul_eq_mfderiv_zero (X₀ := X₀) (Y := Y)
    (I := 𝓘(ℝ, E)) s (T + t) x) w
  have e2 := DFunLike.congr_fun (mfderiv_flowOf_add_sum_smul_eq_mfderiv_zero (X₀ := X₀) (Y := Y)
    (I := 𝓘(ℝ, E)) s T x) w
  set Xs := X₀ + ∑ i, s i • Y i
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, Xs y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    ((hX₀.add_sum_smul_param hY).comp (contMDiff_const.prodMk contMDiff_id)).of_le
      (by exact_mod_cast le_top)
  have hY1 : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, Y i y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    fun i ↦ (hY i).of_le (by exact_mod_cast le_top)
  have hdom := isCompleteVectorField_of_compactSpace hXs
  have d1 := mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral hXs hY1
    (hdom.mem_flowDomain (T + t) x) w
  have d2 := mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral hXs hY1
    (hdom.mem_flowDomain T x) w
  -- The transported perturbation is continuous and vanishes between `T` and `T + t`.
  set g : ℝ → E := fun u ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf Xs (-u)) (flowOf Xs u x)
    (∑ i, w i • Y i (flowOf Xs u x)) : E)
  have hg : Continuous g := by
    have h := continuousOn_mfderiv_flowOf_neg_apply_sum_smul hXs hY1 x w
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
  refine (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf Xs (T + t)) x) hsplit).trans ?_
  refine (mfderiv_flowOf_add_apply hXs (hdom.mem_flowDomain T x) rfl
    (hdom.mem_flowDomain t _) _).symm.trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf Xs t) (flowOf Xs T x)) (d2.symm.trans e2.symm)

/-- **Spanning by the parameter derivative is kept after the orbit leaves the supports.** In the
setting of `TauCeti.mfderiv_flowOf_add_sum_smul_add_apply`, fix a parameter `s`, write
`Xₛ = X₀ + ∑ i, s i • Y i` and `φₛ = flowOf Xₛ`, and let `L : V →L[ℝ] (ι → ℝ)` be a continuous
linear map. Suppose that, for every time `σ` between `T` and `T + t`, every field `Y i`
such that `L v i ≠ 0` for some `v` vanishes at `φₛ(σ, x)`. If the range of the derivative at `s`
of `s' ↦ φₛ'(T, x)`, composed with `L`, and the line of `Xₛ` at `φₛ(T, x)` together span the
tangent space there, then the same holds at the time `T + t`: the differential
of `φₛ(t, ·)` at `φₛ(T, x)` is invertible and carries the one span onto the other. -/
theorem range_mfderiv_flowOf_add_sum_smul_add_comp_sup_span_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] (ι → ℝ)) (s : ι → ℝ)
    (x : M) {T t : ℝ}
    (hL : ∀ σ ∈ uIcc T (T + t), ∀ v i, L v i ≠ 0 →
      Y i (flowOf (X₀ + ∑ i, s i • Y i) σ x) = 0)
    (hspan : LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) T x) s).comp L).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) T x)) = ⊤) :
    LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) (T + t) x) s).comp L).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) (T + t) x)) = ⊤ := by
  set Xs := X₀ + ∑ i, s i • Y i
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, Xs y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    ((hX₀.add_sum_smul_param hY).comp (contMDiff_const.prodMk contMDiff_id)).of_le
      (by exact_mod_cast le_top)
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

/-- **The parameter derivative of a family written through another.** On a compact Hausdorff
manifold modelled on a finite-dimensional space, let `X₀` and every `Y i` be smooth vector
fields, `Z : κ → _` a finite family of vector fields and `R : (κ → ℝ) →L[ℝ] (ι → ℝ)` a
continuous linear map with `∑ k, r k • Z k = ∑ i, R r i • Y i` for every `r`. Then for every
time `T`, point `x` and parameter `r`, the derivative at `R r` of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) T x`, composed with `R`, is the derivative at `r` of
`r' ↦ flowOf (X₀ + ∑ k, r' k • Z k) T x`. For instance, if
`Y = Sum.elim W Z` and `R` extends a parameter of `Z` by zero on the parameters of `W`, then at
`r = 0` the derivative at `0` for the whole family `Y`, restricted to the parameters of `Z`, is the
derivative at `0` for `Z`. -/
theorem mfderiv_flowOf_add_sum_smul_comp_eq {κ : Type*} [Fintype κ]
    {Z : κ → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (R : (κ → ℝ) →L[ℝ] (ι → ℝ)) (hR : ∀ r : κ → ℝ, ∑ k, r k • Z k = ∑ i, R r i • Y i)
    (T : ℝ) (x : M) (r : κ → ℝ) :
    (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
        (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) (R r)).comp R =
      mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, E) (fun r : κ → ℝ ↦ flowOf (X₀ + ∑ k, r k • Z k) T x) r := by
  have hfun : (fun r : κ → ℝ ↦ flowOf (X₀ + ∑ k, r k • Z k) T x) =
      (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) ∘ R :=
    funext fun r ↦ by simp only [Function.comp_apply, hR]
  rw [hfun, mfderiv_comp r (mdifferentiable_flowOf_add_sum_smul le_top hX₀ hY T x _)
    R.mdifferentiableAt, R.mfderiv_eq]
  -- The two sides differ only in how the tangent spaces at `r` and `R r` are written, as the
  -- model spaces `κ → ℝ` and `ι → ℝ` or not.
  rfl


end TauCeti

end
