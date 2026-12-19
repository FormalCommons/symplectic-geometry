/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Transport
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.InvariantSets
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Spanning
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Transversality
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.Tangent
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Transversality for all pairs of critical points, for almost every slab perturbation

Let `X₀` be a pseudo-gradient adapted to a Morse function `f` on a compact boundaryless manifold
`M`, and `Y : ι ⊕ κ → _` a finite family of smooth vector fields, `Xₛ = X₀ + ∑ i, s i • Y i` and
`φₛ = flowOf Xₛ` for `s : ι ⊕ κ → ℝ`. Suppose that all the `Y i` vanish outside one compact set
`K ⊆ {f ≤ c₂}` without critical points and off a band `f⁻¹' (f a - ρ, f a + ρ)` around the value of
every critical point `a`, that the fields `Y (Sum.inr j)` vanish on `{f ≤ c₁}`, and let `C` be a
compact subset of `{f > c₂}` that `φ₀(T, ·)` carries into `{f < c₁}`, along which the parameter
derivative of the subfamily `Y ∘ Sum.inr` at `0` spans the tangent space at `φ₀(T, x)` together
with the line of `X₀`. This is the situation of one step of Smale's induction over the critical
values: the fields `Y (Sum.inr j)` are a slab family of
`TauCeti.IsAdaptedPseudoGradient.exists_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top`
for `C` the part of a level of the unstable sets of the critical points of one value, and the
fields `Y (Sum.inl i)` are those of the earlier steps, below the slab.

The main result is that for almost every small `s`, for all critical points `p` and `q` and every
`x ∈ C` in the unstable set of `p` for `X₀`, the unstable set of `p` and the stable set of `q` for
`Xₛ` are transverse at `φₛ(T, x)` whenever that point lies in the stable set of `q`.

## Main results

* `TauCeti.exists_pos_forall_flowOf_add_sum_smul_mem`: small parameters keep the time-`T` images
  of a compact set in an open set that contains its unperturbed images.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_pos_ae_forall_span_mtangentConeAt_unstableSet_sup_stableSet_add_sum_smul_eq_top`:
  for almost every small parameter, all pairs of critical points are transverse at the time-`T`
  images of the points of `C`.

## Proof

The perturbation changes neither the unstable sets above `c₂`
(`TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_inter_eq`) nor the stable set of a
critical point `q` on the band around `f q`
(`TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_inter_eq_of_disjoint`). The parameter
derivative of the whole family, restricted to the directions of the slab family, is that of the
slab family (`TauCeti.mfderiv_flowOf_add_sum_smul_comp_eq`), so it spans at the time `T` for small
parameters (`TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`).
After the time `T` the perturbed orbit stays below `c₁`, where the slab fields vanish, so the
spanning is kept at every time `T + n`
(`TauCeti.range_mfderiv_flowOf_add_sum_smul_add_comp_sup_span_eq_top`). The single-pair theorem
`ae_span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_add_sum_smul_eq_top`
(in the namespace `TauCeti.IsAdaptedPseudoGradient`) then applies at each time `T + n`, with
the band around `f q` as the open set where the stable sets agree, and the countably many
exceptional null sets, over `n : ℕ` and the finitely many pairs of critical points, are discarded
together. Finally, the orbit of a point of the stable set of `q`
enters the band around `f q` at some integer time, and transversality of the two invariant sets
propagates back along the flow
(`IsAdaptedPseudoGradient.span_mtangentConeAt_sup_span_mtangentConeAt_flow_apply_eq_top_iff`).

The proof adapts Tau Ceti's private declarations `exists_pos_ae_transverseAtLevel`,
`exists_pos_ae_forall_transverseAtLevel` and `transverseAtLevel_of_forall_nat`
(`TauCeti/Analysis/Calculus/Morse/MorseSmale/Generic/Basic.lean`), which do the same for
perturbations of a function on a vector space. Here the critical point `p` need not have a given
value: the statement holds for every pair whose source has points in `C`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **Small parameters keep the time-`T` images of a compact set in an open set.** Let `X₀` and
every `Y i` be smooth vector fields on a compact Hausdorff manifold, `C` a compact set, `U` an
open set and `T` a time such that `flowOf X₀ T x ∈ U` for every `x ∈ C`. Then there is `δ > 0`
such that `flowOf (X₀ + ∑ i, s i • Y i) T x ∈ U` for every `s` with `‖s‖ < δ` and every
`x ∈ C`. -/
theorem exists_pos_forall_flowOf_add_sum_smul_mem {ι : Type*} [Fintype ι]
    {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) {T : ℝ}
    (hCU : ∀ x ∈ C, flowOf X₀ T x ∈ U) :
    ∃ δ > 0, ∀ s : ι → ℝ, ‖s‖ < δ → ∀ x ∈ C, flowOf (X₀ + ∑ i, s i • Y i) T x ∈ U := by
  have hcont : Continuous fun z : (ι → ℝ) × M ↦ flowOf (X₀ + ∑ i, z.1 i • Y i) T z.2 :=
    (contMDiff_flowOf_add_sum_smul le_top hX₀ hY).continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have h0 : X₀ + ∑ i, (0 : ι → ℝ) i • Y i = X₀ := by simp
  have hev := hC.eventually_forall_of_forall_eventually (x₀ := (0 : ι → ℝ))
    (P := fun s x ↦ flowOf (X₀ + ∑ i, s i • Y i) T x ∈ U) fun x hx ↦
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simp only [h0]; exact hCU x hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ, hδ, fun s hs ↦ hball (by rwa [dist_zero_right])⟩

namespace IsAdaptedPseudoGradient

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Y : ι ⊕ κ → (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **Transversality for all pairs of critical points, for almost every slab perturbation.** Let
`X₀` be a pseudo-gradient adapted to a Morse function `f` on a compact boundaryless manifold, `Y` a
finite family of smooth vector fields indexed by `ι ⊕ κ`, `Xₛ = X₀ + ∑ i, s i • Y i` and
`φₛ = flowOf Xₛ`. Suppose that

* every `Y i` vanishes outside a compact set `K ⊆ {f ≤ c₂}` that contains no critical point and
  is disjoint from the band `f⁻¹' (f a - ρ, f a + ρ)` around the value of every critical point `a`;
* every `Y (Sum.inr j)` vanishes on `{f ≤ c₁}`;
* `C` is a compact set with `c₂ < f x` and `f (φ₀(T, x)) < c₁` for every `x ∈ C`, and at every
  `x ∈ C` the range of the derivative at `0` of `r ↦ flowOf (X₀ + ∑ j, r j • Y (Sum.inr j)) T x`
  and the line of `X₀` at `φ₀(T, x)` together span the tangent space there.

Then there is `δ > 0` such that for `ν`-almost every `s` with `‖s‖ < δ`, if `Xₛ` is adapted to `f`
then, for all critical points `p` and `q` and every `x ∈ C` in the unstable set of `p` for `X₀`
such that `φₛ(T, x)` lies in the stable set of `q` for `Xₛ`, the tangent spaces of the unstable set
of `p` and of the stable set of `q` for `Xₛ` together span the tangent space at `φₛ(T, x)`. -/
theorem exists_pos_ae_forall_span_mtangentConeAt_unstableSet_sup_stableSet_add_sum_smul_eq_top
    (ν : Measure (ι ⊕ κ → ℝ)) [ν.IsAddHaarMeasure] (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {K : Set M} (hK : IsCompact K) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    (hKf : ∀ x ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) {c₁ c₂ ρ T : ℝ}
    (hKc₂ : K ⊆ {x | f x ≤ c₂}) (hYc₁ : ∀ j, ∀ x, f x ≤ c₁ → Y (Sum.inr j) x = 0)
    (hρ : 0 < ρ) (hband : ∀ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 →
      Disjoint K (f ⁻¹' Ioo (f a - ρ) (f a + ρ)))
    {C : Set M} (hC : IsCompact C) (hCc₂ : ∀ x ∈ C, c₂ < f x)
    (hCc₁ : ∀ x ∈ C, f (flowOf X₀ T x) < c₁)
    (hspan : ∀ x ∈ C, LinearMap.range (mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, E)
          (fun r : κ → ℝ ↦ flowOf (X₀ + ∑ j, r j • Y (Sum.inr j)) T x) 0).toLinearMap ⊔
        (ℝ ∙ X₀ (flowOf X₀ T x)) = ⊤) :
    ∃ δ > 0, ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ hXs : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i),
      ∀ p q : M, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 →
      ∀ x ∈ C, x ∈ hX₀.flow.unstableSet p →
      flowOf (X₀ + ∑ i, s i • Y i) T x ∈ hXs.flow.stableSet q →
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hXs.flow.unstableSet p)
          (flowOf (X₀ + ∑ i, s i • Y i) T x)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hXs.flow.stableSet q)
          (flowOf (X₀ + ∑ i, s i • Y i) T x)) = ⊤ := by
  have hfc : Continuous f := hX₀.mdifferentiable.continuous
  have hX₀s := hX₀.contMDiff
  -- The parameters of the slab family, extended by zero to the whole family.
  let R : (κ → ℝ) →L[ℝ] (ι ⊕ κ → ℝ) :=
    ContinuousLinearMap.pi (Sum.elim (fun _ ↦ 0) ContinuousLinearMap.proj)
  have hRl : ∀ r i, R r (Sum.inl i) = 0 := fun _ _ ↦ by simp [R]
  have hRr : ∀ r j, R r (Sum.inr j) = r j := fun _ _ ↦ by simp [R]
  have hR : ∀ r : κ → ℝ, ∑ j, r j • Y (Sum.inr j) = ∑ i, R r i • Y i := fun r ↦ by
    simp [Fintype.sum_sum_type, hRl, hRr]
  -- Small parameters keep the field adapted, the spanning at the time `T` in the slab directions,
  -- and the time-`T` images of `C` below `c₁`.
  obtain ⟨δ₀, hδ₀, hadapt⟩ := hX₀.exists_pos_forall_norm_lt_add_sum_smul
    (hf.contMDiff.of_le (by simp)) hY hK hYK hKf
  obtain ⟨δ₁, hδ₁, hspanT⟩ :=
    exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top hX₀s hY R hC
      fun x hx ↦ by
        have h := mfderiv_flowOf_add_sum_smul_comp_eq (hX₀s.of_le (by simp))
          (fun i ↦ (hY i).of_le (by simp)) R hR T x 0
        rw [map_zero] at h
        rw [h]
        exact hspan x hx
  obtain ⟨δ₂, hδ₂, hbelow⟩ := exists_pos_forall_flowOf_add_sum_smul_mem hX₀s hY hC
    (isOpen_Iio.preimage hfc) hCc₁
  set δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδ₁' : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂' : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  -- The spanning condition at every time `T + n`, in all directions.
  have hspanN : ∀ n : ℕ, ∀ s : ι ⊕ κ → ℝ, ‖s‖ < δ → ∀ x ∈ C,
      LinearMap.range (mfderiv 𝓘(ℝ, ι ⊕ κ → ℝ) 𝓘(ℝ, E)
          (fun s : ι ⊕ κ → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) (T + n) x) s).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) (T + n) x)) = ⊤ := by
    intro n s hs x hx
    have hXs := hadapt s (hs.trans_le hδ₀')
    have h := range_mfderiv_flowOf_add_sum_smul_add_comp_sup_span_eq_top
      (hX₀s.of_le (by simp)) (fun i ↦ (hY i).of_le (by simp)) R s x (T := T) (t := n)
      (fun σ hσ v i hi ↦ by
        rcases i with i | j
        · exact absurd (hRl v i) hi
        · refine hYc₁ j _ ?_
          rw [uIcc_of_le (le_add_of_nonneg_right n.cast_nonneg)] at hσ
          rw [hXs.flowOf_eq_flow]
          refine (hXs.antitone_flow x hσ.1).trans (le_of_lt ?_)
          rw [← hXs.flowOf_eq_flow]
          exact hbelow s (hs.trans_le hδ₂') x hx)
      (hspanT s (hs.trans_le hδ₁') x hx)
    refine top_unique (h.symm.le.trans (sup_le_sup_right ?_ _))
    exact LinearMap.range_comp_le_range _ _
  -- The single-pair theorem at every time `T + n`, for every pair of critical points.
  have hfin : (criticalPoints 𝓘(ℝ, E) f).Finite := by
    simpa using hf.finite_criticalPoints_inter isCompact_univ
  have : Finite (criticalPoints 𝓘(ℝ, E) f) := hfin.to_subtype
  have hall : ∀ n : ℕ, ∀ pq : criticalPoints 𝓘(ℝ, E) f × criticalPoints 𝓘(ℝ, E) f,
      ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ hXs : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i),
      ∀ x ∈ C ∩ hX₀.flow.unstableSet pq.1,
      flowOf (X₀ + ∑ i, s i • Y i) (T + n) x ∈ f ⁻¹' Ioo (f pq.2 - ρ) (f pq.2 + ρ) →
      flowOf (X₀ + ∑ i, s i • Y i) (T + n) x ∈ hXs.flow.stableSet pq.2 →
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hXs.flow.unstableSet pq.1)
          (flowOf (X₀ + ∑ i, s i • Y i) (T + n) x)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hXs.flow.stableSet pq.2)
          (flowOf (X₀ + ∑ i, s i • Y i) (T + n) x)) = ⊤ := by
    rintro n ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    rw [mem_criticalPoints_iff_mfderiv_eq_zero] at hp hq
    refine ae_span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_add_sum_smul_eq_top
      ν hX₀ hf hY hp hq inter_subset_right (isOpen_Ioo.preimage hfc)
      (isOpen_lt continuous_const hfc) (fun x hx ↦ hCc₂ x hx.1)
      (fun s hs ↦ hadapt s (hs.trans_le hδ₀'))
      (fun s _ hXs ↦ hX₀.unstableSet_add_sum_smul_inter_eq hXs hYK hKc₂ p)
      (fun s _ hXs ↦ ?_) (fun s hs x hx ↦ hspanN n s hs x hx.1)
    -- The band around `f q` lies in `{f < f q + ρ}`, where the stable sets agree.
    have h := hX₀.stableSet_add_sum_smul_inter_eq_of_disjoint hXs hYK (hband q hq)
      (sub_lt_self (f q) hρ)
    have hsub : f ⁻¹' Ioo (f q - ρ) (f q + ρ) ⊆ {x | f x < f q + ρ} := fun _ hx ↦ hx.2
    rw [← inter_eq_right.2 hsub, ← inter_assoc, h, inter_assoc]
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ae_all_iff.2 fun n ↦ ae_all_iff.2 (hall n)] with s hs hsδ hXs p q hp hq x hxC
    hxu hys
  set φ := hXs.flow
  have hφ : flowOf (X₀ + ∑ i, s i • Y i) = ⇑φ := hXs.flowOf_eq_flow
  rw [hφ] at hys ⊢
  have hq' : f q - ρ < f q ∧ f q < f q + ρ := ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩
  -- The orbit of `φ T x` tends to `q`, so at some integer time it enters the band around `f q`.
  obtain ⟨n, hn⟩ := (((Flow.mem_stableSet.1 hys).comp tendsto_natCast_atTop_atTop).eventually
    ((isOpen_Ioo.preimage hfc).mem_nhds (show q ∈ f ⁻¹' Ioo (f q - ρ) (f q + ρ) from hq'))).exists
  have hTn : φ (T + n) x = φ n (φ T x) := by rw [add_comm, Flow.map_add]
  have key := hs n (⟨p, (mem_criticalPoints_iff_mfderiv_eq_zero).2 hp⟩,
    ⟨q, (mem_criticalPoints_iff_mfderiv_eq_zero).2 hq⟩) hsδ hXs x ⟨hxC, hxu⟩
    (by rw [hφ, hTn]; exact hn)
    (by rw [hφ, hTn]; exact Flow.isInvariant_stableSet φ q n hys)
  rw [hφ, hTn] at key
  exact (hXs.span_mtangentConeAt_sup_span_mtangentConeAt_flow_apply_eq_top_iff
    (Flow.isInvariant_unstableSet φ p) (Flow.isInvariant_stableSet φ q) n (φ T x)).1 key

end IsAdaptedPseudoGradient

end TauCeti

end
