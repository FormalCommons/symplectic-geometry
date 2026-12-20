/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import SymplecticGeometry.Algebra.BigOperators.Module
import Mathlib.Order.CountableDenseLinearOrder
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.InvariantSets
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.AllPairs
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Family
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.InvariantSets
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.UnstableLevel
import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.MeasureTheory.Measure.Haar.Disintegration

/-!
# Morse–Smale pseudo-gradients exist

Let `f` be a Morse function on a compact boundaryless manifold `M` whose model is a real normed
space of finite dimension, and `X₀` a pseudo-gradient adapted to `f`. This file proves
that there is a pseudo-gradient `X` adapted to `f` that agrees with `X₀` on a neighbourhood of
the critical points of `f` and satisfies the Morse–Smale condition
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`
(`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eqOn`). The field `X` has the form
`X₀ + ∑ i, s i • Y i` for a finite family of smooth fields `Y i` vanishing near the critical
points, and the function `f` is not changed. In fact, for one such family, every small enough
parameter `s` gives an adapted field and almost every one a Morse–Smale field
(`TauCeti.IsAdaptedPseudoGradient.exists_ae_isMorseSmale_add_sum_smul`), so `s` can be taken
arbitrarily small (`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_add_sum_smul`).

## The proof

This is Smale's induction over the critical values, perturbing the field in a slab just below
each critical value. For a level `c`, consider the statement that there are finitely many smooth
fields `Y i`, all vanishing outside one compact set `K ⊆ {f < c}` that contains no critical
point and avoids a band around every critical value, such that for almost every small `s` all
pairs of critical points `p`, `q` with `f p < c` are transverse for `X₀ + ∑ i, s i • Y i`. Below
the least critical value it holds with no fields. Let `v` be a critical value, and `c < v` a
level with no critical value in `[c, v)`.

The declarations named in this section without a namespace are in
`TauCeti.IsAdaptedPseudoGradient`.

* The levels `c₃ ∈ (c, v)` of the unstable sets of the critical points of value `v` form a
  compact set `C`, and the flow of `X₀` carries `C` at some time `T` into `{c < f < c₁}`, for
  some `c₁ < c₃` (`isCompact_biUnion_unstableSet_inter_level`,
  `exists_pos_exists_forall_biUnion_unstableSet_inter_level_apply_flow_mem_Ioo`).
  For `c₂ ∈ (c₁, c₃)`, a family of fields supported in the slab `{c₁ < f < c₂}` spans at time `T`
  along `C` (`exists_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top`).
* For the family of the earlier fields and the slab fields together, almost every small joint
  parameter makes the unstable set of each `p` and the stable set of each `q` transverse at the
  time-`T` images of the points of `C`
  (`exists_pos_ae_forall_span_unstableSet_sup_span_stableSet_add_sum_smul_eq_top`).
  Every trajectory from a critical point of value `v` to another critical point crosses the
  level `c₃` inside `C`, so transversality propagates to every pair with source of value `v`.
* A source `p` below `c` is not affected by the slab fields: they vanish below `c₁`, where the
  unstable set of `p` and the trajectories from it lie, so the pair is transverse for the joint
  parameter as soon as it is for the block of the earlier parameters; under the projection to
  that block, preimages of null sets are null (`LinearMap.quasiMeasurePreserving_of_surjective`),
  and the pair has the same trajectories and tangent cones for both fields
  (`unstableSet_inter_stableSet_eq_of_eqOn`,
  `span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_eq_of_eqOn`).

The induction is that of Tau Ceti's private declarations `AeBelow`, `AeBelow.of_forall_le`,
`AeBelow.step`, `aeBelow`,
`TransverseBelow.step` and `span_eq_top_of_value_eq`
(`TauCeti/Analysis/Calculus/Morse/MorseSmale/Generic/Basic.lean`), which prove
`TauCeti.exists_ae_transverse_perturb_below` for perturbations of a function on a vector space.
Here the field is perturbed on a manifold, so the perturbed field stays adapted to `f` itself and
the critical points and their values do not move. The passage from the induction to the
Morse–Smale condition, and from almost every small parameter to arbitrarily small ones, follows
Tau Ceti's `TauCeti.exists_ae_isMorseSmale_perturb` and `TauCeti.exists_isMorseSmale_perturb` in
the same file.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_ae_isMorseSmale_add_sum_smul`: there is a finite family
  of smooth fields `Y i` vanishing near the critical points such that every small parameter `s`
  makes `X₀ + ∑ i, s i • Y i` adapted, and almost every one makes it Morse–Smale.
* `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_add_sum_smul`: such parameters exist of
  arbitrarily small norm.
* `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eqOn`: a Morse–Smale adapted
  pseudo-gradient that agrees with `X₀` near the critical points.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5 and
  its proof in §2.2 (the Smale condition holds for a perturbed pseudo-gradient)
* [S. Smale, *On gradient dynamical systems*][Smale1961]
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- The statement of Smale's induction below the level `c`: there are finitely many smooth fields,
vanishing outside one compact set below `c` that contains no critical point and avoids a band
around every critical value, such that for almost every small parameter all pairs of critical
points with source below `c` are transverse. -/
private def AeBelow (f : M → ℝ) (X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x) (c : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x) (K : Set M),
    IsCompact K ∧ (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧ (∀ i, ∀ x ∉ K, Y i x = 0) ∧
    K ⊆ {x | f x < c} ∧ (∀ x ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) ∧
    (∃ ρ > 0, ∀ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 →
      Disjoint K (f ⁻¹' Ioo (f a - ρ) (f a + ρ))) ∧
    ∃ ε > 0, ∀ᵐ s ∂(volume : Measure (ι → ℝ)), ‖s‖ < ε →
      ∀ hXs : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i),
      ∀ ⦃p q y : M⦄, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → f p < c →
      y ∈ hXs.flow.unstableSet p ∩ hXs.flow.stableSet q →
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hXs.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hXs.flow.stableSet q) y) = ⊤

/-- Below all critical values there is nothing to prove. -/
private theorem aeBelow_of_forall_le {c : ℝ}
    (hc : ∀ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → c ≤ f a) : AeBelow f X₀ c :=
  ⟨Empty, inferInstance, fun i ↦ i.elim, ∅, isCompact_empty, fun i ↦ i.elim, fun i ↦ i.elim,
    empty_subset _, fun _ h ↦ h.elim, ⟨1, one_pos, fun _ _ ↦ Set.empty_disjoint _⟩, 1, one_pos,
    .of_forall fun _ _ _ p _ _ hp _ hpc _ ↦ absurd hpc (not_lt.2 (hc p hp))⟩

/-- **The induction step.** If no critical value lies in `[c, v)`, and every critical value below
`c'` is below `c` or equal to `v`, the statement below `c` gives the statement below `c'`: add the
slab fields below `v` to the family, and take the joint parameter. -/
private theorem AeBelow.step (hX₀ : IsAdaptedPseudoGradient f X₀) (hf : IsMorse 𝓘(ℝ, E) f)
    {c v c' : ℝ} (hcv : c < v) (hvc' : v ≤ c')
    (hv : ∀ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → f a < v → f a < c)
    (hc' : ∀ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → f a < c' → f a < c ∨ f a = v)
    (H : AeBelow f X₀ c) : AeBelow f X₀ c' := by
  obtain ⟨ι, _, h, Kh, hKh, hh, hhK, hKhc, hKhf, ⟨ρ₀, hρ₀, hband₀⟩, ε₀, hε₀, hae₀⟩ := H
  have hfc : Continuous f := hX₀.mdifferentiable.continuous
  -- The level `c₃`, the compact set `C` of the unstable sets of value `v` on it, and the slab.
  obtain ⟨c₃, hc3, h3v⟩ := exists_between hcv
  have hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Ico c v := fun q hq hqI ↦
    (not_lt.2 hqI.1) (hv q (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq) hqI.2)
  obtain ⟨T, hT, c₁, hc1, h13, hTC⟩ :=
    hX₀.exists_pos_exists_forall_biUnion_unstableSet_inter_level_apply_flow_mem_Ioo hf hc3 h3v
      hgap
  obtain ⟨c₂, h12, h23⟩ := exists_between h13
  set C := ⋃ p ∈ {p ∈ criticalPoints 𝓘(ℝ, E) f | f p = v},
    hX₀.flow.unstableSet p ∩ {z | f z = c₃}
  have hC : IsCompact C := hX₀.isCompact_biUnion_unstableSet_inter_level hf fun q hq hqv ↦
    (hv q (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq) hqv).trans hc3
  have hCc : ∀ x ∈ C, f x = c₃ := fun x hx ↦ by
    obtain ⟨p, -, -, hx⟩ := mem_iUnion₂.1 hx
    exact hx
  have hφ₀ : flowOf X₀ = ⇑hX₀.flow := hX₀.flowOf_eq_flow
  obtain ⟨n, k, Kk, hKk, hKkW, hk, hkK, hspan, -⟩ :=
    hX₀.exists_forall_range_mfderiv_flowOf_add_sum_smul_sup_span_eq_top h12 hT hC
      (fun x hx h0 ↦ hgap x (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0)
        ⟨hc3.le.trans_eq (hCc x hx).symm, (hCc x hx).trans_lt h3v⟩)
      (fun x hx ↦ (hCc x hx).symm ▸ h13)
      (fun x hx ↦ by rw [hφ₀]; exact (hTC x hx).2.trans h12)
  -- The joint family and its support.
  set Y : ι ⊕ Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x := Sum.elim h k
  set K := Kh ∪ Kk
  set ρ := min ρ₀ (min (c₁ - c) (v - c₂))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min (by linarith) (by linarith))
  have hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)) := Sum.rec hh hk
  have hYK : ∀ i, ∀ x ∉ K, Y i x = 0 := Sum.rec
    (fun i x hx ↦ hhK i x fun h ↦ hx (Or.inl h)) fun j x hx ↦ hkK j x fun h ↦ hx (Or.inr h)
  have hKf : ∀ x ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 := by
    rintro x (hx | hx) h0
    · exact hKhf x hx h0
    · exact hgap x (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0)
        ⟨hc1.le.trans (hKkW hx).1.le, (hKkW hx).2.trans (h23.trans h3v)⟩
  have hband : ∀ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 →
      Disjoint K (f ⁻¹' Ioo (f a - ρ) (f a + ρ)) := fun a ha ↦ by
    have hρ0 : ρ ≤ ρ₀ := min_le_left _ _
    have hρ1 : ρ ≤ c₁ - c := (min_le_right _ _).trans (min_le_left _ _)
    have hρ2 : ρ ≤ v - c₂ := (min_le_right _ _).trans (min_le_right _ _)
    refine Disjoint.union_left ((hband₀ a ha).mono_right
      (preimage_mono (Ioo_subset_Ioo (by linarith) (by linarith)))) (disjoint_left.2 ?_)
    intro z hz hz'
    have hz1 := hKkW hz
    simp only [mem_preimage, mem_Ioo] at hz1 hz'
    rcases lt_or_ge (f a) v with hav | hav
    · linarith [hv a ha hav]
    · linarith
  have hKc₂ : K ⊆ {x | f x ≤ c₂} := union_subset (fun x hx ↦ ((hKhc hx).trans (hc1.trans h12)).le)
    fun x hx ↦ (hKkW hx).2.le
  -- Small parameters of the earlier family keep the field adapted.
  obtain ⟨δa, hδa, hadapt₀⟩ := hX₀.exists_pos_forall_norm_lt_add_sum_smul
    (hf.contMDiff.of_le (by simp)) hh hKh hhK hKhf
  -- Almost every small joint parameter makes all pairs transverse at the time-`T` images of `C`.
  obtain ⟨δ₁, hδ₁, hae₁⟩ :=
    exists_pos_ae_forall_span_unstableSet_sup_span_stableSet_add_sum_smul_eq_top volume hX₀ hf
      hY (hKh.union hKk) hYK hKf (c₁ := c₁) (c₂ := c₂) hKc₂
      (fun j x hx ↦ hkK j x fun h ↦ (not_lt.2 hx) (hKkW h).1) hρ hband hC
      (fun x hx ↦ (hCc x hx).symm ▸ h23) (fun x hx ↦ by rw [hφ₀]; exact (hTC x hx).2)
      hspan
  refine ⟨ι ⊕ Fin n, inferInstance, Y, K, hKh.union hKk, hY, hYK,
    union_subset (fun x hx ↦ (hKhc hx).trans (hcv.trans_le hvc'))
      (fun x hx ↦ (hKkW hx).2.trans ((h23.trans h3v).trans_le hvc')),
    hKf, ⟨ρ, hρ, hband⟩, min (min ε₀ δa) δ₁, lt_min (lt_min hε₀ hδa) hδ₁, ?_⟩
  -- Under the restriction to the earlier block, preimages of null sets are null.
  set L : (ι ⊕ Fin n → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.funLeft ℝ ℝ Sum.inl
  have hL : Function.Surjective L := LinearMap.funLeft_surjective_of_injective _ _ _
    Sum.inl_injective
  filter_upwards [(L.quasiMeasurePreserving_of_surjective hL volume volume).ae hae₀, hae₁]
    with s hs₀ hs₁ hsδ hXs p q y hp hq hpc' hy
  have hsL : ‖L s‖ ≤ ‖s‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg s)).2 fun i ↦ norm_le_pi_norm s (Sum.inl i)
  have hsε₀ : ‖L s‖ < ε₀ := hsL.trans_lt (hsδ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hsδa : ‖L s‖ < δa := hsL.trans_lt (hsδ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hsδ₁ : ‖s‖ < δ₁ := hsδ.trans_le (min_le_right _ _)
  set φ := hXs.flow
  have hφ : flowOf (X₀ + ∑ i, s i • Y i) = ⇑φ := hXs.flowOf_eq_flow
  rcases hc' p hp hpc' with hpc | hpv
  · -- The source lies below the slab, where the joint field is the field of the earlier block.
    have hX' := hadapt₀ (L s) hsδa
    have heq : EqOn (X₀ + ∑ i, s i • Y i) (X₀ + ∑ i, L s i • h i) {x | f x < c₁} := by
      have hLs : ∀ i, L s i = s (Sum.inl i) := fun i ↦ LinearMap.funLeft_apply _ _ _ _ _
      simp only [Fintype.sum_sum_type, ← add_assoc, hLs, Y, Sum.elim_inl, Sum.elim_inr]
      refine (Pi.eqOn_add_sum_smul_compl (g := X₀ + ∑ i, s (Sum.inl i) • h i)
        (K := {x | c₁ < f x}) (t := Finset.univ) (fun j _ x hx ↦ hkK j x fun hK ↦ hx (hKkW hK).1)
        (fun j ↦ s (Sum.inr j))).mono ?_
      intro x hx hx'
      exact lt_asymm (mem_ofPred.1 hx) (mem_ofPred.1 hx')
    have hpU : f p < c₁ := hpc.trans hc1
    rw [hX'.span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_eq_of_eqOn hXs heq
      hpU q hy.1]
    exact hs₀ hsε₀ hX' hp hq hpc
      ((hX'.unstableSet_inter_stableSet_eq_of_eqOn hXs heq hpU q).subset hy)
  -- The source has value `v`.
  obtain rfl | hpq := eq_or_ne p q
  · obtain rfl := hXs.eq_of_mem_unstableSet_inter_stableSet hy
    exact hXs.span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_self hf hp
  have hqp := Flow.lt_of_mem_unstableSet_inter_stableSet_of_antitone hpq hfc.continuousAt
    hfc.continuousAt hXs.antitone_flow (fun z hz t ↦ hXs.flow_eq_self_of_apply_flow_eq (hz t)) hy
  have hqc : f q < c := hv q hq (hpv ▸ hqp)
  -- The trajectory through `y` crosses the level `c₃`, inside `C`.
  obtain ⟨t₀, ht₀⟩ := Flow.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet (f := f)
    (hfc.comp (φ.continuous continuous_id continuous_const)) hfc.continuousAt hfc.continuousAt hy
    ⟨hqc.trans hc3, hpv ▸ h3v⟩
  have hxu : φ t₀ y ∈ φ.unstableSet p := Flow.isInvariant_unstableSet φ p t₀ hy.1
  have hxu₀ : φ t₀ y ∈ hX₀.flow.unstableSet p :=
    ((hX₀.unstableSet_add_sum_smul_inter_eq hXs hYK hKc₂ p).subset ⟨hxu, by
      rw [mem_ofPred_eq, ht₀]; exact h23⟩).1
  have hxC : φ t₀ y ∈ C :=
    mem_iUnion₂.2 ⟨p, ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hp, hpv⟩, hxu₀, ht₀⟩
  have hTt : φ T (φ t₀ y) = φ (T + t₀) y := by rw [Flow.map_add]
  have key := hs₁ hsδ₁ hXs p q hp hq (φ t₀ y) hxC hxu₀ (by
    rw [hφ, hTt]; exact Flow.isInvariant_stableSet φ q _ hy.2)
  rw [hφ, hTt] at key
  exact (Flow.span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff
    hXs.contMDiff_flow_apply (by simp) (Flow.isInvariant_unstableSet φ p)
    (Flow.isInvariant_stableSet φ q) (T + t₀) y).1 key

/-- Smale's induction holds below every level, by induction on the number of critical values
below it. -/
private theorem aeBelow (hX₀ : IsAdaptedPseudoGradient f X₀) (hf : IsMorse 𝓘(ℝ, E) f)
    (c : ℝ) : AeBelow f X₀ c := by
  classical
  have hfin : (criticalPoints 𝓘(ℝ, E) f).Finite := hf.finite_criticalPoints
  set V : Finset ℝ := hfin.toFinset.image f
  have hmem : ∀ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → f a ∈ V := fun a ha ↦
    Finset.mem_image_of_mem f (hfin.mem_toFinset.2 (mem_criticalPoints_iff_mfderiv_eq_zero.2 ha))
  suffices H : ∀ n : ℕ, ∀ c', (V.filter (· < c')).card ≤ n → AeBelow f X₀ c' from H _ c le_rfl
  intro n
  induction n with
  | zero =>
    intro c' hc
    refine aeBelow_of_forall_le fun a ha ↦ not_lt.1 fun hlt ↦ ?_
    have h1 : f a ∈ V.filter (· < c') := Finset.mem_filter.2 ⟨hmem a ha, hlt⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at h1
    exact Finset.notMem_empty _ h1
  | succ n ih =>
    intro c' hc
    by_cases hne : (V.filter (· < c')).Nonempty
    · -- The largest critical value `v` below `c'`, and a level `c₀` just below it.
      obtain ⟨-, hvc⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      obtain ⟨c₀, hc₀, hlow⟩ : ∃ c₀ < (V.filter (· < c')).max' hne,
          ∀ w ∈ V, w < (V.filter (· < c')).max' hne → w < c₀ := by
        obtain ⟨c₀, hlo, hhi⟩ := Order.exists_between_finsets
          (V.filter (· < (V.filter (· < c')).max' hne)) {(V.filter (· < c')).max' hne}
          (by simp +contextual)
        exact ⟨c₀, hhi _ (Finset.mem_singleton_self _),
          fun w hw hwv ↦ hlo w (Finset.mem_filter.2 ⟨hw, hwv⟩)⟩
      have hmem' : ∀ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → f a < c' → f a ∈ V.filter (· < c') :=
        fun a ha hlt ↦ Finset.mem_filter.2 ⟨hmem a ha, hlt⟩
      refine AeBelow.step hX₀ hf hc₀ hvc.le (fun a ha hlt ↦ hlow _ (hmem a ha) hlt)
        (fun a ha hlt ↦ ?_) (ih c₀ ?_)
      · rcases (Finset.le_max' (V.filter (· < c')) _ (hmem' a ha hlt)).lt_or_eq with h | h
        · exact Or.inl (hlow _ (hmem a ha) h)
        · exact Or.inr h
      · have hsub : V.filter (· < c₀) ⊂ V.filter (· < c') := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
            exact Finset.mem_filter.2 ⟨hw1, hw2.trans (hc₀.trans hvc)⟩
          · have h1 : (V.filter (· < c')).max' hne ∈ V.filter (· < c₀) := by
              rw [heq]
              exact Finset.max'_mem _ hne
            exact lt_asymm (Finset.mem_filter.1 h1).2 hc₀
        exact Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hc)
    · exact aeBelow_of_forall_le fun a ha ↦ not_lt.1 fun hlt ↦
        hne ⟨f a, Finset.mem_filter.2 ⟨hmem a ha, hlt⟩⟩

/-- **Almost every small parameter gives a Morse–Smale field.** Let `f` be a Morse function on a
compact boundaryless manifold modelled on a real normed space of finite dimension, and `X₀` a
pseudo-gradient adapted to `f`. Then there are a finite family of smooth vector fields `Y i`, all
vanishing outside one compact set `K` that contains no critical point of `f`, and `ε > 0`, such
that for every `s : ι → ℝ` of sup norm `‖s‖ < ε` the field `X₀ + ∑ i, s i • Y i` is a
pseudo-gradient adapted to `f`, and for almost every such `s` it satisfies the Morse–Smale
condition. -/
theorem exists_ae_isMorseSmale_add_sum_smul (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x) (K : Set M),
      IsCompact K ∧ (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧ (∀ i, ∀ x ∉ K, Y i x = 0) ∧
      Disjoint K (criticalPoints 𝓘(ℝ, E) f) ∧ ∃ ε > 0,
      (∀ s : ι → ℝ, ‖s‖ < ε → IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i)) ∧
      ∀ᵐ s ∂(volume : Measure (ι → ℝ)), ‖s‖ < ε →
        ∀ hX : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i), hX.IsMorseSmale := by
  -- All critical values lie below some level `m + 1`.
  obtain ⟨m, hm⟩ := (hf.finite_criticalPoints.image f).bddAbove
  obtain ⟨ι, _, Y, K, hK, hY, hYK, -, hKf, -, ε, hε, hae⟩ := hX₀.aeBelow hf (m + 1)
  obtain ⟨δ, hδ, hadapt⟩ := hX₀.exists_pos_forall_norm_lt_add_sum_smul
    (hf.contMDiff.of_le (by simp)) hY hK hYK hKf
  refine ⟨ι, inferInstance, Y, K, hK, hY, hYK, disjoint_left.2 fun x hxK hx ↦
    hKf x hxK (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx), min ε δ, lt_min hε hδ,
    fun s hs ↦ hadapt s (hs.trans_le (min_le_right _ _)), ?_⟩
  filter_upwards [hae] with s hs hsε hXs
  exact .of_forall fun p q y hp hq hy ↦ hs (hsε.trans_le (min_le_left _ _)) hXs hp hq
    ((hm (mem_image_of_mem f (mem_criticalPoints_iff_mfderiv_eq_zero.2 hp))).trans_lt
      (lt_add_one m)) hy

/-- **Morse–Smale fields exist for arbitrarily small parameters.** Let `f` be a Morse function on
a compact boundaryless manifold modelled on a real normed space of finite dimension, and `X₀` a
pseudo-gradient adapted to `f`. Then there is a finite family of smooth vector fields `Y i`, all
vanishing outside one compact set `K` that contains no critical point of `f`, such that for every
`ε > 0` some `s : ι → ℝ` of sup norm `‖s‖ < ε` makes `X₀ + ∑ i, s i • Y i` a pseudo-gradient
adapted to `f` that satisfies the Morse–Smale condition. -/
theorem exists_isMorseSmale_add_sum_smul (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x) (K : Set M),
      IsCompact K ∧ (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧ (∀ i, ∀ x ∉ K, Y i x = 0) ∧
      Disjoint K (criticalPoints 𝓘(ℝ, E) f) ∧ ∀ ε > 0, ∃ s : ι → ℝ, ‖s‖ < ε ∧
        ∃ hX : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i), hX.IsMorseSmale := by
  obtain ⟨ι, _, Y, K, hK, hY, hYK, hKc, ε₀, hε₀, hadapt, hae⟩ :=
    hX₀.exists_ae_isMorseSmale_add_sum_smul hf
  refine ⟨ι, inferInstance, Y, K, hK, hY, hYK, hKc, fun ε hε ↦ ?_⟩
  -- A good parameter of norm less than `min ε ε₀`.
  obtain ⟨s, hsb, hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (s := Metric.ball (0 : ι → ℝ) (min ε ε₀))
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 (lt_min hε hε₀))).ne'
    (ae_restrict_of_ae hae)
  have hsn : ‖s‖ < min ε ε₀ := mem_ball_zero_iff.1 hsb
  have hXs := hadapt s (hsn.trans_le (min_le_right _ _))
  exact ⟨s, hsn.trans_le (min_le_left _ _), hXs, hs (hsn.trans_le (min_le_right _ _)) hXs⟩

/-- **Morse–Smale adapted pseudo-gradients exist.** Let `f` be a Morse function on a compact
boundaryless manifold modelled on a real normed space of finite dimension, and `X₀` a
pseudo-gradient adapted to `f`. Then there is a pseudo-gradient `X` adapted to `f` that agrees
with `X₀` on an open set containing every critical point of `f` and satisfies the Morse–Smale
condition: for all critical points `a` and `b`, the unstable manifold of `a` and the stable
manifold of `b` for `X` meet transversally.

Closeness of `X` to `X₀` in the parameter `s`, hence in any norm on the span of the `Y i`, is
stated by `exists_isMorseSmale_add_sum_smul`. Neither closeness in a topology on all vector fields
nor density among adapted pseudo-gradients is stated (`ERRATA.md`, *Audin–Damian's Theorem 2.2.5
without density*). -/
theorem exists_isMorseSmale_eqOn (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X) (U : Set M),
      IsOpen U ∧ criticalPoints 𝓘(ℝ, E) f ⊆ U ∧ EqOn X X₀ U ∧ hX.IsMorseSmale := by
  obtain ⟨ι, _, Y, K, hK, -, hYK, hKc, h⟩ := hX₀.exists_isMorseSmale_add_sum_smul hf
  obtain ⟨s, -, hXs, hMS⟩ := h 1 one_pos
  exact ⟨_, hXs, Kᶜ, hK.isClosed.isOpen_compl, hKc.subset_compl_left,
    Pi.eqOn_add_sum_smul_compl (g := X₀) (t := Finset.univ) (fun i _ ↦ hYK i) s, hMS⟩

end IsAdaptedPseudoGradient

end TauCeti

end
