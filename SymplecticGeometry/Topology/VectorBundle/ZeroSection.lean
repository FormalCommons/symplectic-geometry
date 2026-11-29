/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.ZeroSection
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Topology.VectorBundle.Radius
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# The zero section of a bundle: complements of its points and its neighbourhoods

Set identities relating Tau Ceti's set of nonzero vectors `TauCeti.zeroSectionCompl F E` of a
bundle `E → B` to the complement of a single point `0_b` of the zero section. They use only that
the fibres have a zero: no topology or linear structure.

## Main results

* `TauCeti.zeroSectionCompl_union_compl_preimage_singleton`: the nonzero vectors together with
  the points off the fibre over `b` form the complement of `0_b`.
* `TauCeti.zeroSectionCompl_subset_compl_singleton_zeroSection`: the nonzero vectors lie off
  `0_b`.

Over a compact base, the neighbourhoods of the zero section of a continuous Riemannian bundle have
a basis of the sets of vectors of norm less than `r`, for `r > 0`
(`Bundle.hasBasis_nhdsSet_range_zeroSection`), by Tau Ceti's
`IsCompact.exists_pos_forall_norm_le_subset_bundle`.
-/

public section

open Bundle Set
open scoped Topology

namespace TauCeti

variable {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Zero (E b)]

variable {F E} in
/-- The points of the total space that are nonzero vectors or lie off the fibre over `b` are
the points other than the zero vector `0_b`. -/
theorem zeroSectionCompl_union_compl_preimage_singleton (b : B) :
    zeroSectionCompl F E ∪ (π F E ⁻¹' {b})ᶜ = {zeroSection F E b}ᶜ := by
  ext ⟨b', v⟩
  simp only [mem_union, mem_zeroSectionCompl, mem_compl_iff, mem_preimage, mem_singleton_iff,
    zeroSection, TotalSpace.mk.injEq, not_and]
  constructor
  · rintro (hv | hb) rfl
    exacts [fun h ↦ hv (eq_of_heq h), (hb rfl).elim]
  · intro h
    by_cases hb : b' = b
    · subst hb
      exact Or.inl fun hv ↦ h rfl (heq_of_eq hv)
    · exact Or.inr hb

/-- The nonzero vectors of a bundle lie in the complement of the point `0_b` of the zero
section. -/
theorem zeroSectionCompl_subset_compl_singleton_zeroSection (b : B) :
    zeroSectionCompl F E ⊆ {zeroSection F E b}ᶜ := by
  rw [zeroSectionCompl_eq_compl_range]
  exact compl_subset_compl.2 (singleton_subset_iff.2 (mem_range_self b))

end TauCeti

namespace Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]

variable (F V) in
/-- Over a compact base, the sets `{v | ‖v‖ < r}`, for `r > 0`, form a basis of the
neighbourhoods of the zero section of a continuous Riemannian bundle. -/
theorem hasBasis_nhdsSet_range_zeroSection [CompactSpace B] :
    (𝓝ˢ (range (zeroSection F V))).HasBasis (fun r : ℝ ↦ 0 < r)
      fun r ↦ {v : TotalSpace F V | ‖v.snd‖ < r} := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨r, hr, hrU⟩ ↦ Filter.mem_of_superset ?_ hrU⟩⟩
  · obtain ⟨W, ⟨hWo, hKW⟩, hWU⟩ := (hasBasis_nhdsSet _).mem_iff.1 hU
    obtain ⟨r, hr, hrW⟩ := isCompact_univ.exists_pos_forall_norm_le_subset_bundle hWo
      fun b _ ↦ hKW ⟨b, rfl⟩
    exact ⟨r, hr, fun v (hv : ‖v.snd‖ < r) ↦ hWU (hrW v.proj (mem_univ _) v.snd hv.le)⟩
  · refine (isOpen_lt TauCeti.ContinuousFiberNorm.continuous_norm
      continuous_const).mem_nhdsSet.2 ?_
    rintro _ ⟨b, rfl⟩
    rw [mem_ofPred_eq, zeroSection_snd, norm_zero]
    exact hr

end Bundle

end
