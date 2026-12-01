/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.Section

/-!
# The blowup of a connected space is connected

For a chart `c` of `M` centred at `p₀`, the blowup `SymplecticGeometry.Blowup c` is connected
when `M` is. The exceptional divisor is connected, being the continuous image of the connected
projective space `ℙ ℂ ℂⁿ⁺¹` (Tau Ceti's `Projectivization.instPathConnectedSpace`), so a clopen
subset `U` of the blowup contains it or misses it; say it contains it. The blowdown is a bijection
off the divisor, onto `M \ {p₀}`, and maps open sets off the divisor to open sets. It also maps
every open neighbourhood of the divisor to a neighbourhood of `p₀`, since such a neighbourhood
contains the points of the model over a small closed ball (`BlowupModel.exists_closedNbhd_subset`).
So the images of `U` and of its complement are disjoint open subsets of `M` that cover it, the
first containing `p₀`; when `M` is connected the second is empty, and `U` is everything.

## Main results

* `SymplecticGeometry.Blowup.isConnected_exceptionalDivisor`: the exceptional divisor is
  connected.
* `SymplecticGeometry.Blowup.isOpen_blowdown_image`,
  `SymplecticGeometry.Blowup.blowdown_image_mem_nhds_center`: the blowdown maps open sets off the
  divisor to open sets, and open neighbourhoods of the divisor to neighbourhoods of the centre.
* The instances `PreconnectedSpace (Blowup c)` and `ConnectedSpace (Blowup c)` when `M` is
  preconnected, resp. connected.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1.
-/

public section

open Set Function Topology

namespace SymplecticGeometry

namespace Blowup

open GluedAlong (inl inr)
open BlowupModel (closedNbhd exists_closedNbhd_subset mem_closedNbhd_iff)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M] {p₀ : M}
  (c : BlowupChart (n := n) M p₀)

/-- The exceptional divisor is connected, as the image of the connected space `ℙ ℂ ℂⁿ⁺¹`. -/
theorem isConnected_exceptionalDivisor : IsConnected (exceptionalDivisor c) := by
  rw [exceptionalDivisor_def]
  exact isConnected_range (continuous_ofDirection c)

/-- The blowdown maps an open set off the exceptional divisor to an open set of `M`. -/
theorem isOpen_blowdown_image {s : Set (Blowup c)} (hs : IsOpen s)
    (hsD : s ⊆ (exceptionalDivisor c)ᶜ) : IsOpen (blowdown c '' s) := by
  rw [← range_inl] at hsD
  have h : blowdown c '' s = Subtype.val '' (inl (gluingHomeomorph c) ⁻¹' s) := by
    conv_lhs => rw [← image_preimage_eq_of_subset hsD, image_image]
    simp only [blowdown_inl]
  rw [h]
  exact (puncturedOpens c).isOpen.isOpenMap_subtypeVal _
    (hs.preimage (GluedAlong.isOpenEmbedding_inl _).continuous)

/-- The blowdown maps an open neighbourhood of the exceptional divisor to a neighbourhood of the
centre. Such a neighbourhood contains the points of the model over a small closed ball, and every
point near `p₀` is the blowdown of one of them. -/
theorem blowdown_image_mem_nhds_center {U : Set (Blowup c)} (hU : IsOpen U)
    (hDU : exceptionalDivisor c ⊆ U) : blowdown c '' U ∈ 𝓝 p₀ := by
  set e := TauCeti.complexToRealEuclidean (Fin (n + 1))
  set V : Set (BlowupModel n) := Subtype.val '' (inr (gluingHomeomorph c) ⁻¹' U)
  have hV : IsOpen V := (modelOpens c).isOpen.isOpenMap_subtypeVal _
    (hU.preimage (GluedAlong.continuous_inr _))
  obtain ⟨ε, hε, hεV⟩ : ∃ ε, 0 < ε ∧ closedNbhd n ε ⊆ V := by
    refine exists_closedNbhd_subset (hV.mem_nhdsSet.2 fun y hy ↦ ?_)
    have hy0 := BlowupModel.mem_exceptionalDivisor_iff.1 hy
    have hyc : y ∈ modelOpens c := by
      rw [mem_modelOpens, hy0]
      exact c.zero_mem_target
    exact ⟨⟨y, hyc⟩, hDU ((inr_mem_exceptionalDivisor_iff c).2 hy0), rfl⟩
  have hW : IsOpen (c.source ∩ c ⁻¹' {z | ‖e z‖ < ε}) :=
    c.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
  refine Filter.mem_of_superset (hW.mem_nhds ⟨c.mem_source, by simpa [c.map_center] using hε⟩)
    fun x hx ↦ ?_
  by_cases hx₀ : x = p₀
  · rw [hx₀]
    exact ⟨ofDirection c (Classical.arbitrary _), hDU (ofDirection_mem_exceptionalDivisor c _),
      blowdown_ofDirection c _⟩
  -- Off the centre, `x` is glued to a point of the model over `c x`, which lies in `V`.
  set x' : puncturedOpens c := ⟨x, (mem_puncturedOpens c).2 hx₀⟩
  have hxs : x' ∈ puncturedSourceOpens c := (mem_puncturedSourceOpens c).2 hx.1
  have hy : ((gluingHomeomorph c ⟨x', hxs⟩ : modelOpens c) : BlowupModel n) ∈ V := hεV <| by
    rw [mem_closedNbhd_iff, blowdown_gluingHomeomorph]
    exact hx.2.le
  obtain ⟨y', hy'U, hy'⟩ := hy
  refine ⟨inl (gluingHomeomorph c) x', ?_, blowdown_inl c x'⟩
  rw [← GluedAlong.inr_apply (gluingHomeomorph c) ⟨x', hxs⟩, ← Subtype.ext hy']
  exact hy'U

/-- A clopen subset of the blowup of a preconnected space that contains the exceptional divisor
is everything. Its image and the image of its complement under the blowdown are disjoint open
sets that cover `M`. -/
private theorem eq_univ_of_isClopen_of_exceptionalDivisor_subset [PreconnectedSpace M]
    {U : Set (Blowup c)} (hU : IsClopen U) (hDU : exceptionalDivisor c ⊆ U) : U = univ := by
  have hUc : Uᶜ ⊆ (exceptionalDivisor c)ᶜ := compl_subset_compl.2 hDU
  have hA : IsOpen (blowdown c '' U) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzD : z ∈ exceptionalDivisor c
    · rw [(blowdown_eq_center_iff c).2 hzD]
      exact blowdown_image_mem_nhds_center c hU.isOpen hDU
    · exact Filter.mem_of_superset
        ((isOpen_blowdown_image c (hU.isOpen.inter (isClosed_exceptionalDivisor c).isOpen_compl)
          inter_subset_right).mem_nhds ⟨z, ⟨hz, hzD⟩, rfl⟩)
        (image_mono inter_subset_left)
  have hB : IsOpen (blowdown c '' Uᶜ) := isOpen_blowdown_image c hU.isClosed.isOpen_compl hUc
  have hAB : (blowdown c '' U)ᶜ = blowdown c '' Uᶜ := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨z, rfl⟩ := surjective_blowdown c x
      exact ⟨z, fun hz ↦ hx ⟨z, hz, rfl⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, hzw⟩
      have hwD : w ∉ exceptionalDivisor c := hUc hw
      have hzD : z ∉ exceptionalDivisor c := fun hzD ↦
        hwD ((blowdown_eq_center_iff c).1 (hzw ▸ (blowdown_eq_center_iff c).2 hzD))
      exact hw (injOn_blowdown c hzD hwD hzw ▸ hz)
  rcases isClopen_iff.1 ⟨by rw [← isOpen_compl_iff, hAB]; exact hB, hA⟩ with h | h
  · exact absurd (h ▸ mem_image_of_mem _ (hDU (ofDirection_mem_exceptionalDivisor c
      (Classical.arbitrary _)))) (notMem_empty _)
  · rw [h, compl_univ, eq_comm, image_eq_empty, compl_empty_iff] at hAB
    exact hAB

/-- The blowup of a preconnected space is preconnected. -/
instance [PreconnectedSpace M] : PreconnectedSpace (Blowup c) := by
  refine preconnectedSpace_iff_clopen.2 fun U hU ↦ ?_
  have hD := (isConnected_exceptionalDivisor c).isPreconnected
  by_cases h : (exceptionalDivisor c ∩ U).Nonempty
  · exact Or.inr (eq_univ_of_isClopen_of_exceptionalDivisor_subset c hU (hD.subset_isClopen hU h))
  · exact Or.inl (compl_univ_iff.1 (eq_univ_of_isClopen_of_exceptionalDivisor_subset c hU.compl
      fun z hz hzU ↦ h ⟨z, hz, hzU⟩))

/-- **The blowup of a connected space is connected.** -/
instance [ConnectedSpace M] : ConnectedSpace (Blowup c) :=
  { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }

end Blowup

end SymplecticGeometry

end
