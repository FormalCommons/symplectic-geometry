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
when `M` is. The blowdown `Blowup c → M` is a quotient map: it maps open sets off the exceptional
divisor to open sets, and open neighbourhoods of the divisor to neighbourhoods of `p₀`, since such
a neighbourhood contains the points of the model over a small closed ball
(`BlowupModel.exists_closedNbhd_subset`). Its fibres are connected: a point off the centre, and
over the centre the exceptional divisor, the continuous image of the connected projective space
`ℙ ℂ ℂⁿ⁺¹` (Tau Ceti's `Projectivization.instPathConnectedSpace`). Mathlib's
`Topology.IsCoinducing.isConnected_preimage_of_isClosed` then shows that the blowup is connected.

## Main results

* `SymplecticGeometry.Blowup.isConnected_exceptionalDivisor`: the exceptional divisor is
  connected.
* `SymplecticGeometry.Blowup.isOpen_blowdown_image`,
  `SymplecticGeometry.Blowup.blowdown_image_mem_nhds_center`: the blowdown maps open sets off the
  divisor to open sets, and open neighbourhoods of the divisor to neighbourhoods of the centre.
* `SymplecticGeometry.Blowup.isQuotientMap_blowdown`: the blowdown is a quotient map.
* `SymplecticGeometry.Blowup.isConnected_preimage_blowdown`: its fibres are connected.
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
centre. -/
theorem blowdown_image_mem_nhds_center {U : Set (Blowup c)} (hU : IsOpen U)
    (hDU : exceptionalDivisor c ⊆ U) : blowdown c '' U ∈ 𝓝 p₀ := by
  -- Such a neighbourhood contains the points of the model over a small closed ball, and every
  -- point near `p₀` is the blowdown of one of them.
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

/-- The blowdown is a quotient map. -/
theorem isQuotientMap_blowdown : IsQuotientMap (blowdown c) := by
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun s ↦
    ⟨fun hs ↦ ?_, fun hs ↦ hs.preimage (blowdown c).continuous⟩, surjective_blowdown c⟩
  rw [← image_preimage_eq s (surjective_blowdown c)]
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  by_cases hzD : z ∈ exceptionalDivisor c
  · -- The whole divisor lies over `p₀ ∈ s`, so inside the open preimage of `s`.
    rw [mem_preimage, (blowdown_eq_center_iff c).2 hzD] at hz
    rw [(blowdown_eq_center_iff c).2 hzD]
    exact blowdown_image_mem_nhds_center c hs fun w hw ↦
      show blowdown c w ∈ s from ((blowdown_eq_center_iff c).2 hw).symm ▸ hz
  · exact Filter.mem_of_superset
      ((isOpen_blowdown_image c (hs.inter (isClosed_exceptionalDivisor c).isOpen_compl)
        inter_subset_right).mem_nhds ⟨z, ⟨hz, hzD⟩, rfl⟩)
      (image_mono inter_subset_left)

/-- The fibres of the blowdown are connected: over the centre it is the exceptional divisor, and
over any other point `x` the single point `ofPunctured c x`. -/
theorem isConnected_preimage_blowdown (x : M) : IsConnected (blowdown c ⁻¹' {x}) := by
  by_cases hx : x = p₀
  · have h : blowdown c ⁻¹' {x} = exceptionalDivisor c := by
      ext z
      rw [mem_preimage, mem_singleton_iff, hx, blowdown_eq_center_iff]
    exact h ▸ isConnected_exceptionalDivisor c
  · have h : blowdown c ⁻¹' {x} = {ofPunctured c x} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [mem_singleton_iff.1 hz]; exact blowdown_ofPunctured c x⟩
      have hzD : z ∉ exceptionalDivisor c := by
        rw [← blowdown_eq_center_iff, mem_singleton_iff.1 hz]
        exact hx
      rw [mem_singleton_iff, ← mem_singleton_iff.1 hz, ofPunctured_blowdown hzD]
    exact h ▸ isConnected_singleton

/-- **The blowup of a connected space is connected.** -/
instance [ConnectedSpace M] : ConnectedSpace (Blowup c) :=
  connectedSpace_iff_univ.2 <| by
    simpa using (isQuotientMap_blowdown c).isCoinducing.isConnected_preimage_of_isClosed
      (isConnected_preimage_blowdown c) isClosed_univ isConnected_univ

/-- The blowup of a preconnected space is preconnected. -/
instance [PreconnectedSpace M] : PreconnectedSpace (Blowup c) :=
  -- `M` contains `p₀`, so it is connected.
  have : ConnectedSpace M := { toNonempty := ⟨p₀⟩ }
  inferInstance

end Blowup

end SymplecticGeometry

end
