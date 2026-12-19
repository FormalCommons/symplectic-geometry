/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Continuity of images of a compact set into `NonemptyCompacts`

Let `F : X → α → β` be continuous on `S ×ˢ K`, with `K` compact. Then a family of nonempty
compact sets `G : X → NonemptyCompacts β` with `G x = F x '' K` for `x ∈ S` is continuous on `S`
for the Vietoris topology (`TopologicalSpace.NonemptyCompacts.continuousOn_of_coe_eq_image`).
The proof restricts to the subtypes `S` and `K` and applies Mathlib's
`Continuous.nonemptyCompacts_map'` to the constant family `⊤ : NonemptyCompacts K`. When `β` is
an emetric space, the Vietoris topology is the topology of the Hausdorff distance.
-/

public section

open Set

namespace TopologicalSpace.NonemptyCompacts

variable {X α β : Type*} [TopologicalSpace X] [TopologicalSpace α] [TopologicalSpace β]

/-- Let `F : X → α → β` be continuous on `S ×ˢ K`, with `K` compact. A family `G` of nonempty
compact sets with `G x = F x '' K` for `x ∈ S` is continuous on `S`. -/
theorem continuousOn_of_coe_eq_image {F : X → α → β} {K : Set α} {S : Set X}
    {G : X → NonemptyCompacts β} (hK : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ K))
    (hG : ∀ x ∈ S, (G x : Set β) = F x '' K) : ContinuousOn G S := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · intro x hx
    simpa [hG x hx] using (G x).nonempty
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := ⟨⟨a, ha⟩⟩
  have hg : Continuous (Function.uncurry fun (x : S) (k : K) ↦ F x k) :=
    hF.comp_continuous (f := fun p : S × K ↦ ((p.1 : X), (p.2 : α))) (by fun_prop)
      fun p ↦ ⟨p.1.property, p.2.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert (continuous_const (y := (⊤ : NonemptyCompacts K))).nonemptyCompacts_map' hg using 1
  ext x : 1
  apply NonemptyCompacts.ext
  simp [hG x x.property, ← image_eq_range]

end TopologicalSpace.NonemptyCompacts

end
