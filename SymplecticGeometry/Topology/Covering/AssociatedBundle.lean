/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Covering.AssociatedBundle

/-!
# Equivariant functions of sections of an associated bundle

For a quotient covering map `p : E → X` with deck group `G` and a representation `ρ` of `G` on
`F`, Tau Ceti's `IsQuotientCoveringMap.associatedSectionEquiv` identifies the sections of the
associated bundle `E ×_G F` with the `G`-equivariant functions `E → F`. This file shows that at a
point `y : E` this identification is a single continuous linear equivalence from the fibre over
`p y` onto `F`, the same for every section
(`IsQuotientCoveringMap.exists_associatedSectionEquiv_apply_eq`).

The proof follows that of Tau Ceti's
`IsQuotientCoveringMap.associatedSectionEquiv_apply_eq_zero_iff`.
-/

public section

open Bundle

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)
  {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (ρ : G →* (F →L[𝕜] F)ˣ)

/-- At `y : E`, the equivariant functions of all sections of the associated bundle read the
value of the section at `p y` through one continuous linear equivalence `L` of the fibre over
`p y` with `F`. -/
theorem exists_associatedSectionEquiv_apply_eq (y : E) :
    ∃ L : (hp.associatedCore ρ).Fiber (p y) ≃L[𝕜] F, ∀ σ,
      (hp.associatedSectionEquiv ρ σ : E → F) y = L (σ (p y)) := by
  have hy : p y ∈ ((hp.associatedCore ρ).localTriv y).baseSet := by
    rw [associatedCore_localTriv_baseSet]
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  exact ⟨((hp.associatedCore ρ).localTriv y).continuousLinearEquivAt 𝕜 (p y) hy, fun σ ↦ by
    rw [associatedSectionEquiv_apply_coe,
      Trivialization.apply_eq_prod_continuousLinearEquivAt 𝕜 _ _ hy]⟩

end IsQuotientCoveringMap

end
