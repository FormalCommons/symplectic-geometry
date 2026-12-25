/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood

/-!
# Clean neighbourhoods and maps whose fibres are orbits

Let a group `G` act on a space `X`, and let `U` be a `G`-clean neighbourhood of `x`
(Tau Ceti's `TauCeti.MulAction.IsGClean`). The points that some element not fixing `x` carries
into `U` form a set disjoint from `U` (`TauCeti.MulAction.IsGClean.disjoint_setOf_smul_mem`).
For a map `p : X → Y` whose fibres lie in the `G`-orbits, such as the quotient map by `G`, the
preimage of `p '' U` lies in the union of `U` and of that set
(`TauCeti.MulAction.IsGClean.preimage_image_subset`). So a section of a sheaf over `U` extends by
zero to the preimage of `p '' U`.
-/

public section

namespace TauCeti.MulAction.IsGClean

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {x : X} {U : Set X}

/-- A `G`-clean neighbourhood `U` of `x` is disjoint from the set of points that an element not
fixing `x` carries into `U`. -/
theorem disjoint_setOf_smul_mem (hU : IsGClean G x U) :
    Disjoint U {z | ∃ g : G, g • x ≠ x ∧ g • z ∈ U} :=
  Set.disjoint_left.2 fun _ hz ⟨_, hg, hgz⟩ ↦ hg ((hU.smul_mem_iff hz).1 hgz)

/-- Let `U` be a `G`-clean neighbourhood of `x`, and `p : X → Y` a map whose fibres lie in the
`G`-orbits. Then every point of `p⁻¹ (p '' U)` lies in `U` or is carried into `U` by an element not
fixing `x`. -/
theorem preimage_image_subset (hU : IsGClean G x U) {p : X → Y}
    (horb : ∀ y z, p y = p z → ∃ g : G, g • y = z) :
    p ⁻¹' (p '' U) ⊆ U ∪ {z | ∃ g : G, g • x ≠ x ∧ g • z ∈ U} := by
  rintro z ⟨n, hn, hnz⟩
  obtain ⟨g, rfl⟩ := horb z n hnz.symm
  by_cases hg : g • x = x
  · refine Or.inl ?_
    have := (hU.smul_mem_iff hn (g := g⁻¹)).2 (inv_smul_eq_iff.2 hg.symm)
    rwa [inv_smul_smul] at this
  · exact Or.inr ⟨g, hg, hn⟩

end IsGClean

end TauCeti.MulAction

end
