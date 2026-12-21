/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood

/-!
# Quotient coverings by free actions of finite groups

A quotient map whose fibres are the orbits of a free action of a finite group, by homeomorphisms
of a Hausdorff space, is a quotient covering map
(`Topology.IsQuotientMap.isQuotientCoveringMap_of_finite`). This is the case of a finite group in
Mathlib's `Topology.IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul`, without
its hypothesis that the space is locally compact. The neighbourhoods whose translates are
pairwise disjoint are Tau Ceti's clean neighbourhoods (`TauCeti.MulAction.exists_isGClean`).

A quotient covering map stays one when it is precomposed with an equivariant homeomorphism
(`IsQuotientCoveringMap.comp_homeomorph_of_map_smul`), such as `Homeomorph.ulift`, which moves the
covering space to another universe. Tau Ceti's `IsQuotientCoveringMap.comp_homeomorph` instead
transports the action along the homeomorphism. Mathlib has the composition on the other side,
`IsQuotientCoveringMap.homeomorph_comp`.
-/

public section

open Set

open scoped Pointwise

namespace Topology.IsQuotientMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {f : E → X}

/-- A quotient map whose fibres are the orbits of a free action of a finite group on a Hausdorff
space, by homeomorphisms, is a quotient covering map for that group. -/
theorem isQuotientCoveringMap_of_finite [Finite G] [ContinuousConstSMul G E] [T2Space E]
    [IsCancelSMul G E] (hf : IsQuotientMap f)
    (hfG : ∀ {e₁ e₂}, f e₁ = f e₂ ↔ e₁ ∈ MulAction.orbit G e₂) : IsQuotientCoveringMap f G where
  __ := hf
  apply_eq_iff_mem_orbit := hfG
  disjoint e := by
    obtain ⟨U, -, hU⟩ := TauCeti.MulAction.exists_isGClean (G := G) e univ Filter.univ_mem
    refine ⟨U, hU.mem_nhds, fun g ⟨y, hgy, hy⟩ ↦ ?_⟩
    rw [image_smul] at hgy
    by_contra hg
    exact disjoint_left.mp (hU.disjoint_smul g fun h ↦ hg (IsCancelSMul.eq_one_of_smul h)) hy hgy

end Topology.IsQuotientMap

namespace IsQuotientCoveringMap

variable {E E' X G : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [Group G] [MulAction G E] [MulAction G E'] {f : E → X}

/-- A quotient covering map for an action of `G`, precomposed with a `G`-equivariant
homeomorphism, is a quotient covering map for `G`. -/
theorem comp_homeomorph_of_map_smul (hf : IsQuotientCoveringMap f G) (φ : E' ≃ₜ E)
    (hφ : ∀ (g : G) (e : E'), φ (g • e) = g • φ e) : IsQuotientCoveringMap (f ∘ φ) G where
  __ := hf.toIsQuotientMap.comp φ.isQuotientMap
  continuous_const_smul g := by
    have : (g • · : E' → E') = φ.symm ∘ (g • ·) ∘ φ := by
      funext e
      simp [← hφ]
    rw [this]
    exact φ.symm.continuous.comp ((hf.continuous_const_smul g).comp φ.continuous)
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    simp only [Function.comp_apply, hf.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff, ← hφ,
      φ.injective.eq_iff]
  disjoint e := by
    obtain ⟨U, hU, hdisj⟩ := hf.disjoint (φ e)
    refine ⟨φ ⁻¹' U, φ.continuous.continuousAt.preimage_mem_nhds hU,
      fun g ⟨y, ⟨z, hz, hzy⟩, hy⟩ ↦ hdisj g ⟨φ y, ⟨φ z, hz, ?_⟩, hy⟩⟩
    simp only [← hφ, ← hzy]

end IsQuotientCoveringMap

end
