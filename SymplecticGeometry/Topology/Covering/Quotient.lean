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

end
