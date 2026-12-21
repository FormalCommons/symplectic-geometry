/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood
import TauCeti.Topology.Covering.Quotient

/-!
# Quotient coverings by free actions of finite groups

A quotient map whose fibres are the orbits of a free action of a finite group, by homeomorphisms
of a Hausdorff space, is a quotient covering map
(`Topology.IsQuotientMap.isQuotientCoveringMap_of_finite`). This is the case of a finite group in
Mathlib's `Topology.IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul`, without
its hypothesis that the space is locally compact. The neighbourhoods whose translates are
pairwise disjoint are Tau Ceti's clean neighbourhoods (`TauCeti.MulAction.exists_isGClean`).

A quotient covering map stays one when it is precomposed with a homeomorphism that commutes
with an action of `G` that the new space already has
(`IsQuotientCoveringMap.comp_homeomorph_of_map_smul`), such as `Homeomorph.ulift`, which moves the
covering space to another universe. This is Tau Ceti's `IsQuotientCoveringMap.comp_homeomorph`,
which transports the action along the homeomorphism, since that transported action is then the
given one. Mathlib has the composition on the other side,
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
    (hφ : ∀ (g : G) (e : E'), φ (g • e) = g • φ e) : IsQuotientCoveringMap (f ∘ φ) G := by
  convert hf.comp_homeomorph φ
  refine MulAction.ext (funext₂ fun g e ↦ φ.injective ?_)
  exact (hφ g e).trans (φ.toEquiv.apply_symm_apply _).symm

end IsQuotientCoveringMap

end
