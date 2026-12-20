/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.MulAction
public import SymplecticGeometry.Algebra.Group.Action.Opposite
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Algebra.Group.Action.Pointwise.Set

/-!
# Continuous actions: right actions, invariant subsets, compact groups

For a commutative monoid `G`, an action of `Gᵐᵒᵖ` on `X` gives an action of `G` on `X`,
`MulAction.ofMulOpposite`. This file shows that it is jointly continuous when the action of
`Gᵐᵒᵖ` is (`MulAction.continuousSMul_ofMulOpposite`), by Mathlib's
`MulAction.continuousSMul_compHom` applied to the continuous map `MulOpposite.op`.

It also shows that a jointly continuous action restricts to a jointly continuous action on a
`SubMulAction` (`SubMulAction.continuousSMul`, beside Mathlib's
`SubMulAction.continuousConstSMul`), and that, for a compact group acting continuously on a
locally compact space, a compact set inside an invariant open set `U` has an invariant compact
neighbourhood inside `U` (`MulAction.exists_isCompact_subMulAction_mem_nhdsSet`): the saturation
`G • L` of a compact neighbourhood `L`.
-/

public section

namespace MulAction

variable {G X : Type*}

/-- For a commutative monoid `G`, the action `MulAction.ofMulOpposite` of `G` on `X` is jointly
continuous if the action of `Gᵐᵒᵖ` is. -/
theorem continuousSMul_ofMulOpposite [CommMonoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction Gᵐᵒᵖ X] [ContinuousSMul Gᵐᵒᵖ X] :
    letI := ofMulOpposite G X
    ContinuousSMul G X :=
  continuousSMul_compHom MulOpposite.continuous_op

end MulAction

/-- A `SubMulAction` inherits the joint continuity of the action. -/
@[to_additive /-- A `SubAddAction` inherits the joint continuity of the action. -/]
instance SubMulAction.continuousSMul {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [Monoid M] [MulAction M X] [ContinuousSMul M X] (p : SubMulAction M X) :
    ContinuousSMul M p :=
  ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

namespace MulAction

open Set Topology Pointwise

/-- For a compact group `G` acting continuously on a locally compact space `X`, a compact set `s`
contained in a `G`-invariant open set `U` has a compact `G`-invariant neighbourhood contained
in `U`. -/
theorem exists_isCompact_subMulAction_mem_nhdsSet {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [LocallyCompactSpace X] [MulAction G X]
    [ContinuousSMul G X] {s U : Set X} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hUinv : ∀ g : G, ∀ x ∈ U, g • x ∈ U) :
    ∃ K : SubMulAction G X, IsCompact (K : Set X) ∧ (K : Set X) ∈ 𝓝ˢ s ∧ (K : Set X) ⊆ U := by
  obtain ⟨L, hL, hsL, hLU⟩ := exists_compact_between hs hU hsU
  refine ⟨⟨(univ : Set G) • L, ?_⟩, isCompact_univ.smul_set hL, ?_, ?_⟩
  · exact fun g _ ↦ (smul_mem_univ_smul_iff g).2
  · refine subset_interior_iff_mem_nhdsSet.1 (hsL.trans (interior_mono fun x hx ↦ ?_))
    exact ⟨1, mem_univ _, x, hx, one_smul G x⟩
  · rintro _ ⟨a, -, x, hx, rfl⟩
    exact hUinv a x (hLU hx)

end MulAction

end
