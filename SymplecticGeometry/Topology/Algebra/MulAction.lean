/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.MulAction
public import SymplecticGeometry.Algebra.Group.Action.Opposite
public import SymplecticGeometry.Algebra.Group.Action.Trivial

/-!
# Continuous actions: right actions, trivial actions, sums, compact monoids

For a commutative monoid `G`, an action of `Gᵐᵒᵖ` on `X` gives an action of `G` on `X`,
`MulAction.ofMulOpposite`. This file shows that it is jointly continuous when the action of
`Gᵐᵒᵖ` is (`MulAction.continuousSMul_ofMulOpposite`), by Mathlib's
`MulAction.continuousSMul_compHom` applied to the continuous map `MulOpposite.op`. The trivial
action `MulAction.trivial` of a monoid on a space is jointly continuous too
(`MulAction.continuousSMul_trivial`). The orbit projection of a group action, as a continuous
map, is `MulAction.orbitRel.Quotient.mkContinuousMap`.

It also shows that, for a compact monoid acting continuously on a locally compact space, a compact
set inside an invariant open set `U` has an invariant compact neighbourhood inside `U`
(`MulAction.exists_isCompact_subMulAction_mem_nhdsSet`): the saturation `G • L` of a compact
neighbourhood `L`.

The summandwise action of `M` on a sum `X ⊕ Y` (Mathlib's `Mathlib.Algebra.Group.Action.Sum`) is
jointly continuous when the actions on `X` and `Y` are (`Sum.continuousSMul`, with its additive
version `Sum.continuousVAdd`), as Mathlib's `Prod.continuousSMul` is for a product.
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

/-- The trivial action `MulAction.trivial` of a monoid on a topological space, `m • x = x`, is
jointly continuous. -/
theorem continuousSMul_trivial [Monoid G] [TopologicalSpace G] [TopologicalSpace X] :
    letI := trivial G X
    ContinuousSMul G X :=
  letI := trivial G X
  ⟨continuous_snd.congr fun p ↦ (trivial_smul_def p.1 p.2).symm⟩

open Set Topology Pointwise

/-- For a compact monoid `G` acting continuously on a locally compact space `X`, a compact set `s`
contained in a `G`-invariant open set `U` has a compact `G`-invariant neighbourhood contained
in `U`. -/
theorem exists_isCompact_subMulAction_mem_nhdsSet [Monoid G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [LocallyCompactSpace X] [MulAction G X]
    [ContinuousSMul G X] {s U : Set X} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hUinv : ∀ g : G, ∀ x ∈ U, g • x ∈ U) :
    ∃ K : SubMulAction G X, IsCompact (K : Set X) ∧ (K : Set X) ∈ 𝓝ˢ s ∧ (K : Set X) ⊆ U := by
  obtain ⟨L, hL, hsL, hLU⟩ := exists_compact_between hs hU hsU
  refine ⟨⟨(univ : Set G) • L, ?_⟩, isCompact_univ.smul_set hL, ?_, ?_⟩
  · rintro g _ ⟨a, -, x, hx, rfl⟩
    exact ⟨g * a, mem_univ _, x, hx, mul_smul g a x⟩
  · refine subset_interior_iff_mem_nhdsSet.1 (hsL.trans (interior_mono fun x hx ↦ ?_))
    exact ⟨1, mem_univ _, x, hx, one_smul G x⟩
  · exact smul_subset_iff.2 fun a _ x hx ↦ hUinv a x (hLU hx)

variable (G X) in
/-- The projection of a space `X` onto its space of orbits under an action of a group `G`, as a
continuous map. -/
@[to_additive /-- The projection of a space `X` onto its space of orbits under an additive
action of an additive group `G`, as a continuous map. -/]
def orbitRel.Quotient.mkContinuousMap [Group G] [MulAction G X] [TopologicalSpace X] :
    C(X, orbitRel.Quotient G X) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The projection `MulAction.orbitRel.Quotient.mkContinuousMap` sends a point to its orbit. -/
@[to_additive (attr := simp) /-- The projection `AddAction.orbitRel.Quotient.mkContinuousMap`
sends a point to its orbit. -/]
theorem orbitRel.Quotient.mkContinuousMap_apply [Group G] [MulAction G X] [TopologicalSpace X]
    (x : X) : orbitRel.Quotient.mkContinuousMap G X x = Quotient.mk _ x :=
  (rfl)

end MulAction

/-- The summandwise action on a sum `X ⊕ Y` is jointly continuous when the actions on `X` and on
`Y` are. -/
@[to_additive /-- The summandwise additive action on a sum `X ⊕ Y` is jointly continuous when the
actions on `X` and on `Y` are. -/]
instance Sum.continuousSMul {M X Y : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [TopologicalSpace Y] [SMul M X] [SMul M Y] [ContinuousSMul M X] [ContinuousSMul M Y] :
    ContinuousSMul M (X ⊕ Y) where
  continuous_smul := by
    convert (continuous_smul.sumMap continuous_smul).comp
      (Homeomorph.prodSumDistrib (X := M) (Y := X) (Z := Y)).continuous using 1
    ext ⟨a, x | y⟩ <;> rfl

end
