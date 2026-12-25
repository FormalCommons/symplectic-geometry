/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Logic.Equiv.Basic

/-!
# A preimage in a subspace and an intersection

For subsets `s` and `t` of a topological space `X`, the preimage of `t` in the subspace `s`, a
subspace of the subspace `s`, is homeomorphic to the subspace `s ∩ t` of `X`
(`Homeomorph.Set.preimageValInter`). The homeomorphism sends each point to itself, as the coercion
lemmas `Homeomorph.Set.preimageValInter_apply_coe` and
`Homeomorph.Set.preimageValInter_symm_apply_coe` say.

This is the homeomorphism counterpart of Mathlib's `Equiv.subtypeSubtypeEquivSubtypeInter` (and of
the inverse of `Equiv.Set.sep`): `Homeomorph.Set.preimageValInter_toEquiv` and
`Homeomorph.Set.preimageValInter_symm_toEquiv` identify the underlying bijections. For `t ⊆ s`,
Tau Ceti's `Homeomorph.Set.preimageVal` identifies the same preimage with `t` itself.

Swapping the roles of `s` and `t`, the preimage of `t` in `s` and the preimage of `s` in `t` are
homeomorphic, again by the map that keeps each point of `X` (`Homeomorph.Set.preimageValComm`).
As a bijection this is Tau Ceti's `Equiv.subtypeSubtypeComm`
(`Homeomorph.Set.preimageValComm_toEquiv`), and it is `Homeomorph.Set.preimageValInter s t`
followed by the inverse of `Homeomorph.Set.preimageValInter t s`, through `s ∩ t = t ∩ s`
(`Homeomorph.Set.preimageValComm_eq_trans`).

## Main definitions

* `Homeomorph.Set.preimageValInter`: the homeomorphism
  `(Subtype.val ⁻¹' t : Set s) ≃ₜ ↥(s ∩ t)`.
* `Homeomorph.Set.preimageValComm`: the homeomorphism
  `(Subtype.val ⁻¹' t : Set s) ≃ₜ (Subtype.val ⁻¹' s : Set t)`.
-/

public section

namespace Homeomorph.Set

variable {X : Type*} [TopologicalSpace X] (s t : Set X)

/-- For subsets `s` and `t` of `X`, the preimage of `t` in the subspace `s` is homeomorphic to the
subspace `s ∩ t` of `X`, by the map that sends a point to itself. -/
def preimageValInter : (Subtype.val ⁻¹' t : Set s) ≃ₜ ↥(s ∩ t) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun y := ⟨⟨y.val, y.property.1⟩, y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- As a bijection, `Homeomorph.Set.preimageValInter` is Mathlib's
`Equiv.subtypeSubtypeEquivSubtypeInter`.

This is a bridge for `rw`, not a `simp` lemma: its two sides have the same type only once `s ∩ t`
is unfolded, so after rewriting with it Mathlib's simp lemmas no longer apply. -/
theorem preimageValInter_toEquiv :
    (preimageValInter s t).toEquiv = Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ s) (· ∈ t) :=
  (rfl)

/-- As a bijection, the inverse of `Homeomorph.Set.preimageValInter` is Mathlib's
`Equiv.Set.sep`.

Like `Homeomorph.Set.preimageValInter_toEquiv`, this is a bridge for `rw`, not a `simp` lemma. -/
theorem preimageValInter_symm_toEquiv :
    (preimageValInter s t).symm.toEquiv = Equiv.Set.sep s (· ∈ t) :=
  (rfl)

@[simp]
theorem preimageValInter_apply_coe (x : (Subtype.val ⁻¹' t : Set s)) :
    (preimageValInter s t x : X) = x.val.val :=
  (rfl)

@[simp]
theorem preimageValInter_symm_apply_coe (y : ↥(s ∩ t)) :
    ((preimageValInter s t).symm y).val = ⟨y.val, y.property.1⟩ :=
  (rfl)

/-- For subsets `s` and `t` of `X`, the preimage of `t` in the subspace `s` is homeomorphic to the
preimage of `s` in the subspace `t`, by the map that sends a point to itself. -/
def preimageValComm : (Subtype.val ⁻¹' t : Set s) ≃ₜ (Subtype.val ⁻¹' s : Set t) where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun y := ⟨⟨y.val.val, y.property⟩, y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem preimageValComm_apply_coe_coe (x : (Subtype.val ⁻¹' t : Set s)) :
    ((preimageValComm s t x : t) : X) = x.val.val :=
  (rfl)

/-- The inverse of `Homeomorph.Set.preimageValComm s t` is `Homeomorph.Set.preimageValComm t s`. -/
@[simp]
theorem preimageValComm_symm : (preimageValComm s t).symm = preimageValComm t s :=
  (rfl)

/-- As a bijection, `Homeomorph.Set.preimageValComm` is Tau Ceti's `Equiv.subtypeSubtypeComm`
for the predicates `· ∈ s` and `· ∈ t`. -/
theorem preimageValComm_toEquiv :
    (preimageValComm s t).toEquiv =
      Equiv.subtypeSubtypeComm (p := (· ∈ s)) (q := (· ∈ t)) (fun _ _ ↦ Iff.rfl)
        (fun _ _ ↦ Iff.rfl) :=
  Equiv.ext fun x ↦ Subtype.ext <| Subtype.ext (Equiv.coe_coe_subtypeSubtypeComm_apply _ _ x).symm

/-- `Homeomorph.Set.preimageValComm s t` passes through the intersection: it is
`Homeomorph.Set.preimageValInter s t`, then `s ∩ t = t ∩ s`, then the inverse of
`Homeomorph.Set.preimageValInter t s`. -/
theorem preimageValComm_eq_trans :
    preimageValComm s t = ((preimageValInter s t).trans
      (Homeomorph.setCongr (Set.inter_comm s t))).trans (preimageValInter t s).symm :=
  Homeomorph.ext fun _ ↦ (rfl)

end Homeomorph.Set

end
