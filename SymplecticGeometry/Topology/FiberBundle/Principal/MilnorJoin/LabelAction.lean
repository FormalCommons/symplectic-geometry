/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Basic

/-!
# The action on Milnor's total space through the vertex labels

A point of Tau Ceti's `TauCeti.MilnorTotalSpace X` is a finite formal convex combination of
vertices `vertex i x`, `x : X`. An action of `G` on `X` therefore acts on `MilnorTotalSpace X`
by acting on every vertex label and keeping the weights:
`g • p = TauCeti.MilnorTotalSpace.relabel (g • ·) p`. This is the diagonal action on Milnor's
join `X * X * ⋯` (Milnor, *Construction of universal bundles, II*, §2).

## Main definitions and results

* `TauCeti.MilnorTotalSpace.instSMulLabel`: the action of `G` on `MilnorTotalSpace X` on the
  labels, for any `SMul G X`, and `instMulActionLabel`, a `MulAction` when `G` is a monoid
  acting on `X`.
* `TauCeti.MilnorTotalSpace.weight_smul_eq_weight`, `smul_mem_coordSet`,
  `label_smul_of_mem_coordSet`: the action keeps the weights and multiplies each label.
* `TauCeti.MilnorTotalSpace.isInvariantBlock_coordSet`: each coordinate set is invariant.
* `TauCeti.MilnorTotalSpace.smul_vertex_eq_vertex_smul`: each `vertex i : X → MilnorTotalSpace X` is
  equivariant.
* `TauCeti.MilnorTotalSpace.instContinuousSMulLabel`: the action is jointly continuous when
  that on `X` is.
* `TauCeti.MilnorTotalSpace.instIsCancelSMulLabel`: the action is free (cancellative) when that
  on `X` is.
* `TauCeti.MilnorTotalSpace.smul_basepoint`: `g` moves the basepoint to the vertex
  `vertex 0 (g • 1)`.
* `TauCeti.MilnorTotalSpace.instIsCentralScalarLabel`: the actions of `G` and of `Gᵐᵒᵖ` on the
  labels agree when they agree on `X`. For a commutative monoid `G` acting on itself, this
  compares Tau Ceti's right action `TauCeti.MilnorTotalSpace.instMulActionOp` with the left
  action of this file.

No commutativity is assumed. For `Gᵐᵒᵖ` acting on `G` by right multiplication, the `SMul` of
this file unfolds to Tau Ceti's `TauCeti.MilnorTotalSpace.instSMulOp`.

The proof of `instContinuousSMulLabel` follows that of Tau Ceti's
`TauCeti.MilnorTotalSpace.instContinuousSMul`, and the cancellation of the acting element in
`instIsCancelSMulLabel` that of `TauCeti.MilnorTotalSpace.instIsCancelSMulOp`, both with the
action of `G` on `X` in place of right multiplication in `G`. The rest of the API (`val_smul`,
`instMulActionLabel`, `smul_vertex_eq_vertex_smul`) follows Tau Ceti's lemmas for that right
action: `TauCeti.MilnorTotalSpace.instMulActionOp` and `op_smul_vertex`; `smul_basepoint` is the
analogue of `op_smul_basepoint`. `instIsCentralScalarLabel` follows Mathlib's
`Pi.isCentralScalar`.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §2.
-/

public section

noncomputable section

namespace TauCeti.MilnorTotalSpace

variable {G X Y : Type*}

/-- Relabelling along an injective map is injective. -/
theorem relabel_injective {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (relabel f : MilnorTotalSpace X → MilnorTotalSpace Y) := by
  intro p q h
  refine ext_val (Finsupp.mapDomain_injective
    (f := fun v : Σ _ : ℕ, X ↦ (⟨v.1, f v.2⟩ : Σ _ : ℕ, Y))
    (Function.injective_id.sigma_map (β₁ := fun _ : ℕ ↦ X) (β₂ := fun _ : ℕ ↦ Y)
      (f₂ := fun _ ↦ f) fun _ ↦ hf) ?_)
  rw [← val_relabel, ← val_relabel, h]

section SMul

variable [SMul G X]

/-- An action of `G` on `X` acts on `MilnorTotalSpace X` on the vertex labels:
`g • p = relabel (g • ·) p` keeps every weight of `p` and moves every label by `g`. -/
instance instSMulLabel : SMul G (MilnorTotalSpace X) := ⟨fun g p ↦ relabel (g • ·) p⟩

theorem smul_eq_relabel (g : G) (p : MilnorTotalSpace X) : g • p = relabel (g • ·) p := (rfl)

theorem val_smul (g : G) (p : MilnorTotalSpace X) :
    (g • p).val = Finsupp.mapDomain (fun v : Σ _ : ℕ, X ↦ (⟨v.1, g • v.2⟩ : Σ _ : ℕ, X)) p.val := by
  rw [smul_eq_relabel, val_relabel]

/-- The action on the labels keeps every weight. -/
@[simp] theorem weight_smul_eq_weight (g : G) (i : ℕ) (p : MilnorTotalSpace X) :
    weight i (g • p) = weight i p := by
  rw [smul_eq_relabel, weight_relabel]

/-- The action on the labels keeps each coordinate set: its preimage under `g • ·` is itself. -/
@[simp] theorem preimage_smul_coordSet (g : G) (i : ℕ) :
    (g • ·) ⁻¹' coordSet X i = coordSet X i := by
  ext p; simp [mem_coordSet_iff]

/-- The action on the labels maps each coordinate set into itself. -/
theorem smul_mem_coordSet (g : G) {i : ℕ} {p : MilnorTotalSpace X} (hp : p ∈ coordSet X i) :
    g • p ∈ coordSet X i := by
  rwa [← preimage_smul_coordSet g i] at hp

open scoped Pointwise in
/-- Each coordinate set is invariant under the action on the labels. -/
theorem isInvariantBlock_coordSet (i : ℕ) : MulAction.IsInvariantBlock G (coordSet X i) := by
  rintro g _ ⟨p, hp, rfl⟩
  exact smul_mem_coordSet g hp

/-- On the `i`-th coordinate set, the action moves the `i`-th label by `g`. -/
@[simp] theorem label_smul_of_mem_coordSet (g : G) {i : ℕ} {p : MilnorTotalSpace X}
    (hp : p ∈ coordSet X i) : label i (g • p) = g • label i p := by
  rw [smul_eq_relabel, label_relabel _ hp]

/-- Each vertex map `vertex i : X → MilnorTotalSpace X` is equivariant: `g` moves the vertex
`vertex i x` to the vertex of label `g • x`. -/
@[simp] theorem smul_vertex_eq_vertex_smul (g : G) (i : ℕ) (x : X) :
    g • vertex i x = vertex i (g • x) :=
  ext_val (by rw [val_smul, val_vertex, val_vertex, Finsupp.mapDomain_single])

/-- The action on the labels is jointly continuous when the action on `X` is. -/
instance instContinuousSMulLabel [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] :
    ContinuousSMul G (MilnorTotalSpace X) where
  continuous_smul := continuous_iff.mpr
    ⟨fun i ↦ by simp_rw [weight_smul_eq_weight]; exact (continuous_weight i).comp continuous_snd,
      fun i ↦ by
        have hdom : {x : G × MilnorTotalSpace X | 0 < weight i (x.1 • x.2)} =
            Set.univ ×ˢ coordSet X i := by ext ⟨g, p⟩; simp [mem_coordSet_iff]
        rw [hdom]
        exact (continuous_fst.continuousOn.smul ((continuousOn_label i).comp
          continuous_snd.continuousOn fun _ (hx : _ ∈ Set.univ ×ˢ coordSet X i) ↦ hx.2)).congr
          fun ⟨g, _⟩ ⟨_, hp⟩ ↦ label_smul_of_mem_coordSet g hp⟩

/-- The action on the labels is left cancellative when the action on `X` is. -/
instance instIsLeftCancelSMulLabel [IsLeftCancelSMul G X] :
    IsLeftCancelSMul G (MilnorTotalSpace X) where
  left_cancel' g p q h :=
    relabel_injective (fun x y ↦ IsLeftCancelSMul.left_cancel g x y) (by rwa [← smul_eq_relabel,
      ← smul_eq_relabel])

/-- The action on the labels is cancellative, that is free for a group action, when the action
on `X` is: a label of positive weight determines the acting element. -/
instance instIsCancelSMulLabel [IsCancelSMul G X] : IsCancelSMul G (MilnorTotalSpace X) where
  right_cancel' g h p hgh := by
    obtain ⟨i, hi⟩ := exists_weight_pos p
    rw [← mem_coordSet_iff] at hi
    have hl := congrArg (label i) hgh
    rw [label_smul_of_mem_coordSet g hi, label_smul_of_mem_coordSet h hi] at hl
    exact IsCancelSMul.right_cancel g h _ hl

/-- The action on the labels moves the basepoint to the vertex `vertex 0 (g • 1)`. -/
@[simp] theorem smul_basepoint [One X] (g : G) : g • basepoint X = vertex 0 (g • (1 : X)) :=
  ext_val (by rw [val_smul, val_basepoint, val_vertex, Finsupp.mapDomain_single])

/-- If the actions of `G` and of `Gᵐᵒᵖ` on `X` agree, so do their actions on the labels of
`MilnorTotalSpace X`. -/
instance instIsCentralScalarLabel [SMul Gᵐᵒᵖ X] [IsCentralScalar G X] :
    IsCentralScalar G (MilnorTotalSpace X) where
  op_smul_eq_smul g p := by simp_rw [smul_eq_relabel, op_smul_eq_smul]

end SMul

/-- A monoid action on `X` gives a monoid action on `MilnorTotalSpace X` on the labels. -/
instance instMulActionLabel [Monoid G] [MulAction G X] : MulAction G (MilnorTotalSpace X) where
  one_smul p := by
    rw [smul_eq_relabel]
    simp_rw [one_smul]
    exact relabel_id p
  mul_smul g h p := by
    simp_rw [smul_eq_relabel, relabel_comp]
    congr 1
    funext x
    exact mul_smul g h x

end TauCeti.MilnorTotalSpace

end
