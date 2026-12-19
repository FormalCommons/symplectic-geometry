/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractionStep
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching

/-!
# Contracting two bridges that are not adjacent, in either order

Let `v₁ ≠ v₂` be two components of a nodal curve that are bridges, each carrying exactly two flag
points of two different nodes, and suppose that no node of `v₁` has its other branch on `v₂`. Then
no node of `v₂` has its other branch on `v₁` either, `v₂` is still a bridge of the curve with `v₁`
contracted, and `v₁` one of the curve with `v₂` contracted. Contracting the two bridges in either
order gives isomorphic curves: both have the components other than `v₁` and `v₂`, the flag pairs
that touch neither bridge, and one new node for each bridge, joining its two attaching points. The
isomorphism is the identity of the normalization. It exchanges the two new nodes: the node that
replaces `v₁` is the flag pair `none` when `v₁` is contracted last and `some none` when it is
contracted first.

This is the case of the diamond of two contraction steps
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep`) in which both steps contract bridges
of genus zero that are not adjacent: each step can be followed by a step contracting the other
bridge, and the two results are isomorphic.

## Main results

* `TauCeti.NodalGluing.fst_flagPoint_ne_of_bridge_of_forall_ne`: non-adjacency of two bridges is
  symmetric.
* `TauCeti.NodalGluing.fst_flagPoint_contractBridge_eq_iff_of_bridge`: a bridge not adjacent to
  a contracted bridge is still a bridge, with the same two flag points.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_contractionStep_contractBridge_iso`: after
  contracting either of two non-adjacent bridges of genus zero carrying no mark, the other one can
  be contracted, and the two results are isomorphic. The isomorphism is built with
  `TauCeti.NodalGluing.AuxiliaryIso.ofMatching`, from the identity of each remaining component and
  the identity permutation of the auxiliary labels.

The argument follows the proof of Tau Ceti's private lemma
`TauCeti.DualGraph.exists_iso_contractBridge_contractBridge_of_forall_ne` in
`DualGraph/Stabilization.lean`, which proves the same on dual graphs: the second bridge keeps its
valence and has no loop after the first contraction, and the isomorphism of the two contracted
graphs exchanges the flag pairs `none` and `some none`. Here the curves carry the components of
the original curve, so the isomorphism is built from the identity of each remaining component.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], for the contraction of tails and
  bridges, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public noncomputable section

open scoped ContDiff

universe u₁ u₂

namespace TauCeti.NodalGluing

/-! ### Two bridges of flag-pair data -/

section Data

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v₁ v₂ : ι}
  {p₁ p₂ : Fin 2 → Flag × Bool}

/-- **Non-adjacency of bridges is symmetric.** If no node of the bridge `v₁` has its other branch
on the bridge `v₂`, then no node of `v₂` has its other branch on `v₁`. -/
theorem fst_flagPoint_ne_of_bridge_of_forall_ne
    (hbridge₁ : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1)
    (hbridge₂ : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1)
    (hnb₁ : ∀ k, (flagPoint d ((p₁ k).1, !(p₁ k).2)).1 ≠ v₂) (k : Fin 2) :
    (flagPoint d ((p₂ k).1, !(p₂ k).2)).1 ≠ v₁ := by
  have h₂ : (flagPoint d (p₂ k)).1 = v₂ := (hbridge₂ _).mpr (by fin_cases k <;> simp)
  intro h
  -- The other branch of the node `k` of `v₂` is a flag point `p₁ j` of `v₁`, whose other branch is
  -- then the flag point `p₂ k` of `v₂`.
  obtain ⟨j, hj⟩ : ∃ j, ((p₂ k).1, !(p₂ k).2) = p₁ j := by
    rcases (hbridge₁ _).mp h with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  refine hnb₁ j ?_
  rw [← hj, Bool.not_not]
  exact h₂

/-- A node `k` of the bridge `v₂ ≠ v₁` whose other branch is off `v₁` has no branch on `v₁`. -/
theorem fst_ne_and_snd_ne_of_bridge_of_flagPoint_ne
    (hbridge₂ : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hne : v₁ ≠ v₂) (k : Fin 2)
    (hk : (flagPoint d ((p₂ k).1, !(p₂ k).2)).1 ≠ v₁) :
    d.fst (p₂ k).1 ≠ v₁ ∧ d.snd (p₂ k).1 ≠ v₁ := by
  refine (fst_ne_and_snd_ne_iff_forall_flagPoint _).mpr fun b ↦ ?_
  obtain h | h := (Bool.eq_or_eq_not b (p₂ k).2)
  · subst h
    rw [(hbridge₂ _).mpr (by fin_cases k <;> simp)]
    exact hne.symm
  · subst h
    exact hk

/-- The nodes of a bridge `v₂` that is not adjacent to the bridge `v₁` have no branch on `v₁`. -/
theorem fst_ne_and_snd_ne_of_bridge_of_forall_ne
    (hbridge₁ : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1)
    (hbridge₂ : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hne : v₁ ≠ v₂)
    (hnb₁ : ∀ k, (flagPoint d ((p₁ k).1, !(p₁ k).2)).1 ≠ v₂) (k : Fin 2) :
    d.fst (p₂ k).1 ≠ v₁ ∧ d.snd (p₂ k).1 ≠ v₁ :=
  fst_ne_and_snd_ne_of_bridge_of_flagPoint_ne hbridge₂ hne k
    (fst_flagPoint_ne_of_bridge_of_forall_ne hbridge₁ hbridge₂ hnb₁ k)

/-- The new node `none` of the curve with a bridge contracted has the two attaching points of the
bridge as its flag points. -/
@[simp]
theorem flagPoint_contractBridge_none
    {v : ι} {p : Fin 2 → Flag × Bool} (hbridge : ∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1)
    (hp : (p 0).1 ≠ (p 1).1) (b : Bool) :
    flagPoint (d.contractBridge hbridge hp) (none, b) =
      bridgeAttachPoint d hbridge hp (bif b then 1 else 0) := by
  cases b <;> simp [fstPoint_selfClutch_none, sndPoint_selfClutch_none]

/-- **A bridge not adjacent to a contracted bridge is still a bridge.** If no node of the bridge
`v₁` has its other branch on the bridge `v₂`, then `v₂` is a bridge of the curve with `v₁`
contracted, whose two flag points are those of `v₂`, on flag pairs that survive the
contraction. -/
theorem fst_flagPoint_contractBridge_eq_iff_of_bridge
    (hbridge₁ : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1) (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hbridge₂ : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hne : v₁ ≠ v₂)
    (hnb₁ : ∀ k, (flagPoint d ((p₁ k).1, !(p₁ k).2)).1 ≠ v₂)
    (q : Option {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁} × Bool) :
    (flagPoint (d.contractBridge hbridge₁ hp₁) q).1 = ⟨v₂, hne.symm⟩ ↔
      q = (some ⟨(p₂ 0).1, fst_ne_and_snd_ne_of_bridge_of_forall_ne hbridge₁ hbridge₂ hne hnb₁ 0⟩,
          (p₂ 0).2) ∨
        q = (some ⟨(p₂ 1).1, fst_ne_and_snd_ne_of_bridge_of_forall_ne hbridge₁ hbridge₂ hne hnb₁ 1⟩,
          (p₂ 1).2) := by
  obtain ⟨_ | f, b⟩ := q
  · -- The new node joins the attaching points of `v₁`, which do not lie on `v₂`.
    simp only [flagPoint_contractBridge_none, reduceCtorEq, Prod.mk.injEq, false_and, or_self,
      iff_false]
    intro h
    exact hnb₁ _ (by simpa [Subtype.ext_iff] using h)
  · rw [flagPoint_selfClutch_some]
    have h := congrArg Sigma.fst (sigmaMap_flagPoint_deleteComponent (v := v₁) (f, b))
    simp only [Sigma.map, Prod.mk.injEq, Option.some.injEq, Subtype.ext_iff] at h ⊢
    rw [h, ← Prod.mk.injEq, ← Prod.mk.injEq, ← hbridge₂]

/-- The new node of the curve with the bridge `v₁` contracted has no branch on a component `v₂`
that carries no other branch of a node of `v₁`. -/
theorem fst_ne_and_snd_ne_contractBridge_none
    (hbridge₁ : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1) (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hne : v₁ ≠ v₂) (hnb₁ : ∀ k, (flagPoint d ((p₁ k).1, !(p₁ k).2)).1 ≠ v₂) :
    (d.contractBridge hbridge₁ hp₁).fst none ≠ ⟨v₂, hne.symm⟩ ∧
      (d.contractBridge hbridge₁ hp₁).snd none ≠ ⟨v₂, hne.symm⟩ := by
  refine (fst_ne_and_snd_ne_iff_forall_flagPoint _).mpr fun b h ↦ hnb₁ (bif b then 1 else 0) ?_
  simpa [Subtype.ext_iff] using h

/-- The components left after deleting two components, in one order and in the other. This is
Tau Ceti's `Equiv.subtypeSubtypeComm`, written out so that the underlying component of the image
of `i` is `i.val.val` by definition, which the identity diffeomorphisms of the components need. -/
private def subtypeNeSubtypeNeEquiv (hne : v₁ ≠ v₂) :
    {i : {i // i ≠ v₁} // i ≠ ⟨v₂, hne.symm⟩} ≃ {i : {i // i ≠ v₂} // i ≠ ⟨v₁, hne⟩} where
  toFun i := ⟨⟨i.val.val, fun h ↦ i.property (Subtype.ext h)⟩,
    fun h ↦ i.val.property (congrArg Subtype.val h)⟩
  invFun i := ⟨⟨i.val.val, fun h ↦ i.property (Subtype.ext h)⟩,
    fun h ↦ i.val.property (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The flag pairs left after contracting two bridges that are not adjacent, in one order and in
the other: the new node of each contraction is the older new node in the other order, and the
flag pairs touching neither bridge are kept. -/
private def contractBridgeContractBridgeFlagEquiv
    (hbridge₁ : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1) (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hbridge₂ : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hp₂ : (p₂ 0).1 ≠ (p₂ 1).1)
    (hne : v₁ ≠ v₂) (hnb₁ : ∀ k, (flagPoint d ((p₁ k).1, !(p₁ k).2)).1 ≠ v₂) :
    Option {f : Option {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁} //
        (d.contractBridge hbridge₁ hp₁).fst f ≠ ⟨v₂, hne.symm⟩ ∧
          (d.contractBridge hbridge₁ hp₁).snd f ≠ ⟨v₂, hne.symm⟩} ≃
      Option {f : Option {f : Flag // d.fst f ≠ v₂ ∧ d.snd f ≠ v₂} //
        (d.contractBridge hbridge₂ hp₂).fst f ≠ ⟨v₁, hne⟩ ∧
          (d.contractBridge hbridge₂ hp₂).snd f ≠ ⟨v₁, hne⟩} where
  toFun
    | none => some ⟨none, fst_ne_and_snd_ne_contractBridge_none hbridge₂ hp₂ hne.symm
        (fst_flagPoint_ne_of_bridge_of_forall_ne hbridge₁ hbridge₂ hnb₁)⟩
    | some ⟨none, _⟩ => none
    | some ⟨some f, h⟩ => some ⟨some ⟨f.val, by simpa [Subtype.ext_iff] using h⟩,
        by simpa [Subtype.ext_iff] using f.property⟩
  invFun
    | none => some ⟨none, fst_ne_and_snd_ne_contractBridge_none hbridge₁ hp₁ hne hnb₁⟩
    | some ⟨none, _⟩ => none
    | some ⟨some f, h⟩ => some ⟨some ⟨f.val, by simpa [Subtype.ext_iff] using h⟩,
        by simpa [Subtype.ext_iff] using f.property⟩
  left_inv := by rintro (_ | ⟨_ | _, _⟩) <;> rfl
  right_inv := by rintro (_ | ⟨_ | _, _⟩) <;> rfl

section FlagEquiv

variable (hbridge₁ : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1)
  (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1) (hbridge₂ : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1)
  (hp₂ : (p₂ 0).1 ≠ (p₂ 1).1) (hne : v₁ ≠ v₂)
  (hnb₁ : ∀ k, (flagPoint d ((p₁ k).1, !(p₁ k).2)).1 ≠ v₂)

@[simp]
private theorem contractBridgeContractBridgeFlagEquiv_none :
    contractBridgeContractBridgeFlagEquiv hbridge₁ hp₁ hbridge₂ hp₂ hne hnb₁ none =
      some ⟨none, fst_ne_and_snd_ne_contractBridge_none hbridge₂ hp₂ hne.symm
        (fst_flagPoint_ne_of_bridge_of_forall_ne hbridge₁ hbridge₂ hnb₁)⟩ :=
  rfl

@[simp]
private theorem contractBridgeContractBridgeFlagEquiv_some_none (h) :
    contractBridgeContractBridgeFlagEquiv hbridge₁ hp₁ hbridge₂ hp₂ hne hnb₁ (some ⟨none, h⟩) =
      none :=
  rfl

@[simp]
private theorem contractBridgeContractBridgeFlagEquiv_some_some
    (f : {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁}) (h) :
    contractBridgeContractBridgeFlagEquiv hbridge₁ hp₁ hbridge₂ hp₂ hne hnb₁ (some ⟨some f, h⟩) =
      some ⟨some ⟨f.val, by simpa [Subtype.ext_iff] using h⟩,
        by simpa [Subtype.ext_iff] using f.property⟩ :=
  rfl

end FlagEquiv

end Data

/-! ### Two bridges of a bundled curve -/

namespace AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

/-- The identity of the components left after contracting two bridges, in the two orders, does not
move the underlying points of the normalization of `C`. -/
private theorem sigmaMap_sigmaMap_sigmaCongr_subtypeNeSubtypeNeEquiv
    (C : AuxiliaryMarkedCurve I n N R) {v₁ v₂ : C.ι} (hne : v₁ ≠ v₂)
    (x : Σ i : {i : {i // i ≠ v₁} // i ≠ ⟨v₂, hne.symm⟩}, C.X i.val.val) :
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
        (Diffeomorph.sigmaCongr (subtypeNeSubtypeNeEquiv hne)
          (fun i ↦ Diffeomorph.refl I (C.X i.val.val) n) x)) =
      Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id) x) := by
  -- `Diffeomorph.sigmaCongr_apply` cannot be rewritten under `Sigma.map`, whose type depends on
  -- the indices; both sides are `⟨x.1.1.1, x.2⟩` once it is applied.
  exact (congrArg
    (fun z ↦ Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id) z))
    (Diffeomorph.sigmaCongr_apply _ _ x)).trans rfl

/-- **Two bridges that are not adjacent can be contracted in either order.** Let `v₁ ≠ v₂` be
bridges of genus zero of `C`, carrying no mark, such that no node of `v₁` has its other branch on
`v₂`. After contracting either of them, a contraction step contracts the other one, and the two
curves obtained are isomorphic. -/
theorem exists_contractionStep_contractBridge_iso (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R)
    {v₁ v₂ : C.ι} {p₁ p₂ : Fin 2 → C.Flag × Bool} (hne : v₁ ≠ v₂)
    (hbridge₁ : ∀ q, (flagPoint C.data q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1) (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hm₁ : ∀ l, (C.marking.point l).1 ≠ v₁) (hg₁ : surfaceGenus (C.X v₁) = 0)
    (hbridge₂ : ∀ q, (flagPoint C.data q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hp₂ : (p₂ 0).1 ≠ (p₂ 1).1)
    (hm₂ : ∀ l, (C.marking.point l).1 ≠ v₂) (hg₂ : surfaceGenus (C.X v₂) = 0)
    (hnb₁ : ∀ k, (flagPoint C.data ((p₁ k).1, !(p₁ k).2)).1 ≠ v₂) :
    ∃ D₁ D₂, ContractionStep (C.contractBridge hbridge₁ hp₁ hm₁) D₁ ∧
      ContractionStep (C.contractBridge hbridge₂ hp₂ hm₂) D₂ ∧
      Nonempty (AuxiliaryIso I n D₁.marking D₂.marking) := by
  have hnb₂ := fst_flagPoint_ne_of_bridge_of_forall_ne hbridge₁ hbridge₂ hnb₁
  have hb₂ := fst_flagPoint_contractBridge_eq_iff_of_bridge hbridge₁ hp₁ hbridge₂ hne hnb₁
  have hb₁ := fst_flagPoint_contractBridge_eq_iff_of_bridge hbridge₂ hp₂ hbridge₁ hne.symm hnb₂
  refine ⟨_, _,
    .bridge _ (p := fun k ↦ (some ⟨(p₂ k).1,
      fst_ne_and_snd_ne_of_bridge_of_forall_ne hbridge₁ hbridge₂ hne hnb₁ k⟩, (p₂ k).2)) hb₂
      (by simpa [Subtype.ext_iff] using hp₂)
      (fun l h ↦ hm₂ l (by simpa [Marking.point_contractBridge, Subtype.ext_iff] using h)) hg₂,
    .bridge _ (p := fun k ↦ (some ⟨(p₁ k).1,
      fst_ne_and_snd_ne_of_bridge_of_forall_ne hbridge₂ hbridge₁ hne.symm hnb₂ k⟩, (p₁ k).2)) hb₁
      (by simpa [Subtype.ext_iff] using hp₁)
      (fun l h ↦ hm₁ l (by simpa [Marking.point_contractBridge, Subtype.ext_iff] using h)) hg₁,
    ⟨AuxiliaryIso.ofMatching
      (subtypeNeSubtypeNeEquiv hne)
      (fun i ↦ Diffeomorph.refl I (C.X i.val.val) n)
      (contractBridgeContractBridgeFlagEquiv hbridge₁ hp₁ hbridge₂ hp₂ hne hnb₁)
      ?_ (Equiv.refl R) ?_ ?_⟩⟩
  -- Each condition is checked on the images of the points in the normalization of `C`, on which
  -- the arrow is the identity. Every flag pair keeps its branches in order.
  on_goal 1 => rintro ⟨_ | ⟨_ | f, hf⟩, b⟩ <;> refine ⟨b, ?_⟩
  all_goals
    try intro l
    refine (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id).comp
      (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id) ?_
    rw [Function.comp_apply, Function.comp_apply,
      sigmaMap_sigmaMap_sigmaCongr_subtypeNeSubtypeNeEquiv]
    simp only [flagPoint_selfClutch_some, sigmaMap_flagPoint_deleteComponent,
      flagPoint_contractBridge_none,
      sigmaMap_bridgeAttachPoint, contractBridgeContractBridgeFlagEquiv_none,
      contractBridgeContractBridgeFlagEquiv_some_none,
      contractBridgeContractBridgeFlagEquiv_some_some, Marking.sigmaMap_point_contractBridge,
      Equiv.refl_apply]

end AuxiliaryMarkedCurve

end TauCeti.NodalGluing

end
