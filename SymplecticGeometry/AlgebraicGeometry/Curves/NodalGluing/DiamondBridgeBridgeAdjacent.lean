/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractionStep
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.StableRange

/-!
# Contracting two adjacent bridges, in either order

Let `v₁ ≠ v₂` be two components of a nodal curve that are bridges, each carrying exactly two flag
points of two different nodes, and suppose that they share exactly one node: the node `j` of `v₁`
is the node `k` of `v₂`, and the other attaching point of `v₁` does not lie on `v₂`. Then the other
attaching point of `v₂` does not lie on `v₁` either, and `v₂` is still a bridge of the curve with
`v₁` contracted: one of its two flag points is now a branch of the new node `none`, the other is
that of its node `k.rev`. Contracting the two bridges in either order gives isomorphic curves:
both have the components other than `v₁` and `v₂`, the flag pairs that touch neither bridge, and
one new node joining the outer attaching points of the chain `v₁`, `v₂`. The isomorphism is the
identity of the normalization; it matches the two new nodes, possibly exchanging their branches.

This is the case of the diamond of two contraction steps
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep`) in which both steps contract bridges
of genus zero that are adjacent. In the stable range, two such bridges never share both of their
nodes (`TauCeti.NodalGluing.exists_fst_flagPoint_ne_of_bridge_of_bridge`), so they share exactly
one.

## Main results

* `TauCeti.NodalGluing.fst_flagPoint_rev_ne_of_bridge_of_bridge`: two bridges sharing one node
  share no other.
* `TauCeti.NodalGluing.fst_flagPoint_contractBridge_eq_iff_of_bridge_of_bridge`: a bridge adjacent
  to a contracted bridge is still a bridge, with the new node as one of its two nodes.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_contractionStep_contractBridge_iso_of_adjacent`:
  after contracting either of two bridges of genus zero carrying no mark and sharing exactly one
  node, the other one can be contracted, and the two results are isomorphic. The isomorphism is
  built with `TauCeti.NodalGluing.AuxiliaryIso.ofMatching`, from the identity of each remaining
  component and the identity permutation of the auxiliary labels.
* `AuxiliaryMarkedCurve.exists_contractionStep_contractBridge_iso_of_fst_flagPoint_eq`:
  the same for a connected curve in the stable range `2pₐ - 2 + n > 0`, where it is enough that
  the two bridges meet.

The argument follows the proof of Tau Ceti's private lemma
`TauCeti.DualGraph.exists_iso_contractBridge_contractBridge_of_eq` in
`DualGraph/Stabilization.lean`, which proves the same on dual graphs: both orders replace the
chain of the two bridges by one edge joining their outer neighbours, and in the stable range the
two bridges are joined by one edge only. Here the curves carry the components of the original
curve, so the isomorphism is built from the identity of each remaining component.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], §2, for the stabilization of pointed
  curves, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public noncomputable section

open scoped ContDiff

universe u u₁ u₂

namespace TauCeti.NodalGluing

/-! ### Two adjacent bridges of flag-pair data -/

section Data

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v₁ v₂ : ι}
  {p₁ p₂ : Fin 2 → Flag × Bool}


section Adjacent

variable (hbridge₁ : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1)
  (hbridge₂ : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hp₂ : (p₂ 0).1 ≠ (p₂ 1).1)
  {j k : Fin 2} (hjk : p₂ k = ((p₁ j).1, !(p₁ j).2))
  (hA : (flagPoint d ((p₁ j.rev).1, !(p₁ j.rev).2)).1 ≠ v₂)

include hbridge₁ hbridge₂ hp₂ hjk hA

/-- **Two bridges joined by one node.** If the node `j` of the bridge `v₁` is the node `k` of the
bridge `v₂`, and the other attaching point of `v₁` does not lie on `v₂`, then the other attaching
point of `v₂` does not lie on `v₁`. -/
theorem fst_flagPoint_rev_ne_of_bridge_of_bridge :
    (flagPoint d ((p₂ k.rev).1, !(p₂ k.rev).2)).1 ≠ v₁ := by
  have hrev : (flagPoint d (p₂ k.rev)).1 = v₂ := (hbridge₂ _).mpr (by fin_cases k <;> simp)
  intro h
  obtain ⟨j', hj'⟩ : ∃ j', ((p₂ k.rev).1, !(p₂ k.rev).2) = p₁ j' := by
    rcases (hbridge₁ _).mp h with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  obtain rfl | rfl : j' = j ∨ j' = j.rev := by fin_cases j <;> fin_cases j' <;> simp
  · -- The node `k.rev` of `v₂` would be its node `k`.
    have : (p₂ k.rev).1 = (p₂ k).1 := by
      rw [congrArg Prod.fst hj', congrArg Prod.fst hjk]
    fin_cases k
    exacts [hp₂ this.symm, hp₂ this]
  · refine hA ?_
    rw [← hj', Bool.not_not]
    exact hrev

/-- The node `k.rev` of the bridge `v₂`, which it does not share with the adjacent bridge `v₁`, has
no branch on `v₁`. -/
theorem fst_ne_and_snd_ne_rev_of_bridge_of_bridge (hne : v₁ ≠ v₂) :
    d.fst (p₂ k.rev).1 ≠ v₁ ∧ d.snd (p₂ k.rev).1 ≠ v₁ := by
  refine (fst_ne_and_snd_ne_iff_forall_flagPoint _).mpr fun b ↦ ?_
  obtain h | h := Bool.eq_or_eq_not b (p₂ k.rev).2
  · subst h
    rw [(hbridge₂ _).mpr (by fin_cases k <;> simp)]
    exact hne.symm
  · subst h
    exact fst_flagPoint_rev_ne_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA

/-- **A bridge adjacent to a contracted bridge is still a bridge.** If the bridges `v₁` and `v₂`
share exactly one node, the node `j` of `v₁` and `k` of `v₂`, then `v₂` is a bridge of the curve
with `v₁` contracted. Its two flag points are the branch of the new node `none` at the attaching
point `j` of `v₁`, and the flag point of its node `k.rev`, which survives the contraction. -/
theorem fst_flagPoint_contractBridge_eq_iff_of_bridge_of_bridge (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hne : v₁ ≠ v₂) (q : Option {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁} × Bool) :
    (flagPoint (d.contractBridge hbridge₁ hp₁) q).1 = ⟨v₂, hne.symm⟩ ↔
      q = (none, decide (j = 1)) ∨
        q = (some ⟨(p₂ k.rev).1,
          fst_ne_and_snd_ne_rev_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA hne⟩,
          (p₂ k.rev).2) := by
  have hon : (flagPoint d ((p₁ j).1, !(p₁ j).2)).1 = v₂ := by
    rw [← hjk]
    exact (hbridge₂ _).mpr (by fin_cases k <;> simp)
  obtain ⟨_ | f, b⟩ := q
  · fin_cases j <;> cases b <;>
      first
        | simpa [fstPoint_selfClutch_none, sndPoint_selfClutch_none, Subtype.ext_iff] using hon
        | simpa [fstPoint_selfClutch_none, sndPoint_selfClutch_none, Subtype.ext_iff] using hA
  · rw [flagPoint_selfClutch_some]
    have h := congrArg Sigma.fst (sigmaMap_flagPoint_deleteComponent (v := v₁) (f, b))
    simp only [Sigma.map, Prod.mk.injEq, Option.some.injEq, Subtype.ext_iff, reduceCtorEq,
      false_and, false_or] at h ⊢
    rw [h, ← Prod.mk.injEq, Prod.mk.eta, hbridge₂]
    -- The node `k` of `v₂` is the node `j` of `v₁`, which does not survive.
    have hf : f.val ≠ (p₂ k).1 := by
      rw [hjk]
      have := (fst_ne_and_snd_ne_iff_of_bridge hbridge₁ f.val).mp f.property
      fin_cases j
      exacts [this.1, this.2]
    fin_cases k
    · exact or_iff_right fun h ↦ hf (congrArg Prod.fst h)
    · exact or_iff_left fun h ↦ hf (congrArg Prod.fst h)

/-- The new node of the curve with the bridge `v₁` contracted has a branch on the adjacent bridge
`v₂`. -/
theorem not_fst_ne_and_snd_ne_contractBridge_none_of_bridge_of_bridge
    (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1) (hne : v₁ ≠ v₂) :
    ¬((d.contractBridge hbridge₁ hp₁).fst none ≠ ⟨v₂, hne.symm⟩ ∧
      (d.contractBridge hbridge₁ hp₁).snd none ≠ ⟨v₂, hne.symm⟩) := by
  rw [fst_ne_and_snd_ne_iff_forall_flagPoint, not_forall]
  exact ⟨decide (j = 1), not_not.mpr
    ((fst_flagPoint_contractBridge_eq_iff_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA hp₁ hne
      _).mpr (.inl rfl))⟩

/-- The two flag points of the bridge `v₂` in the curve with the adjacent bridge `v₁` contracted,
listed in the order of the nodes of `v₂`: the new node `none` replaces the shared node `k`. -/
private def adjacentBridgeFlagPoints (hne : v₁ ≠ v₂) (i : Fin 2) :
    Option {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁} × Bool :=
  if i = k then (none, decide (j = 1)) else
    (some ⟨(p₂ k.rev).1,
      fst_ne_and_snd_ne_rev_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA hne⟩,
      (p₂ k.rev).2)

/-- `fst_flagPoint_contractBridge_eq_iff_of_bridge_of_bridge`, with the two flag points listed by
`adjacentBridgeFlagPoints`. -/
private theorem fst_flagPoint_contractBridge_eq_iff_adjacentBridgeFlagPoints
    (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1) (hne : v₁ ≠ v₂)
    (q : Option {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁} × Bool) :
    (flagPoint (d.contractBridge hbridge₁ hp₁) q).1 = ⟨v₂, hne.symm⟩ ↔
      q = adjacentBridgeFlagPoints hbridge₁ hbridge₂ hp₂ hjk hA hne 0 ∨
        q = adjacentBridgeFlagPoints hbridge₁ hbridge₂ hp₂ hjk hA hne 1 := by
  rw [fst_flagPoint_contractBridge_eq_iff_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA hp₁ hne,
    adjacentBridgeFlagPoints, adjacentBridgeFlagPoints]
  rcases (by omega : k = 0 ∨ k = 1) with h | h
  · rw [ite_eq_left h.symm, ite_eq_right (by rw [h]; decide)]
  · rw [ite_eq_right (by rw [h]; decide), ite_eq_left h.symm, or_comm]

/-- The two flag points listed by `adjacentBridgeFlagPoints` lie on different flag pairs. -/
private theorem fst_adjacentBridgeFlagPoints_ne (hne : v₁ ≠ v₂) :
    (adjacentBridgeFlagPoints hbridge₁ hbridge₂ hp₂ hjk hA hne 0).1 ≠
      (adjacentBridgeFlagPoints hbridge₁ hbridge₂ hp₂ hjk hA hne 1).1 := by
  rw [adjacentBridgeFlagPoints, adjacentBridgeFlagPoints]
  rcases (by omega : k = 0 ∨ k = 1) with h | h
  · rw [ite_eq_left h.symm, ite_eq_right (by rw [h]; decide)]
    simp
  · rw [ite_eq_right (by rw [h]; decide), ite_eq_left h.symm]
    simp

/-- The flag pairs left after contracting two adjacent bridges, in one order and in the other: the
new node of the second contraction joins the outer attaching points of the two bridges in both
orders, and the flag pairs touching neither bridge are kept. No other flag pair is left, since
the new node of the first contraction has a branch on the second bridge. -/
private def contractBridgeContractBridgeFlagEquivOfAdjacent (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hne : v₁ ≠ v₂) :
    Option {f : Option {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁} //
        (d.contractBridge hbridge₁ hp₁).fst f ≠ ⟨v₂, hne.symm⟩ ∧
          (d.contractBridge hbridge₁ hp₁).snd f ≠ ⟨v₂, hne.symm⟩} ≃
      Option {f : Option {f : Flag // d.fst f ≠ v₂ ∧ d.snd f ≠ v₂} //
        (d.contractBridge hbridge₂ hp₂).fst f ≠ ⟨v₁, hne⟩ ∧
          (d.contractBridge hbridge₂ hp₂).snd f ≠ ⟨v₁, hne⟩} where
  toFun
    | none => none
    | some ⟨none, h⟩ =>
      (not_fst_ne_and_snd_ne_contractBridge_none_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA
        hp₁ hne h).elim
    | some ⟨some f, h⟩ => some ⟨some ⟨f.val, by simpa [Subtype.ext_iff] using h⟩,
        by simpa [Subtype.ext_iff] using f.property⟩
  invFun
    | none => none
    | some ⟨none, h⟩ =>
      (not_fst_ne_and_snd_ne_contractBridge_none_of_bridge_of_bridge hbridge₂ hbridge₁ hp₁
        (by rw [hjk, Bool.not_not])
        (fst_flagPoint_rev_ne_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA) hp₂ hne.symm
        h).elim
    | some ⟨some f, h⟩ => some ⟨some ⟨f.val, by simpa [Subtype.ext_iff] using h⟩,
        by simpa [Subtype.ext_iff] using f.property⟩
  left_inv := by
    rintro (_ | ⟨_ | _, h⟩)
    · rfl
    · exact (not_fst_ne_and_snd_ne_contractBridge_none_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂
        hjk hA hp₁ hne h).elim
    · rfl
  right_inv := by
    rintro (_ | ⟨_ | _, h⟩)
    · rfl
    · exact (not_fst_ne_and_snd_ne_contractBridge_none_of_bridge_of_bridge hbridge₂ hbridge₁ hp₁
        (by rw [hjk, Bool.not_not])
        (fst_flagPoint_rev_ne_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA) hp₂ hne.symm
        h).elim
    · rfl

@[simp]
private theorem contractBridgeContractBridgeFlagEquivOfAdjacent_none (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hne : v₁ ≠ v₂) :
    contractBridgeContractBridgeFlagEquivOfAdjacent hbridge₁ hbridge₂ hp₂ hjk hA hp₁ hne none =
      none :=
  rfl

@[simp]
private theorem contractBridgeContractBridgeFlagEquivOfAdjacent_some_some
    (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1) (hne : v₁ ≠ v₂) (f : {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁})
    (h) :
    contractBridgeContractBridgeFlagEquivOfAdjacent hbridge₁ hbridge₂ hp₂ hjk hA hp₁ hne
        (some ⟨some f, h⟩) =
      some ⟨some ⟨f.val, by simpa [Subtype.ext_iff] using h⟩,
        by simpa [Subtype.ext_iff] using f.property⟩ :=
  rfl

end Adjacent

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

end Data

/-! ### Two adjacent bridges of a bundled curve -/

namespace AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

/-- The identity of the components left after contracting two components, in the two orders,
does not move the underlying points of the normalization of `C`. -/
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

/-- The case of `exists_contractionStep_contractBridge_iso_of_adjacent` with the shared node
named: it is the node `j` of `v₁` and `k` of `v₂`. -/
private theorem exists_contractionStep_contractBridge_iso_of_eq
    (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R)
    {v₁ v₂ : C.ι} {p₁ p₂ : Fin 2 → C.Flag × Bool} (hne : v₁ ≠ v₂)
    (hbridge₁ : ∀ q, (flagPoint C.data q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1) (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hm₁ : ∀ l, (C.marking.point l).1 ≠ v₁) (hg₁ : surfaceGenus (C.X v₁) = 0)
    (hbridge₂ : ∀ q, (flagPoint C.data q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hp₂ : (p₂ 0).1 ≠ (p₂ 1).1)
    (hm₂ : ∀ l, (C.marking.point l).1 ≠ v₂) (hg₂ : surfaceGenus (C.X v₂) = 0)
    {j k : Fin 2} (hjk : p₂ k = ((p₁ j).1, !(p₁ j).2))
    (hA : (flagPoint C.data ((p₁ j.rev).1, !(p₁ j.rev).2)).1 ≠ v₂) :
    ∃ D₁ D₂, ContractionStep (C.contractBridge hbridge₁ hp₁ hm₁) D₁ ∧
      ContractionStep (C.contractBridge hbridge₂ hp₂ hm₂) D₂ ∧
      Nonempty (AuxiliaryIso I n D₁.marking D₂.marking) := by
  have hjk' : p₁ j = ((p₂ k).1, !(p₂ k).2) := by rw [hjk, Bool.not_not]
  have hB := fst_flagPoint_rev_ne_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA
  have hb₂ := fst_flagPoint_contractBridge_eq_iff_of_bridge_of_bridge hbridge₁ hbridge₂ hp₂ hjk hA
    hp₁ hne
  have hb₁ := fst_flagPoint_contractBridge_eq_iff_of_bridge_of_bridge hbridge₂ hbridge₁ hp₁ hjk'
    hB hp₂ hne.symm
  have hinj : Function.Injective fun x : Σ i : {i : {i // i ≠ v₂} // i ≠ ⟨v₁, hne⟩}, C.X i.val.val ↦
      Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id) x) :=
    (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id).comp
      (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id)
  refine ⟨_, _,
    .bridge _ (p := adjacentBridgeFlagPoints hbridge₁ hbridge₂ hp₂ hjk hA hne)
      (fst_flagPoint_contractBridge_eq_iff_adjacentBridgeFlagPoints hbridge₁ hbridge₂ hp₂ hjk hA
        hp₁ hne)
      (fst_adjacentBridgeFlagPoints_ne hbridge₁ hbridge₂ hp₂ hjk hA hne)
      (fun l h ↦ hm₂ l (by simpa [Marking.point_contractBridge, Subtype.ext_iff] using h)) hg₂,
    .bridge _ (p := adjacentBridgeFlagPoints hbridge₂ hbridge₁ hp₁ hjk' hB hne.symm)
      (fst_flagPoint_contractBridge_eq_iff_adjacentBridgeFlagPoints hbridge₂ hbridge₁ hp₁ hjk' hB
        hp₂ hne.symm)
      (fst_adjacentBridgeFlagPoints_ne hbridge₂ hbridge₁ hp₁ hjk' hB hne.symm)
      (fun l h ↦ hm₁ l (by simpa [Marking.point_contractBridge, Subtype.ext_iff] using h)) hg₁,
    ⟨AuxiliaryIso.ofMatching
      (subtypeNeSubtypeNeEquiv hne)
      (fun i ↦ Diffeomorph.refl I (C.X i.val.val) n)
      (contractBridgeContractBridgeFlagEquivOfAdjacent hbridge₁ hbridge₂ hp₂ hjk hA hp₁ hne)
      ?_ (Equiv.refl R) ?_ ?_⟩⟩
  -- Each condition is checked on the images of the points in the normalization of `C`, on which
  -- the arrow is the identity.
  on_goal 1 => rintro ⟨_ | ⟨_ | f, hf⟩, b⟩
  on_goal 2 => exact (not_fst_ne_and_snd_ne_contractBridge_none_of_bridge_of_bridge hbridge₁
    hbridge₂ hp₂ hjk hA hp₁ hne hf).elim
  on_goal 2 => refine ⟨b, ?_⟩
  on_goal 1 =>
    -- The new node joins the outer attaching points of the two bridges in both curves; which of
    -- its branches is which depends on the positions `j` and `k` of the shared node.
    rw [Bool.exists_bool]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals cases b
  all_goals
    try intro l
    simp only [← hinj.eq_iff, sigmaMap_sigmaMap_sigmaCongr_subtypeNeSubtypeNeEquiv]
    simp [flagPoint_selfClutch_some, sigmaMap_flagPoint_deleteComponent, adjacentBridgeFlagPoints,
      Marking.sigmaMap_point_contractBridge]

/-- **Two adjacent bridges can be contracted in either order.** Let `v₁ ≠ v₂` be bridges of genus
zero of `C`, carrying no mark, such that one attaching point of `v₁` lies on `v₂` and the other
does not: the two bridges share exactly one node. After contracting either of them, a contraction
step contracts the other one, and the two curves obtained are isomorphic. -/
theorem exists_contractionStep_contractBridge_iso_of_adjacent
    (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R)
    {v₁ v₂ : C.ι} {p₁ p₂ : Fin 2 → C.Flag × Bool} (hne : v₁ ≠ v₂)
    (hbridge₁ : ∀ q, (flagPoint C.data q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1) (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hm₁ : ∀ l, (C.marking.point l).1 ≠ v₁) (hg₁ : surfaceGenus (C.X v₁) = 0)
    (hbridge₂ : ∀ q, (flagPoint C.data q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hp₂ : (p₂ 0).1 ≠ (p₂ 1).1)
    (hm₂ : ∀ l, (C.marking.point l).1 ≠ v₂) (hg₂ : surfaceGenus (C.X v₂) = 0)
    (hadj : ∃ j, (flagPoint C.data ((p₁ j).1, !(p₁ j).2)).1 = v₂)
    (hnb : ∃ j, (flagPoint C.data ((p₁ j).1, !(p₁ j).2)).1 ≠ v₂) :
    ∃ D₁ D₂, ContractionStep (C.contractBridge hbridge₁ hp₁ hm₁) D₁ ∧
      ContractionStep (C.contractBridge hbridge₂ hp₂ hm₂) D₂ ∧
      Nonempty (AuxiliaryIso I n D₁.marking D₂.marking) := by
  obtain ⟨j, hj⟩ := hadj
  obtain ⟨j', hj'⟩ := hnb
  -- The attaching point off `v₂` is the other one.
  obtain rfl : j' = j.rev := by
    fin_cases j <;> fin_cases j'
    exacts [(hj' hj).elim, rfl, rfl, (hj' hj).elim]
  obtain ⟨k, hk⟩ : ∃ k, p₂ k = ((p₁ j).1, !(p₁ j).2) := by
    rcases (hbridge₂ _).mp hj with h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]
  exact C.exists_contractionStep_contractBridge_iso_of_eq hne hbridge₁ hp₁ hm₁ hg₁ hbridge₂ hp₂
    hm₂ hg₂ hk hj'

/-- **Two adjacent bridges can be contracted in either order, in the stable range.** Let `C` be a
connected curve with finitely many components and nodes, whose dual graph, with the genera of the
components, is in the stable range `2pₐ - 2 + n > 0`. Let `v₁ ≠ v₂` be bridges of genus zero of
`C`, carrying no mark, such that an attaching point of `v₁` lies on `v₂`. After contracting either
of them, a contraction step contracts the other one, and the two curves obtained are isomorphic. -/
theorem exists_contractionStep_contractBridge_iso_of_fst_flagPoint_eq
    (C : AuxiliaryMarkedCurve.{u, u, 0} I n N R) [∀ i, ConnectedSpace (C.X i)]
    [ConnectedSpace (GluedCurve C.data)] [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag]
    [DecidableEq C.Flag] [Fintype (N ⊕ R)]
    (hrange : 0 < 2 * ((dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus : ℤ) -
      2 + Fintype.card (N ⊕ R))
    {v₁ v₂ : C.ι} {p₁ p₂ : Fin 2 → C.Flag × Bool} (hne : v₁ ≠ v₂)
    (hbridge₁ : ∀ q, (flagPoint C.data q).1 = v₁ ↔ q = p₁ 0 ∨ q = p₁ 1) (hp₁ : (p₁ 0).1 ≠ (p₁ 1).1)
    (hm₁ : ∀ l, (C.marking.point l).1 ≠ v₁) (hg₁ : surfaceGenus (C.X v₁) = 0)
    (hbridge₂ : ∀ q, (flagPoint C.data q).1 = v₂ ↔ q = p₂ 0 ∨ q = p₂ 1) (hp₂ : (p₂ 0).1 ≠ (p₂ 1).1)
    (hm₂ : ∀ l, (C.marking.point l).1 ≠ v₂) (hg₂ : surfaceGenus (C.X v₂) = 0)
    {j : Fin 2} (hj : (flagPoint C.data ((p₁ j).1, !(p₁ j).2)).1 = v₂) :
    ∃ D₁ D₂, ContractionStep (C.contractBridge hbridge₁ hp₁ hm₁) D₁ ∧
      ContractionStep (C.contractBridge hbridge₂ hp₂ hm₂) D₂ ∧
      Nonempty (AuxiliaryIso I n D₁.marking D₂.marking) :=
  C.exists_contractionStep_contractBridge_iso_of_adjacent hne hbridge₁ hp₁ hm₁ hg₁ hbridge₂ hp₂
    hm₂ hg₂ ⟨j, hj⟩ (exists_fst_flagPoint_ne_of_bridge_of_bridge _ C.marking hrange hne hbridge₁
      hp₁ hm₁ hg₁ hbridge₂ hp₂ hm₂ hg₂)

end AuxiliaryMarkedCurve

end TauCeti.NodalGluing

end
