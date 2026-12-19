/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Diamond
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractBridge

/-!
# Contracting a tail and a bridge apart from it, in either order

Let a marked nodal curve have a component `v₁` that is a tail, attached at a point that does not
lie on a second component `v₂`, which is a bridge. Contracting the tail leaves `v₂` a bridge, with
the same two nodes and no new mark, and contracting the bridge leaves `v₁` a tail, with the same
node and the same marks. This file shows that the two orders of contraction give isomorphic
curves: both delete the two components, move a mark of the tail to its attaching point, and glue
the two attaching points of the bridge to each other. The isomorphism is the identity on the
normalization, built with `TauCeti.NodalGluing.AuxiliaryIso.ofSubtypeNeSubtypeNe`. This is the
case of the diamond of two contraction steps in which the two contracted components are a tail
and a bridge that do not meet. The facts that a tail stays contractible after a bridge is
contracted are stated here also for a tail attached to the bridge, the case of
`DiamondTailBridgeAttached.lean`.

## Main results

* `TauCeti.NodalGluing.bridge_deleteComponent`: a bridge whose two nodes have no branch on `v₁`
  is still a bridge of the data with `v₁` deleted.
* `TauCeti.NodalGluing.tail_contractBridge_of_tail` and
  `TauCeti.NodalGluing.tail_contractBridge_of_attach`: a tail is still a tail of the data with a
  bridge contracted, whether its attaching point is off the bridge or on it.
* `TauCeti.NodalGluing.Marking.IsUnmarkedBridge.contractTail`: an unmarked bridge is still one
  after a tail not attached to it is contracted.
* `TauCeti.NodalGluing.Marking.IsContractibleTail.contractBridge`: a tail carrying at most one mark
  is still one after any unmarked bridge is contracted, attached to it or not.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_iso_contractTail_contractBridge_of_ne`:
  contracting such a tail and such a bridge in either order gives two contraction steps to
  isomorphic curves. The proof adapts Tau Ceti's
  `TauCeti.DualGraph.exists_iso_contractTail_contractBridge_of_ne`, in
  `DualGraph/Stabilization.lean`, from dual graphs to curves: the matching of components and of
  flag pairs follows the isomorphism of graphs built there.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], §2, for the stabilization of
  pointed curves, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public noncomputable section

open scoped ContDiff

universe u₁ u₂

namespace TauCeti.NodalGluing

/-! ### A tail and a bridge of gluing data -/

section Data

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v₁ v₂ : ι}
  {p₀ : Flag × Bool} {p : Fin 2 → Flag × Bool}

/-- **A bridge whose nodes avoid a component stays a bridge when the component is deleted.** If
`v₂ ≠ v₁` is a bridge of `d` with flag points `p 0` and `p 1`, and neither of its two nodes has a
branch on `v₁`, then `v₂` is a bridge of `d.deleteComponent v₁`, with the same flag points. -/
theorem bridge_deleteComponent (hbridge : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p 0 ∨ q = p 1)
    (hne : v₂ ≠ v₁) (h : ∀ k, d.fst (p k).1 ≠ v₁ ∧ d.snd (p k).1 ≠ v₁)
    (q : {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁} × Bool) :
    (flagPoint (d.deleteComponent v₁) q).1 = ⟨v₂, hne⟩ ↔
      q = (⟨(p 0).1, h 0⟩, (p 0).2) ∨ q = (⟨(p 1).1, h 1⟩, (p 1).2) := by
  rw [Subtype.ext_iff, coe_fst_flagPoint_deleteComponent, hbridge]
  obtain ⟨⟨f, hf⟩, b⟩ := q
  simp [Prod.ext_iff]

variable (htail : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₀)
  (hbridge : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)

variable (hatt : (flagPoint d (p₀.1, !p₀.2)).1 ≠ v₂)
include htail hbridge hp hatt

/-- When a tail is not attached to a bridge, no node of the bridge is the node of the tail. -/
theorem fst_ne_of_tail_of_bridge (k : Fin 2) : (p k).1 ≠ p₀.1 := by
  intro h
  have hk : (flagPoint d (p k)).1 = v₂ := (hbridge _).mpr (by fin_cases k <;> simp)
  by_cases hb : (p k).2 = p₀.2
  · rw [show p k = p₀ from Prod.ext h hb] at hk
    exact ne_of_tail_of_bridge htail hbridge hp (((htail p₀).mpr rfl).symm.trans hk)
  · refine hatt ?_
    rwa [show p k = (p₀.1, !p₀.2) from Prod.ext h (Bool.eq_not.mpr hb)] at hk

/-- When a tail is not attached to a bridge, no node of the bridge has a branch on the tail. -/
theorem bridge_node_fst_ne_and_snd_ne_tail (k : Fin 2) :
    d.fst (p k).1 ≠ v₁ ∧ d.snd (p k).1 ≠ v₁ :=
  (fst_ne_and_snd_ne_iff_of_tail htail _).mpr (fst_ne_of_tail_of_bridge htail hbridge hp hatt k)

/-- When a tail is not attached to a bridge, the node of the tail has no branch on the bridge. -/
theorem tail_node_fst_ne_and_snd_ne_bridge : d.fst p₀.1 ≠ v₂ ∧ d.snd p₀.1 ≠ v₂ :=
  (fst_ne_and_snd_ne_iff_of_bridge hbridge _).mpr
    ⟨(fst_ne_of_tail_of_bridge htail hbridge hp hatt 0).symm,
      (fst_ne_of_tail_of_bridge htail hbridge hp hatt 1).symm⟩

/-- When a tail is not attached to a bridge, the attaching points of the bridge are not on the
tail. -/
theorem coe_fst_bridgeAttachPoint_ne_of_tail (k : Fin 2) :
    ((bridgeAttachPoint d hbridge hp k).1 : ι) ≠ v₁ := by
  rw [coe_fst_bridgeAttachPoint]
  intro h
  have h₀ := (htail _).mp h
  have hk : (flagPoint d (p k)).1 = v₂ := (hbridge _).mpr (by fin_cases k <;> simp)
  refine hatt ?_
  rwa [show p k = (p₀.1, !p₀.2) by
    rw [← h₀, Bool.not_not]] at hk

/-- **A tail not attached to a bridge stays a tail when the bridge is contracted.** If `v₁` is a
tail of `d` with flag point `p₀`, attached at a point off the bridge `v₂`, then `v₁` is a tail of
`d.contractBridge hbridge hp`, whose flag point is `p₀` on the old node of the tail. -/
theorem tail_contractBridge_of_tail
    (q : Option {f : Flag // d.fst f ≠ v₂ ∧ d.snd f ≠ v₂} × Bool) :
    (flagPoint (d.contractBridge hbridge hp) q).1 =
        ⟨v₁, ne_of_tail_of_bridge htail hbridge hp⟩ ↔
      q = (some ⟨p₀.1, tail_node_fst_ne_and_snd_ne_bridge htail hbridge hp hatt⟩, p₀.2) := by
  obtain ⟨_ | ⟨f, hf⟩, b⟩ := q
  · simp only [reduceCtorEq, Prod.mk.injEq, false_and, iff_false]
    intro h
    replace h := congrArg Subtype.val h
    cases b
    · exact coe_fst_bridgeAttachPoint_ne_of_tail htail hbridge hp hatt 0 (by simpa using h)
    · exact coe_fst_bridgeAttachPoint_ne_of_tail htail hbridge hp hatt 1 (by simpa using h)
  · have hq : ((flagPoint (d.contractBridge hbridge hp) (some ⟨f, hf⟩, b)).1 : ι) =
        (flagPoint d (f, b)).1 := by
      exact congrArg Sigma.fst (sigmaMap_flagPoint_contractBridge_some hbridge hp ⟨f, hf⟩ b)
    rw [Subtype.ext_iff, hq, htail]
    simp [Prod.ext_iff]

end Data

/-! ### A tail attached to a bridge -/

section Attached

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v₁ v₂ : ι}
  {p₀ : Flag × Bool} {p : Fin 2 → Flag × Bool}

/-- **A tail attached to a bridge stays a tail when the bridge is contracted.** If `v₁` is a tail
of `d` with flag point `p₀`, attached to the bridge `v₂` at the node `k` of the bridge, then `v₁`
is a tail of `d.contractBridge hbridge hp`, whose flag point is the branch on `v₁` of the node that
replaces the bridge. -/
theorem tail_contractBridge_of_attach (htail : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₀)
    (hbridge : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)
    {k : Fin 2} (hk : p k = (p₀.1, !p₀.2))
    (q : Option {f : Flag // d.fst f ≠ v₂ ∧ d.snd f ≠ v₂} × Bool) :
    (flagPoint (d.contractBridge hbridge hp) q).1 =
        ⟨v₁, ne_of_tail_of_bridge htail hbridge hp⟩ ↔
      q = (none, finTwoEquiv k) := by
  obtain ⟨_ | ⟨f, hf⟩, b⟩ := q
  · obtain ⟨j, rfl⟩ := finTwoEquiv.surjective b
    rw [flagPoint_contractBridge_none,
      show (bif finTwoEquiv j then (1 : Fin 2) else 0) = j by fin_cases j <;> rfl,
      Subtype.ext_iff, coe_fst_bridgeAttachPoint, htail]
    simp only [Prod.mk.injEq, true_and, EmbeddingLike.apply_eq_iff_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hk]; simp⟩
    have hj : p j = p k := by rw [hk, ← h]; simp
    fin_cases j <;> fin_cases k <;> simp_all
  · have hq : f ≠ p₀.1 := by
      have h := (fst_ne_and_snd_ne_iff_of_bridge hbridge f).mp hf
      rw [← congrArg Prod.fst hk]
      fin_cases k
      exacts [h.1, h.2]
    have hv := congrArg Sigma.fst (sigmaMap_flagPoint_contractBridge_some hbridge hp ⟨f, hf⟩ b)
    simp only [Sigma.map] at hv
    rw [Subtype.ext_iff, hv, htail]
    simp [Prod.ext_iff, hq]

end Attached

/-! ### Marks -/

namespace Marking

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v₁ v₂ : ι} {L : Type*}
  {m : Marking d L} (hv₁ : m.IsContractibleTail v₁) (hv₂ : m.IsUnmarkedBridge v₂)

/-- **An unmarked bridge stays one when a tail not attached to it is contracted.** If `v₁` is a
tail carrying at most one mark, attached at a point off the unmarked bridge `v₂`, then `v₂` is
still an unmarked bridge after `v₁` is contracted: it keeps its two nodes, and the mark of the
tail moves to the attaching point of the tail, which is not on `v₂`. -/
theorem IsUnmarkedBridge.contractTail (hatt : (flagPoint d (hv₁.flag.1, !hv₁.flag.2)).1 ≠ v₂) :
    (m.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).IsUnmarkedBridge
      ⟨v₂, (ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one).symm⟩ where
  exists_flagPoint_fst_eq_iff :=
    have h := bridge_node_fst_ne_and_snd_ne_tail hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
      hv₂.fst_flags_zero_ne_fst_flags_one hatt
    ⟨fun k ↦ (⟨(hv₂.flags k).1, h k⟩, (hv₂.flags k).2),
      bridge_deleteComponent hv₂.flagPoint_fst_eq_iff _ h,
      fun h' ↦ hv₂.fst_flags_zero_ne_fst_flags_one (congrArg Subtype.val h')⟩
  point_fst_ne l h := by
    replace h := congrArg Subtype.val h
    by_cases hl : (m.point l).1 = v₁
    · rw [point_contractTail_of_fst_eq _ m _ hl] at h
      exact hatt (by simpa using h)
    · rw [point_contractTail_of_fst_ne _ m _ hl] at h
      exact hv₂.point_fst_ne l h

/-- **A tail stays a tail when an unmarked bridge is contracted.** If `v₁` is a tail carrying at
most one mark and `v₂` an unmarked bridge, then `v₁` is still a tail carrying at most one mark
after `v₂` is contracted, with the same marks. Its flag point is the one it had if it is not
attached to the bridge, and a branch of the node that replaces the bridge if it is. -/
theorem IsContractibleTail.contractBridge :
    (m.contractBridge hv₂.flagPoint_fst_eq_iff hv₂.fst_flags_zero_ne_fst_flags_one
        hv₂.point_fst_ne).IsContractibleTail
      ⟨v₁, ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one⟩ where
  exists_flagPoint_fst_eq_iff := by
    by_cases hatt : (flagPoint d (hv₁.flag.1, !hv₁.flag.2)).1 = v₂
    · obtain ⟨k, hk⟩ : ∃ k, hv₂.flags k = (hv₁.flag.1, !hv₁.flag.2) := by
        rcases (hv₂.flagPoint_fst_eq_iff _).mp hatt with h | h
        exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]
      exact ⟨_, tail_contractBridge_of_attach hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one hk⟩
    · exact ⟨_, tail_contractBridge_of_tail hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one hatt⟩
  subsingleton_marks := by
    rw [setOf_fst_point_contractBridge_eq hv₂]
    exact hv₁.subsingleton_marks

end Marking

/-! ### The diamond -/

namespace AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

/-- **A tail and a bridge apart from it can be contracted in either order.** Let `v₁` be a tail of
genus zero of `C` carrying at most one mark, and `v₂` a bridge of genus zero carrying no mark, and
let the tail be attached at a point off the bridge. Then the bridge is still contractible after
the tail is contracted, the tail is still contractible after the bridge is contracted, and the two
curves so obtained are isomorphic. -/
theorem exists_iso_contractTail_contractBridge_of_ne
    (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v₁ v₂ : C.ι}
    (hv₁ : C.marking.IsContractibleTail v₁) (hg₁ : surfaceGenus (C.X v₁) = 0)
    (hv₂ : C.marking.IsUnmarkedBridge v₂) (hg₂ : surfaceGenus (C.X v₂) = 0)
    (hatt : (flagPoint C.data (hv₁.flag.1, !hv₁.flag.2)).1 ≠ v₂) :
    ∃ D₁ D₂,
      ContractionStep (C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks) D₁ ∧
      ContractionStep (C.contractBridge hv₂.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one hv₂.point_fst_ne) D₂ ∧
      Nonempty (AuxiliaryIso I n D₁.marking D₂.marking) := by
  have htail := hv₁.flagPoint_fst_eq_iff
  have hbridge := hv₂.flagPoint_fst_eq_iff
  have hp := hv₂.fst_flags_zero_ne_fst_flags_one
  have hne := ne_of_tail_of_bridge htail hbridge hp
  have h₁ := bridge_node_fst_ne_and_snd_ne_tail htail hbridge hp hatt
  have hbridge' := bridge_deleteComponent hbridge hne.symm h₁
  have hp' : (⟨(hv₂.flags 0).1, h₁ 0⟩ : {f // C.data.fst f ≠ v₁ ∧ C.data.snd f ≠ v₁}) ≠
      ⟨(hv₂.flags 1).1, h₁ 1⟩ := fun h ↦ hp (congrArg Subtype.val h)
  have hm₂' := (hv₂.contractTail hv₁ hatt).point_fst_ne
  have hv₁' := hv₁.contractBridge hv₂
  have htail' := tail_contractBridge_of_tail htail hbridge hp hatt
  -- The step contracts the bridge at its chosen flag points; the arrow `e₁` compares it with the
  -- contraction at the flag points of `v₂` in `C`.
  obtain ⟨D₁, hD₁, ⟨e₁⟩⟩ := ContractionStep.exists_contractBridge_iso
    (C.contractTail htail hv₁.subsingleton_marks)
    (p := fun k ↦ (⟨(hv₂.flags k).1, h₁ k⟩, (hv₂.flags k).2)) hbridge' hp' hm₂' hg₂
  refine ⟨D₁, _, hD₁, .of_contractTail _ htail' hv₁'.subsingleton_marks hg₁,
    ⟨AuxiliaryIso.trans (AuxiliaryIso.symm e₁) ?_⟩⟩
  -- Both orders move a mark of the tail to its attaching point, and keep the other marks.
  have key (l : N ⊕ R) :
      Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
        (((C.contractTail htail hv₁.subsingleton_marks).contractBridge
          (p := fun k ↦ (⟨(hv₂.flags k).1, h₁ k⟩, (hv₂.flags k).2)) hbridge' hp'
            hm₂').marking.point l) :
            Σ j : {i // i ≠ v₁}, C.X j) =
        Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
          (((C.contractBridge hbridge hp hv₂.point_fst_ne).contractTail htail'
            hv₁'.subsingleton_marks).marking.point l) :
            Σ j : {i // i ≠ v₂}, C.X j) := by
    rw [contractBridge_marking, Marking.sigmaMap_point_contractBridge]
    by_cases hl : (C.marking.point l).1 = v₁
    · have hl' : ((C.marking.contractBridge hbridge hp hv₂.point_fst_ne).point l).1 =
          ⟨v₁, hne⟩ :=
        Subtype.ext (by rw [Marking.point_contractBridge]; exact hl)
      rw [contractTail_marking, Marking.point_contractTail_of_fst_eq _ _ _ hl,
        Marking.point_contractTail_of_fst_eq _ _ _ hl', sigmaMap_attachPoint, sigmaMap_attachPoint,
        sigmaMap_flagPoint_contractBridge_some]
    · have hl' : ((C.marking.contractBridge hbridge hp hv₂.point_fst_ne).point l).1 ≠
          ⟨v₁, hne⟩ :=
        fun h ↦ hl (by simpa [Marking.point_contractBridge] using congrArg Subtype.val h)
      rw [contractTail_marking, Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hl,
        Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hl',
        Marking.sigmaMap_point_contractBridge]
  -- Both curves have the components other than `v₁` and `v₂`, and the arrow is the identity on
  -- the normalization of `C`.
  refine AuxiliaryIso.ofSubtypeNeSubtypeNe hne ?_ ?_ (Equiv.refl R) (fun a ↦ key _)
    (fun j ↦ key _)
  · -- The flag pairs that survive both contractions, and the new node of either bridge
    -- contraction.
    exact
      { toFun := fun
          | none => ⟨none, (fst_ne_and_snd_ne_iff_of_tail htail' none).mpr (by simp)⟩
          | some f => ⟨some ⟨f.val.val, by simpa [Subtype.ext_iff] using f.property⟩,
              by simpa [Subtype.ext_iff] using f.val.property⟩
        invFun := fun
          | ⟨none, _⟩ => none
          | ⟨some f, h⟩ => some ⟨⟨f.val, by simpa [Subtype.ext_iff] using h⟩,
              by simpa [Subtype.ext_iff] using f.property⟩
        left_inv := by rintro (_ | _) <;> rfl
        right_inv := by rintro ⟨_ | _, _⟩ <;> rfl }
  · rintro ⟨q, b⟩
    refine ⟨b, ?_⟩
    rcases q with _ | ⟨⟨f, hf₁⟩, hf₂⟩
    · simp only [sigmaMap_flagPoint_deleteComponent]
      cases b <;> simp
    · simp

end AuxiliaryMarkedCurve

end TauCeti.NodalGluing

end
