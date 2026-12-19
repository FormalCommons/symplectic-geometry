/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractionStep
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching

/-!
# Contracting a tail and a bridge apart from it, in either order

Let a marked nodal curve have a component `v₁` that is a tail, attached at a point that does not
lie on a second component `v₂`, which is a bridge. Contracting the tail leaves `v₂` a bridge, with
the same two nodes and no new mark, and contracting the bridge leaves `v₁` a tail, with the same
node and the same marks. This file shows that the two orders of contraction give isomorphic
curves: both delete the two components, move a mark of the tail to its attaching point, and glue
the two attaching points of the bridge to each other. The isomorphism is the identity on the
normalization, built with `TauCeti.NodalGluing.AuxiliaryIso.ofMatching`. This is the case of the
diamond of two contraction steps in which the two contracted components are a tail and a bridge
that do not meet.

## Main results

* `TauCeti.NodalGluing.bridge_deleteComponent`: a bridge whose two nodes have no branch on `v₁`
  is still a bridge of the data with `v₁` deleted.
* `TauCeti.NodalGluing.tail_contractBridge_of_tail`: a tail whose attaching point is not on a
  bridge is still a tail of the data with the bridge contracted.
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
  have hq : ((flagPoint (d.deleteComponent v₁) q).1 : ι) = (flagPoint d (q.1.val, q.2)).1 :=
    congrArg Sigma.fst (sigmaMap_flagPoint_deleteComponent q)
  obtain ⟨⟨f, hf⟩, b⟩ := q
  rw [Subtype.ext_iff, hq, hbridge]
  simp [Prod.ext_iff]

variable (htail : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₀)
  (hbridge : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)

include htail hbridge hp in
/-- A tail and a bridge are different components. -/
theorem ne_of_tail_of_bridge : v₁ ≠ v₂ := by
  rintro rfl
  exact false_of_tail_of_bridge htail hbridge hp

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
    rwa [show p k = (p₀.1, !p₀.2) from Prod.ext h (by revert hb; cases (p k).2 <;> simp)] at hk

/-- When a tail is not attached to a bridge, no node of the bridge has a branch on the tail. -/
theorem fst_ne_and_snd_ne_of_bridge_of_tail (k : Fin 2) :
    d.fst (p k).1 ≠ v₁ ∧ d.snd (p k).1 ≠ v₁ :=
  (fst_ne_and_snd_ne_iff_of_tail htail _).mpr (fst_ne_of_tail_of_bridge htail hbridge hp hatt k)

/-- When a tail is not attached to a bridge, the node of the tail has no branch on the bridge. -/
theorem fst_ne_and_snd_ne_of_tail_of_bridge : d.fst p₀.1 ≠ v₂ ∧ d.snd p₀.1 ≠ v₂ :=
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
      q = (some ⟨p₀.1, fst_ne_and_snd_ne_of_tail_of_bridge htail hbridge hp hatt⟩, p₀.2) := by
  obtain ⟨_ | ⟨f, hf⟩, b⟩ := q
  · simp only [reduceCtorEq, Prod.mk.injEq, false_and, iff_false]
    intro h
    replace h := congrArg Subtype.val h
    cases b
    · exact coe_fst_bridgeAttachPoint_ne_of_tail htail hbridge hp hatt 0 (by simpa using h)
    · exact coe_fst_bridgeAttachPoint_ne_of_tail htail hbridge hp hatt 1 (by simpa using h)
  · have hq : ((flagPoint (d.contractBridge hbridge hp) (some ⟨f, hf⟩, b)).1 : ι) =
        (flagPoint d (f, b)).1 := by
      rw [flagPoint_selfClutch_some]
      exact congrArg Sigma.fst (sigmaMap_flagPoint_deleteComponent (⟨f, hf⟩, b))
    rw [Subtype.ext_iff, hq, htail]
    simp [Prod.ext_iff]

end Data

/-! ### Marks -/

section Marking

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v₁ v₂ : ι}
  {p₀ : Flag × Bool} {p : Fin 2 → Flag × Bool} {L : Type*} (m : Marking d L)

/-- **Contracting a tail puts no mark on a component that had none**, when the tail is not
attached to it: the mark of the tail moves to the attaching point. -/
theorem Marking.fst_point_contractTail_ne (htail : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₀)
    (hm : {l | (m.point l).1 = v₁}.Subsingleton) (hne : v₂ ≠ v₁)
    (hm₂ : ∀ l, (m.point l).1 ≠ v₂) (hatt : (flagPoint d (p₀.1, !p₀.2)).1 ≠ v₂) (l : L) :
    ((m.contractTail htail hm).point l).1 ≠ ⟨v₂, hne⟩ := by
  intro h
  replace h := congrArg Subtype.val h
  by_cases hl : (m.point l).1 = v₁
  · rw [Marking.point_contractTail_of_fst_eq htail m hm hl] at h
    exact hatt (by simpa using h)
  · rw [Marking.point_contractTail_of_fst_ne htail m hm hl] at h
    exact hm₂ l h

/-- **Contracting a bridge does not change the marks of another component.** -/
theorem Marking.setOf_fst_point_contractBridge_eq
    (hbridge : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)
    (hm : ∀ l, (m.point l).1 ≠ v₂) (hne : v₁ ≠ v₂) :
    {l | ((m.contractBridge hbridge hp hm).point l).1 = ⟨v₁, hne⟩} = {l | (m.point l).1 = v₁} := by
  ext l
  simp [Marking.point_contractBridge, Subtype.ext_iff]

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
curves so obtained are isomorphic, by the identity of their normalizations. -/
theorem exists_iso_contractTail_contractBridge_of_ne
    (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R)
    {v₁ v₂ : C.ι} {p₀ : C.Flag × Bool} {p : Fin 2 → C.Flag × Bool}
    (htail : ∀ q, (flagPoint C.data q).1 = v₁ ↔ q = p₀)
    (hm₁ : {l | (C.marking.point l).1 = v₁}.Subsingleton) (hg₁ : surfaceGenus (C.X v₁) = 0)
    (hbridge : ∀ q, (flagPoint C.data q).1 = v₂ ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)
    (hm₂ : ∀ l, (C.marking.point l).1 ≠ v₂) (hg₂ : surfaceGenus (C.X v₂) = 0)
    (hatt : (flagPoint C.data (p₀.1, !p₀.2)).1 ≠ v₂) :
    ∃ D₁ D₂, ContractionStep (C.contractTail htail hm₁) D₁ ∧
      ContractionStep (C.contractBridge hbridge hp hm₂) D₂ ∧
      Nonempty (AuxiliaryIso I n D₁.marking D₂.marking) := by
  have hne := ne_of_tail_of_bridge htail hbridge hp
  have h₁ := fst_ne_and_snd_ne_of_bridge_of_tail htail hbridge hp hatt
  have hbridge' := bridge_deleteComponent hbridge hne.symm h₁
  have hp' : (⟨(p 0).1, h₁ 0⟩ : {f // C.data.fst f ≠ v₁ ∧ C.data.snd f ≠ v₁}) ≠
      ⟨(p 1).1, h₁ 1⟩ := fun h ↦ hp (congrArg Subtype.val h)
  have htail' := tail_contractBridge_of_tail htail hbridge hp hatt
  have hm₂' := Marking.fst_point_contractTail_ne C.marking htail hm₁ hne.symm hm₂ hatt
  have hm₁' :
      {l | ((C.marking.contractBridge hbridge hp hm₂).point l).1 = ⟨v₁, hne⟩}.Subsingleton := by
    rwa [Marking.setOf_fst_point_contractBridge_eq]
  refine ⟨_, _, .bridge (C.contractTail htail hm₁) (p := fun k ↦ (⟨(p k).1, h₁ k⟩, (p k).2))
    hbridge' hp' hm₂' hg₂, .tail _ htail' hm₁' hg₁, ⟨?_⟩⟩
  -- Both curves have the components other than `v₁` and `v₂`, nested in the two orders.
  let σ : {j : {i // i ≠ v₁} // j ≠ ⟨v₂, hne.symm⟩} ≃ {j : {i // i ≠ v₂} // j ≠ ⟨v₁, hne⟩} :=
    { toFun j := ⟨⟨j.val.val, fun h ↦ j.property (Subtype.ext h)⟩,
        fun h ↦ j.val.property (congrArg Subtype.val h)⟩
      invFun j := ⟨⟨j.val.val, fun h ↦ j.property (Subtype.ext h)⟩,
        fun h ↦ j.val.property (congrArg Subtype.val h)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  -- Both curves lie over the normalization of `C`, and the arrow is the identity there.
  have hψ₂ : Function.Injective fun x : Σ j : {j : {i // i ≠ v₂} // j ≠ ⟨v₁, hne⟩}, C.X j.val.val ↦
      Sigma.map Subtype.val (fun _ ↦ id)
        (Sigma.map Subtype.val (fun _ ↦ id) x : Σ j : {i // i ≠ v₂}, C.X j) :=
    (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id).comp
      (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id)
  have hσ (x : Σ j : {j : {i // i ≠ v₁} // j ≠ ⟨v₂, hne.symm⟩}, C.X j.val.val) :
      Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
        (Diffeomorph.sigmaCongr σ (fun i ↦ Diffeomorph.refl I (C.X i.val.val) n) x) :
          Σ j : {i // i ≠ v₂}, C.X j) =
      Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id) x :
        Σ j : {i // i ≠ v₁}, C.X j) := by
    obtain ⟨i, y⟩ := x
    simp [Diffeomorph.sigmaCongr_apply, σ, Sigma.map_mk]
  -- Both orders move a mark of the tail to its attaching point, and keep the other marks.
  have key (l : N ⊕ R) :
      Diffeomorph.sigmaCongr σ (fun i ↦ Diffeomorph.refl I (C.X i.val.val) n)
          (((C.contractTail htail hm₁).contractBridge
            (p := fun k ↦ (⟨(p k).1, h₁ k⟩, (p k).2)) hbridge' hp' hm₂').marking.point l) =
        ((C.contractBridge hbridge hp hm₂).contractTail htail' hm₁').marking.point l := by
    refine hψ₂ ?_
    beta_reduce
    rw [hσ, contractBridge_marking, Marking.sigmaMap_point_contractBridge]
    by_cases hl : (C.marking.point l).1 = v₁
    · have hl' : ((C.marking.contractBridge hbridge hp hm₂).point l).1 = ⟨v₁, hne⟩ :=
        Subtype.ext (by rw [Marking.point_contractBridge]; exact hl)
      rw [contractTail_marking, Marking.point_contractTail_of_fst_eq _ _ _ hl,
        Marking.point_contractTail_of_fst_eq _ _ _ hl', sigmaMap_attachPoint, sigmaMap_attachPoint,
        flagPoint_selfClutch_some, sigmaMap_flagPoint_deleteComponent]
    · have hl' : ((C.marking.contractBridge hbridge hp hm₂).point l).1 ≠ ⟨v₁, hne⟩ :=
        fun h ↦ hl (by simpa [Marking.point_contractBridge] using congrArg Subtype.val h)
      rw [contractTail_marking, Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hl,
        Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hl',
        Marking.sigmaMap_point_contractBridge]
  refine AuxiliaryIso.ofMatching σ (fun i ↦ Diffeomorph.refl I (C.X i.val.val) n) ?_ ?_
    (Equiv.refl R) ?_ ?_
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
    refine ⟨b, hψ₂ ?_⟩
    beta_reduce
    rw [hσ]
    rcases q with _ | ⟨⟨f, hf₁⟩, hf₂⟩
    · simp only [sigmaMap_flagPoint_deleteComponent]
      cases b <;> simp
    · simp
  · exact fun a ↦ key _
  · exact fun j ↦ key _

end AuxiliaryMarkedCurve

end TauCeti.NodalGluing

end
