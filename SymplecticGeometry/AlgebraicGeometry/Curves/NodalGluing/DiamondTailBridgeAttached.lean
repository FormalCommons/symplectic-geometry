/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Diamond
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractBridge

/-!
# The diamond of contraction steps: a tail attached to a bridge

Let `C` be a marked nodal curve, `v₁` a component of genus zero that is a tail carrying at most one
mark, and `v₂` a component of genus zero that is a bridge carrying no mark, such that the tail is
attached to the bridge. Contracting either component first leaves the other one contractible, and
the two curves reached are isomorphic:

* in `C.contractTail …`, the bridge `v₂` has lost the node of the tail, so it is a tail carrying at
  most one mark: the mark of the old tail, if it had one, now lies on it;
* in `C.contractBridge …`, the tail `v₁` is attached to the new node, that is, to the other
  neighbour of the bridge, and still carries at most one mark;
* both contractions leave the components of `C` other than `v₁` and `v₂`, with the flag pairs of
  `C` that have no branch on `v₁` or `v₂`; a mark of `C` on `v₁` goes in both to the attaching point
  of the bridge on its other neighbour, and every other mark stays where it is. The arrow between
  them is the identity on the normalization, built with
  `TauCeti.NodalGluing.AuxiliaryIso.ofSubtypeNeSubtypeNe`.

This is the case of the diamond of two contraction steps in which a tail and a bridge are
adjacent.

## Main results

* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.fst_flagPoint_contractTail_eq_iff_of_bridge`: after
  the tail is contracted, the bridge carries a single flag point.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.fst_flagPoint_contractBridge_eq_iff_of_tail`: after
  the bridge is contracted, the tail carries a single flag point, a branch of the new node.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.isContractibleTail_contractTail_of_bridge` and
  `TauCeti.NodalGluing.AuxiliaryMarkedCurve.isContractibleTail_contractBridge_of_tail`: either
  contraction leaves the other component a tail carrying at most one mark
  (`Marking.IsContractibleTail`).
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.contractTailBridgeIso`: the arrow between the two
  curves reached by contracting both components, in either order.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_contractionStep_iso_of_tail_of_bridge`: the
  diamond of contraction steps when the tail is attached to the bridge.

The proof follows the corresponding case for dual graphs in Tau Ceti,
`TauCeti.DualGraph.exists_iso_contractTail_contractBridge_of_eq`
(`DualGraph/Stabilization.lean`), with the flag points of `FlagPairData.deleteComponent` and
`FlagPairData.contractBridge` and the marks `Marking.contractTail` and `Marking.contractBridge` in
place of the contractions of dual graphs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], §2, as cited in Tau Ceti's
  `DualGraph/Stabilization.lean`.
-/

public noncomputable section

open scoped ContDiff

universe u₁ u₂

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v v₁ v₂ : ι}
  {p₀ : Flag × Bool} {p : Fin 2 → Flag × Bool}

/-- **The other node of a bridge attached to a tail has no branch on the tail.** If the node `k`
of the bridge joins it to the tail, the node `k.rev` has no branch on the tail. -/
theorem fst_ne_and_snd_ne_rev_of_attach (htail : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₀)
    (hp : (p 0).1 ≠ (p 1).1) {k : Fin 2} (hk : p k = (p₀.1, !p₀.2)) :
    d.fst (p k.rev).1 ≠ v₁ ∧ d.snd (p k.rev).1 ≠ v₁ := by
  refine (fst_ne_and_snd_ne_iff_of_tail htail _).mpr ?_
  have h : (p k).1 = p₀.1 := by rw [hk]
  fin_cases k
  · exact fun h' ↦ hp (h.trans h'.symm)
  · exact fun h' ↦ hp (h'.trans h.symm)

end TauCeti.NodalGluing

namespace TauCeti.NodalGluing.AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

variable (C : AuxiliaryMarkedCurve I n N R) {v₁ v₂ : C.ι}
  (hv₁ : C.marking.IsContractibleTail v₁) (hv₂ : C.marking.IsUnmarkedBridge v₂)
  {k : Fin 2} (hk : hv₂.flags k = (hv₁.flag.1, !hv₁.flag.2))

/-! ### Contracting the tail first -/

include hk in
/-- **After the tail is contracted, the bridge is a tail**: it carries a single flag point, the
branch on it of its node that did not join it to the tail. -/
theorem fst_flagPoint_contractTail_eq_iff_of_bridge
    (q : (C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).Flag × Bool) :
    (flagPoint (C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).data q).1 =
        ⟨v₂, (ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
          hv₂.fst_flags_zero_ne_fst_flags_one).symm⟩ ↔
      q = (⟨(hv₂.flags k.rev).1, fst_ne_and_snd_ne_rev_of_attach hv₁.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one hk⟩, (hv₂.flags k.rev).2) := by
  obtain ⟨⟨f, hf⟩, b⟩ := q
  have hq : f ≠ (hv₂.flags k).1 := by
    rw [hk]
    exact (fst_ne_and_snd_ne_iff_of_tail hv₁.flagPoint_fst_eq_iff f).mp hf
  rw [Subtype.ext_iff, coe_fst_flagPoint_deleteComponent, hv₂.flagPoint_fst_eq_iff]
  fin_cases k <;> simp_all [Prod.ext_iff]

include hk in
/-- **After the tail is contracted, the bridge is a tail carrying at most one mark**: its single
flag point is the branch on it of its node that did not join it to the tail, and the only mark it
can carry is the mark of the old tail. -/
theorem isContractibleTail_contractTail_of_bridge :
    (C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).marking.IsContractibleTail
      ⟨v₂, (ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one).symm⟩ where
  exists_flagPoint_fst_eq_iff := ⟨_, C.fst_flagPoint_contractTail_eq_iff_of_bridge hv₁ hv₂ hk⟩
  subsingleton_marks := by
    have h (l : N ⊕ R) (hl : ((C.contractTail hv₁.flagPoint_fst_eq_iff
        hv₁.subsingleton_marks).marking.point l).1 =
          ⟨v₂, (ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
            hv₂.fst_flags_zero_ne_fst_flags_one).symm⟩) :
        (C.marking.point l).1 = v₁ := by
      by_contra h
      rw [contractTail_marking, Marking.point_contractTail_of_fst_ne _ _ _ h] at hl
      exact hv₂.point_fst_ne l (congrArg Subtype.val hl)
    exact fun l hl l' hl' ↦ hv₁.subsingleton_marks (h l hl) (h l' hl')

/-! ### Contracting the bridge first -/

include hk in
/-- **After the bridge is contracted, the tail is still a tail**: it carries a single flag point,
the branch on it of the node that replaces the bridge. -/
theorem fst_flagPoint_contractBridge_eq_iff_of_tail
    (q : (C.contractBridge hv₂.flagPoint_fst_eq_iff hv₂.fst_flags_zero_ne_fst_flags_one
      hv₂.point_fst_ne).Flag × Bool) :
    (flagPoint (C.contractBridge hv₂.flagPoint_fst_eq_iff hv₂.fst_flags_zero_ne_fst_flags_one
        hv₂.point_fst_ne).data q).1 =
        ⟨v₁, ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
          hv₂.fst_flags_zero_ne_fst_flags_one⟩ ↔
      q = (none, finTwoEquiv k) := by
  have hbridge := hv₂.flagPoint_fst_eq_iff
  have hp := hv₂.fst_flags_zero_ne_fst_flags_one
  obtain ⟨_ | ⟨f, hf⟩, b⟩ := q
  · obtain ⟨j, rfl⟩ := finTwoEquiv.surjective b
    rw [contractBridge_data, flagPoint_contractBridge_none,
      show (bif finTwoEquiv j then (1 : Fin 2) else 0) = j by fin_cases j <;> rfl,
      Subtype.ext_iff, coe_fst_bridgeAttachPoint, hv₁.flagPoint_fst_eq_iff]
    simp only [Prod.mk.injEq, true_and, EmbeddingLike.apply_eq_iff_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hk]; simp⟩
    have hj : hv₂.flags j = hv₂.flags k := by rw [hk, ← h]; simp
    fin_cases j <;> fin_cases k <;> simp_all
  · have hq : f ≠ hv₁.flag.1 := by
      have h := (fst_ne_and_snd_ne_iff_of_bridge hbridge f).mp hf
      rw [← congrArg Prod.fst hk]
      fin_cases k
      exacts [h.1, h.2]
    have hv := congrArg Sigma.fst (sigmaMap_flagPoint_contractBridge_some hbridge hp ⟨f, hf⟩ b)
    simp only [Sigma.map] at hv
    rw [contractBridge_data, Subtype.ext_iff, hv, hv₁.flagPoint_fst_eq_iff]
    simp [Prod.ext_iff, hq]

include hk in
/-- **After the bridge is contracted, the tail is still a tail carrying at most one mark**: its
single flag point is the branch on it of the node that replaces the bridge, and it carries the
marks that it carried before. -/
theorem isContractibleTail_contractBridge_of_tail :
    (C.contractBridge hv₂.flagPoint_fst_eq_iff hv₂.fst_flags_zero_ne_fst_flags_one
        hv₂.point_fst_ne).marking.IsContractibleTail
      ⟨v₁, ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one⟩ where
  exists_flagPoint_fst_eq_iff := ⟨_, C.fst_flagPoint_contractBridge_eq_iff_of_tail hv₁ hv₂ hk⟩
  subsingleton_marks := C.subsingleton_contractBridge_of_subsingleton hv₁.subsingleton_marks _ _ _ _

/-! ### The two curves reached -/

/-- **The marks after contracting the tail and then the bridge**, in the normalization of `C`: a
mark of `C` on the tail lies over the attaching point of the bridge on its other neighbour, and
every other mark over itself. -/
theorem sigmaMap_sigmaMap_point_contractTail_contractTail_of_bridge [DecidablePred (· = v₁)]
    (l : N ⊕ R) :
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
      (((C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).contractTail
        (C.fst_flagPoint_contractTail_eq_iff_of_bridge hv₁ hv₂ hk)
        (C.isContractibleTail_contractTail_of_bridge hv₁ hv₂ hk).subsingleton_marks).marking.point
          l)) =
      if (C.marking.point l).1 = v₁ then
        flagPoint C.data ((hv₂.flags k.rev).1, !(hv₂.flags k.rev).2)
      else C.marking.point l := by
  have hne : v₂ ≠ v₁ := (ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hv₂.flagPoint_fst_eq_iff
    hv₂.fst_flags_zero_ne_fst_flags_one).symm
  by_cases hl : (C.marking.point l).1 = v₁
  · have hlA : ((C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).marking.point
        l).1 = ⟨v₂, hne⟩ := by
      rw [contractTail_marking, Marking.point_contractTail_of_fst_eq _ _ _ hl, fst_attachPoint]
      exact Subtype.ext ((hv₂.flagPoint_fst_eq_iff _).mpr (by rw [← hk]; fin_cases k <;> simp))
    rw [ite_eq_left_of_eq_true _ _ (eq_true hl),
      Marking.point_contractTail_of_fst_eq _ _ _ hlA,
      sigmaMap_attachPoint, sigmaMap_flagPoint_deleteComponent]
  · have hlA : ((C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).marking.point
        l).1 ≠ ⟨v₂, hne⟩ := by
      rw [contractTail_marking, Marking.point_contractTail_of_fst_ne _ _ _ hl]
      exact fun h ↦ hv₂.point_fst_ne l (congrArg Subtype.val h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
      Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hlA,
      contractTail_marking, Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hl]

/-- **The marks after contracting the bridge and then the tail**, in the normalization of `C`: a
mark of `C` on the tail lies over the attaching point of the bridge on its other neighbour, and
every other mark over itself. -/
theorem sigmaMap_sigmaMap_point_contractBridge_contractTail [DecidablePred (· = v₁)]
    (l : N ⊕ R) :
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
      (((C.contractBridge hv₂.flagPoint_fst_eq_iff hv₂.fst_flags_zero_ne_fst_flags_one
        hv₂.point_fst_ne).contractTail
        (C.fst_flagPoint_contractBridge_eq_iff_of_tail hv₁ hv₂ hk)
        (C.isContractibleTail_contractBridge_of_tail hv₁ hv₂ hk).subsingleton_marks).marking.point
          l)) =
      if (C.marking.point l).1 = v₁ then
        flagPoint C.data ((hv₂.flags k.rev).1, !(hv₂.flags k.rev).2)
      else C.marking.point l := by
  have hbridge := hv₂.flagPoint_fst_eq_iff
  have hp := hv₂.fst_flags_zero_ne_fst_flags_one
  have hne : v₁ ≠ v₂ := ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hbridge hp
  by_cases hl : (C.marking.point l).1 = v₁
  · have hlB : ((C.contractBridge hbridge hp hv₂.point_fst_ne).marking.point l).1 = ⟨v₁, hne⟩ :=
      Subtype.ext (by simpa [Marking.point_contractBridge] using hl)
    have hrev : (bif !finTwoEquiv k then (1 : Fin 2) else 0) = k.rev := by fin_cases k <;> rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hl), contractTail_marking,
      Marking.point_contractTail_of_fst_eq _ _ _ hlB,
      sigmaMap_attachPoint]
    dsimp only
    rw [flagPoint_contractBridge_none, hrev, sigmaMap_bridgeAttachPoint]
  · have hlB : ((C.contractBridge hbridge hp hv₂.point_fst_ne).marking.point l).1 ≠ ⟨v₁, hne⟩ :=
      fun h ↦ hl (by simpa [Marking.point_contractBridge] using congrArg Subtype.val h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hl), contractTail_marking,
      Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hlB,
      contractBridge_marking, Marking.sigmaMap_point_contractBridge]

/-- **The matching of flag pairs of the two curves reached.** A flag pair of the first curve is a
flag pair of `C` with no branch on the tail or the bridge, and goes to the same flag pair of `C` in
the second curve. -/
def contractTailBridgeFlagEquiv :
    ((C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).contractTail
        (C.fst_flagPoint_contractTail_eq_iff_of_bridge hv₁ hv₂ hk)
        (C.isContractibleTail_contractTail_of_bridge hv₁ hv₂ hk).subsingleton_marks).Flag ≃
      ((C.contractBridge hv₂.flagPoint_fst_eq_iff hv₂.fst_flags_zero_ne_fst_flags_one
        hv₂.point_fst_ne).contractTail
        (C.fst_flagPoint_contractBridge_eq_iff_of_tail hv₁ hv₂ hk)
        (C.isContractibleTail_contractBridge_of_tail hv₁ hv₂ hk).subsingleton_marks).Flag :=
  Equiv.ofBijective
    (fun g ↦ ⟨some ⟨g.val.val, fun h ↦ g.property.1 (Subtype.ext (by simpa using h)),
      fun h ↦ g.property.2 (Subtype.ext (by simpa using h))⟩,
      fun h ↦ g.val.property.1 (by simpa using congrArg Subtype.val h),
      fun h ↦ g.val.property.2 (by simpa using congrArg Subtype.val h)⟩)
    ⟨fun g g' h ↦ by
      simp only [Subtype.mk.injEq, Option.some.injEq] at h
      exact Subtype.ext (Subtype.ext h), by
      rintro ⟨_ | ⟨f, hf⟩, hg⟩
      · -- The node replacing the bridge has a branch on the tail, so it is not a flag pair here.
        fin_cases k
        · have h := (C.fst_flagPoint_contractBridge_eq_iff_of_tail hv₁ hv₂ hk
            (none, false)).mpr rfl
          rw [flagPoint_false, fstPoint_def] at h
          exact (hg.1 h).elim
        · have h := (C.fst_flagPoint_contractBridge_eq_iff_of_tail hv₁ hv₂ hk
            (none, true)).mpr rfl
          rw [flagPoint_true, sndPoint_def] at h
          exact (hg.2 h).elim
      · exact ⟨⟨⟨f, fun h ↦ hg.1 (Subtype.ext (by simpa using h)),
          fun h ↦ hg.2 (Subtype.ext (by simpa using h))⟩,
          fun h ↦ hf.1 (by simpa using congrArg Subtype.val h),
          fun h ↦ hf.2 (by simpa using congrArg Subtype.val h)⟩, rfl⟩⟩

/-- The matching of flag pairs of the two curves reached sends a flag pair to the same flag pair
of `C`. -/
@[simp]
theorem unattach_val_contractTailBridgeFlagEquiv_apply (g) :
    (C.contractTailBridgeFlagEquiv hv₁ hv₂ hk g).val.unattach = some g.val.val :=
  (rfl)

/-- **The arrow between the two curves reached by contracting a tail and the bridge it is attached
to, in either order.** Both curves have the components of `C` other than the tail and the bridge,
and the flag pairs of `C` with no branch on them; the arrow is the identity on the normalization,
matches these components and flag pairs to themselves, and fixes every label. A mark of `C` on the
tail lies in both curves at the attaching point of the bridge on its other neighbour. -/
def contractTailBridgeIso :
    AuxiliaryIso I n
      ((C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks).contractTail
        (C.fst_flagPoint_contractTail_eq_iff_of_bridge hv₁ hv₂ hk)
        (C.isContractibleTail_contractTail_of_bridge hv₁ hv₂ hk).subsingleton_marks).marking
      ((C.contractBridge hv₂.flagPoint_fst_eq_iff hv₂.fst_flags_zero_ne_fst_flags_one
        hv₂.point_fst_ne).contractTail
        (C.fst_flagPoint_contractBridge_eq_iff_of_tail hv₁ hv₂ hk)
        (C.isContractibleTail_contractBridge_of_tail hv₁ hv₂ hk).subsingleton_marks).marking := by
  classical
  have hbridge := hv₂.flagPoint_fst_eq_iff
  have hp := hv₂.fst_flags_zero_ne_fst_flags_one
  refine AuxiliaryIso.ofSubtypeNeSubtypeNe
    (ne_of_tail_of_bridge hv₁.flagPoint_fst_eq_iff hbridge hp)
    (C.contractTailBridgeFlagEquiv hv₁ hv₂ hk)
    (fun q ↦ ⟨q.2, ?_⟩) (Equiv.refl R) (fun a ↦ ?_) (fun j ↦ ?_)
  · -- Both points lie over the flag point `(q.1.1.1, q.2)` of `C`.
    refine Eq.trans (b := flagPoint C.data (q.1.val.val, q.2)) ?_ ?_
    · exact (congrArg (Sigma.map Subtype.val fun _ ↦ id)
        (sigmaMap_flagPoint_deleteComponent (d := C.data.deleteComponent v₁) q)).trans
        (sigmaMap_flagPoint_deleteComponent _)
    · rw [sigmaMap_flagPoint_deleteComponent]
      refine (sigmaMap_flagPoint_contractBridge_some hbridge hp ⟨q.1.val.val, ?_, ?_⟩ q.2).symm
      exacts [fun h ↦ q.1.property.1 (Subtype.ext (by simpa using h)),
        fun h ↦ q.1.property.2 (Subtype.ext (by simpa using h))]
  all_goals
    exact (C.sigmaMap_sigmaMap_point_contractTail_contractTail_of_bridge hv₁ hv₂ hk _).trans
      (C.sigmaMap_sigmaMap_point_contractBridge_contractTail hv₁ hv₂ hk _).symm

/-- The arrow between the two curves reached does not permute the auxiliary labels. -/
@[simp]
theorem perm_contractTailBridgeIso :
    (C.contractTailBridgeIso hv₁ hv₂ hk).perm = Equiv.refl R :=
  AuxiliaryIso.perm_ofSubtypeNeSubtypeNe ..

/-- The arrow between the two curves reached is the identity on the normalization: a point and its
image are the same point of the normalization of `C`. -/
theorem sigmaMap_sigmaMap_contractTailBridgeIso_apply (x) :
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
      (C.contractTailBridgeIso hv₁ hv₂ hk x)) =
      Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id) x) := by
  rw [contractTailBridgeIso]
  exact AuxiliaryIso.sigmaMap_val_sigmaMap_val_ofSubtypeNeSubtypeNe_apply _ _ _ _ _ x

/-! ### The diamond -/

/-- **The diamond of contraction steps for a tail attached to a bridge.** Let `v₁` be a component
of genus zero of `C` that is a tail carrying at most one mark, and `v₂` a component of genus zero
that is a bridge carrying no mark, with the attaching point of the tail on the bridge. Then the
curve with the tail contracted and the curve with the bridge contracted each admit a contraction
step, and the two curves reached are isomorphic, by an arrow of
`unorderedAuxiliaryIsomorphismGroupoid`. -/
theorem exists_contractionStep_iso_of_tail_of_bridge
    (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v₁ v₂ : C.ι}
    (hv₁ : C.marking.IsContractibleTail v₁) (hg₁ : surfaceGenus (C.X v₁) = 0)
    (hv₂ : C.marking.IsUnmarkedBridge v₂) (hg₂ : surfaceGenus (C.X v₂) = 0)
    (hatt : (flagPoint C.data (hv₁.flag.1, !hv₁.flag.2)).1 = v₂) :
    ∃ D₁ D₂,
      ContractionStep (C.contractTail hv₁.flagPoint_fst_eq_iff hv₁.subsingleton_marks) D₁ ∧
      ContractionStep (C.contractBridge hv₂.flagPoint_fst_eq_iff
        hv₂.fst_flags_zero_ne_fst_flags_one hv₂.point_fst_ne) D₂ ∧ Nonempty (D₁ ⟶ D₂) := by
  obtain ⟨k, hk⟩ : ∃ k, hv₂.flags k = (hv₁.flag.1, !hv₁.flag.2) := by
    rcases (hv₂.flagPoint_fst_eq_iff _).mp hatt with h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]
  exact ⟨_, _, .of_contractTail _ _ _ hg₂, .of_contractTail _ _ _ hg₁,
    ⟨C.contractTailBridgeIso hv₁ hv₂ hk⟩⟩

end TauCeti.NodalGluing.AuxiliaryMarkedCurve

end
