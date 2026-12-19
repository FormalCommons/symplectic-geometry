/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractionStep
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import TauCeti.Logic.Equiv.Basic

/-!
# Contracting two tails in either order

Let `v₁ ≠ v₂` be two components of a marked nodal curve that are tails, carrying the single flag
points `p₁` and `p₂`, and that are not attached to each other: their nodes differ,
`p₁.1 ≠ p₂.1`, or equivalently the attaching point of `v₁` does not lie on `v₂`. Then `v₂` is
still a tail of the curve with `v₁` contracted, carrying the flag point that `p₂` becomes and the
marks that it carried before, and symmetrically. So each of the two curves with one tail
contracted has a contraction step out of it, and the results of these two steps are isomorphic.

The proof contracts the remaining tail in each order and builds the isomorphism as the identity
on the components left over and on their normalization, with no permutation of the auxiliary
labels. A mark of `v₁` moves to the attaching point of `v₁`, which lies off `v₂`, so it lands at
the same point in both orders. The theorem itself only asserts that some isomorphism exists.

This is the case of two tails in the diamond of contraction steps, under the assumption that the
two tails are not attached to each other. Two tails of a curve in the stable range are never
attached to each other; that argument is not made here.

## Main results

* `TauCeti.NodalGluing.fst_ne_fst_iff_of_tail_of_tail`: two distinct tails have different nodes
  exactly when the attaching point of the first does not lie on the second.
* `TauCeti.NodalGluing.fst_flagPoint_deleteComponent_eq_iff_of_tail`: a tail stays a tail when a
  tail not attached to it is deleted.
* `TauCeti.NodalGluing.Marking.fst_point_contractTail_eq_iff`: contracting a tail does not change
  which marks lie on a component that the tail is not attached to.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.subsingleton_point_contractTail_of_tail`: a
  component keeps at most one mark when a tail not attached to it is contracted.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_contractionStep_contractTail_iso`: two tails of
  genus zero carrying at most one mark each, with different nodes, can be contracted in either
  order: there are contraction steps out of the two curves with one tail contracted whose results
  are isomorphic.

The last proof adapts Tau Ceti's `TauCeti.DualGraph.exists_iso_contractTail_contractTail`
(`DualGraph/Stabilization.lean`) from dual graphs to curves: the isomorphism is built with
`TauCeti.NodalGluing.AuxiliaryIso.ofMatching` in place of `TauCeti.DualGraph.Iso.ofSubtypeSubtype`,
and the hypothesis that the tails have different nodes replaces the stable range.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], §2, for the stabilization of pointed
  curves, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X}

/-- The flag points of the data with a component deleted lie on the components of the flag points
of the original data. -/
@[simp]
theorem coe_fst_flagPoint_deleteComponent {v : ι}
    (q : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool) :
    ((flagPoint (d.deleteComponent v) q).1 : ι) = (flagPoint d (q.1.val, q.2)).1 :=
  congrArg Sigma.fst (sigmaMap_flagPoint_deleteComponent q)

section TwoTails

variable {v₁ v₂ : ι} {p₁ p₂ : Flag × Bool}
  (htail₁ : ∀ p, (flagPoint d p).1 = v₁ ↔ p = p₁) (htail₂ : ∀ p, (flagPoint d p).1 = v₂ ↔ p = p₂)

include htail₁ htail₂ in
/-- **Two tails not attached to each other.** Two distinct tails `v₁` and `v₂`, with flag points
`p₁` and `p₂`, have different nodes exactly when the attaching point of `v₁` does not lie on
`v₂`. -/
theorem fst_ne_fst_iff_of_tail_of_tail (hne : v₁ ≠ v₂) :
    p₁.1 ≠ p₂.1 ↔ (flagPoint d (p₁.1, !p₁.2)).1 ≠ v₂ := by
  refine ⟨fun hp h ↦
    hp (congrArg Prod.fst ((htail₂ (p₁.1, !p₁.2)).mp h) :), fun h hp ↦ h ?_⟩
  -- The flag point `p₂` lies on `v₂`, so it is not `p₁`; it is then the other branch of `p₁.1`.
  have h₂ : p₂ ≠ p₁ := fun h₂ ↦ hne <| ((htail₁ p₂).mpr h₂).symm.trans ((htail₂ p₂).mpr rfl)
  have : p₂ = (p₁.1, !p₁.2) := by
    obtain ⟨f₁, b₁⟩ := p₁
    obtain ⟨f₂, b₂⟩ := p₂
    obtain rfl : f₁ = f₂ := hp
    cases b₁ <;> cases b₂ <;> simp_all
  rw [← this]
  exact (htail₂ p₂).mpr rfl

include htail₁ htail₂ in
/-- **A tail stays a tail when another tail is deleted.** If `v₁ ≠ v₂` are tails with flag points
`p₁` and `p₂` of different nodes, then after deleting `v₁` the component `v₂` carries exactly the
flag point that `p₂` becomes. -/
theorem fst_flagPoint_deleteComponent_eq_iff_of_tail (hne : v₁ ≠ v₂) (hp : p₁.1 ≠ p₂.1)
    (q : {f : Flag // d.fst f ≠ v₁ ∧ d.snd f ≠ v₁} × Bool) :
    (flagPoint (d.deleteComponent v₁) q).1 = ⟨v₂, hne.symm⟩ ↔
      q = (⟨p₂.1, (fst_ne_and_snd_ne_iff_of_tail htail₁ p₂.1).mpr (Ne.symm hp)⟩, p₂.2) := by
  rw [Subtype.ext_iff, coe_fst_flagPoint_deleteComponent, htail₂]
  obtain ⟨⟨f, hf⟩, b⟩ := q
  simp [Prod.ext_iff]

end TwoTails

namespace Marking

variable {v : ι} {p₀ : Flag × Bool} (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) {L : Type*}
  (m : Marking d L) (hm : {l | (m.point l).1 = v}.Subsingleton)

/-- **Contracting a tail does not move marks onto or off a far component.** On a component `w`
that is neither the tail nor the component that the tail is attached to, a mark lies on `w` after
the contraction exactly when it does before. -/
theorem fst_point_contractTail_eq_iff {w : ι} (hw : w ≠ v)
    (hatt : (flagPoint d (p₀.1, !p₀.2)).1 ≠ w) (l : L) :
    ((m.contractTail htail hm).point l).1 = ⟨w, hw⟩ ↔ (m.point l).1 = w := by
  by_cases hl : (m.point l).1 = v
  · rw [point_contractTail_of_fst_eq htail m hm hl, fst_attachPoint, hl, Subtype.mk.injEq]
    exact iff_of_false hatt hw.symm
  · rw [point_contractTail_of_fst_ne htail m hm hl, Subtype.mk.injEq]

end Marking

namespace AuxiliaryMarkedCurve

universe u₁ u₂

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

/-- **A component keeps at most one mark when a tail not attached to it is contracted.** Let `v₁`
be a tail of `C` with flag point `p₁`, carrying at most one mark, and let `v₂ ≠ v₁` be a component
that does not contain the attaching point of `v₁` and carries at most one mark. Then `v₂` carries
at most one mark of the curve with `v₁` contracted. -/
theorem subsingleton_point_contractTail_of_tail (C : AuxiliaryMarkedCurve I n N R) {v₁ v₂ : C.ι}
    {p₁ : C.Flag × Bool} (htail₁ : ∀ p, (flagPoint C.data p).1 = v₁ ↔ p = p₁)
    (hm₁ : {l | (C.marking.point l).1 = v₁}.Subsingleton) (hne : v₁ ≠ v₂)
    (hatt : (flagPoint C.data (p₁.1, !p₁.2)).1 ≠ v₂)
    (hm₂ : {l | (C.marking.point l).1 = v₂}.Subsingleton) :
    {l | ((C.contractTail htail₁ hm₁).marking.point l).1 = ⟨v₂, hne.symm⟩}.Subsingleton := by
  simp only [Marking.fst_point_contractTail_eq_iff htail₁ C.marking hm₁ hne.symm hatt]
  exact hm₂

variable (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v₁ v₂ : C.ι}
  {p₁ p₂ : C.Flag × Bool}
  (htail₁ : ∀ p, (flagPoint C.data p).1 = v₁ ↔ p = p₁)
  (hm₁ : {l | (C.marking.point l).1 = v₁}.Subsingleton)
  (htail₂ : ∀ p, (flagPoint C.data p).1 = v₂ ↔ p = p₂)
  (hm₂ : {l | (C.marking.point l).1 = v₂}.Subsingleton)

open scoped Classical in
include htail₂ hm₂ in
/-- The marks of the curve with the tails `v₁` and then `v₂` contracted, in the normalization of
`C`: a mark of `v₁` or `v₂` is at the attaching point of its tail, and the other marks stay where
they are. -/
private theorem sigmaMap_sigmaMap_point_contractTail_contractTail (hne : v₁ ≠ v₂)
    (hp : p₁.1 ≠ p₂.1) (l : N ⊕ R) :
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
      (((C.contractTail htail₁ hm₁).contractTail
        (fst_flagPoint_deleteComponent_eq_iff_of_tail htail₁ htail₂ hne hp)
        (C.subsingleton_point_contractTail_of_tail htail₁ hm₁ hne
          ((fst_ne_fst_iff_of_tail_of_tail htail₁ htail₂ hne).mp hp) hm₂)).marking.point
          l)) =
      if (C.marking.point l).1 = v₁ then flagPoint C.data (p₁.1, !p₁.2)
      else if (C.marking.point l).1 = v₂ then flagPoint C.data (p₂.1, !p₂.2)
      else C.marking.point l := by
  have hatt := (fst_ne_fst_iff_of_tail_of_tail htail₁ htail₂ hne).mp hp
  by_cases h₁ : (C.marking.point l).1 = v₁
  · have h₁' : ((C.marking.contractTail htail₁ hm₁).point l).1 ≠ ⟨v₂, hne.symm⟩ := by
      rw [Marking.point_contractTail_of_fst_eq htail₁ _ hm₁ h₁, fst_attachPoint, Ne,
        Subtype.mk.injEq]
      exact hatt
    rw [Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ h₁',
      Marking.point_contractTail_of_fst_eq htail₁ _ hm₁ h₁, sigmaMap_attachPoint]
    simp [h₁]
  · have h₁' := Marking.sigmaMap_point_contractTail_of_fst_ne htail₁ C.marking hm₁ h₁
    by_cases h₂ : (C.marking.point l).1 = v₂
    · have h₂' : ((C.marking.contractTail htail₁ hm₁).point l).1 = ⟨v₂, hne.symm⟩ := by
        rw [Marking.fst_point_contractTail_eq_iff htail₁ _ hm₁ hne.symm hatt]
        exact h₂
      rw [Marking.point_contractTail_of_fst_eq _ _ _ h₂', sigmaMap_attachPoint,
        sigmaMap_flagPoint_deleteComponent]
      simp [h₂, hne.symm]
    · have h₂' : ((C.marking.contractTail htail₁ hm₁).point l).1 ≠ ⟨v₂, hne.symm⟩ := by
        rw [Ne, Marking.fst_point_contractTail_eq_iff htail₁ _ hm₁ hne.symm hatt]
        exact h₂
      rw [Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ h₂', h₁']
      simp [h₁, h₂]

/-- **Two tails not attached to each other can be contracted in either order.** Let `v₁ ≠ v₂` be
components of genus zero of `C` that are tails, with flag points `p₁` and `p₂` of different nodes,
each carrying at most one mark. Then there are contraction steps out of `C` with `v₁` contracted
and out of `C` with `v₂` contracted whose results are isomorphic.

The proof takes the steps that contract `v₂` and `v₁` respectively, and builds the isomorphism as
the identity on the normalization of the components left over, with no permutation of the
auxiliary labels; the statement keeps none of this. -/
theorem exists_contractionStep_contractTail_iso (hne : v₁ ≠ v₂) (hp : p₁.1 ≠ p₂.1)
    (hg₁ : surfaceGenus (C.X v₁) = 0) (hg₂ : surfaceGenus (C.X v₂) = 0) :
    ∃ D₁ D₂, ContractionStep (C.contractTail htail₁ hm₁) D₁ ∧
      ContractionStep (C.contractTail htail₂ hm₂) D₂ ∧
      Nonempty (AuxiliaryIso I n D₁.marking D₂.marking) := by
  have htail₂' := fst_flagPoint_deleteComponent_eq_iff_of_tail htail₁ htail₂ hne hp
  have htail₁' := fst_flagPoint_deleteComponent_eq_iff_of_tail htail₂ htail₁ hne.symm hp.symm
  have hm₂' := C.subsingleton_point_contractTail_of_tail htail₁ hm₁ hne
    ((fst_ne_fst_iff_of_tail_of_tail htail₁ htail₂ hne).mp hp) hm₂
  have hm₁' := C.subsingleton_point_contractTail_of_tail htail₂ hm₂ hne.symm
    ((fst_ne_fst_iff_of_tail_of_tail htail₂ htail₁ hne.symm).mp hp.symm) hm₁
  refine ⟨_, _, .tail _ htail₂' hm₂' (by simpa only [contractTail_X] using hg₂),
    .tail _ htail₁' hm₁' (by simpa only [contractTail_X] using hg₁), ⟨?_⟩⟩
  -- The components left over are the same subtype of `C.ι` in the two nested orders, and so are
  -- the flag pairs left over, of `C.Flag`. For the components, this is Tau Ceti's
  -- `Equiv.subtypeSubtypeComm` written out, so that `σ i` and `i` are the same component of `C`
  -- by definition, which the identity diffeomorphisms `e` need.
  let σ : {i : {i // i ≠ v₁} // i ≠ ⟨v₂, hne.symm⟩} ≃ {i : {i // i ≠ v₂} // i ≠ ⟨v₁, hne⟩} :=
    { toFun i := ⟨⟨i.val.val, fun h ↦ i.property (Subtype.ext h)⟩,
        fun h ↦ i.val.property (congrArg Subtype.val h)⟩
      invFun i := ⟨⟨i.val.val, fun h ↦ i.property (Subtype.ext h)⟩,
        fun h ↦ i.val.property (congrArg Subtype.val h)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let φ := Equiv.subtypeSubtypeComm (E := C.Flag)
    (p := fun f ↦ C.data.fst f ≠ v₁ ∧ C.data.snd f ≠ v₁)
    (q := fun f ↦ C.data.fst f ≠ v₂ ∧ C.data.snd f ≠ v₂)
    (p' := fun f ↦ (C.data.deleteComponent v₂).fst f ≠ ⟨v₁, hne⟩ ∧
      (C.data.deleteComponent v₂).snd f ≠ ⟨v₁, hne⟩)
    (q' := fun f ↦ (C.data.deleteComponent v₁).fst f ≠ ⟨v₂, hne.symm⟩ ∧
      (C.data.deleteComponent v₁).snd f ≠ ⟨v₂, hne.symm⟩)
    (fun _ _ ↦ by simp [Subtype.ext_iff]) (fun _ _ ↦ by simp [Subtype.ext_iff])
  let e : ∀ i, C.X i.val.val ≃ₘ^n⟮I, I⟯ C.X (σ i).val.val := fun i ↦
    Diffeomorph.refl I (C.X i.val.val) n
  -- Points of the twice contracted normalizations, compared in the normalization of `C`.
  let ν₁ (x : Σ i : {i : {i // i ≠ v₁} // i ≠ ⟨v₂, hne.symm⟩}, C.X i.val.val) : Σ i, C.X i :=
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id) x)
  let ν₂ (x : Σ i : {i : {i // i ≠ v₂} // i ≠ ⟨v₁, hne⟩}, C.X i.val.val) : Σ i, C.X i :=
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id) x)
  have hν₂ : Function.Injective ν₂ :=
    (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id).comp
      (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id)
  have hν (x) : ν₂ (Diffeomorph.sigmaCongr σ e x) = ν₁ x := by
    rw [Diffeomorph.sigmaCongr_apply]
    -- `σ` does not move the underlying component of `C`, and `e` is the identity.
    rfl
  have hνflag₁ (q) : ν₁ (flagPoint (C.contractTail htail₁ hm₁ |>.contractTail htail₂' hm₂').data q)
      = flagPoint C.data (q.1.val.val, q.2) := by
    simp only [ν₁, contractTail_data, sigmaMap_flagPoint_deleteComponent]
  have hνflag₂ (q) : ν₂ (flagPoint (C.contractTail htail₂ hm₂ |>.contractTail htail₁' hm₁').data q)
      = flagPoint C.data (q.1.val.val, q.2) := by
    simp only [ν₂, contractTail_data, sigmaMap_flagPoint_deleteComponent]
  have hmark (l : N ⊕ R) : Diffeomorph.sigmaCongr σ e
      ((C.contractTail htail₁ hm₁ |>.contractTail htail₂' hm₂').marking.point l) =
      (C.contractTail htail₂ hm₂ |>.contractTail htail₁' hm₁').marking.point l := by
    refine hν₂ ?_
    rw [hν]
    have h₁ := C.sigmaMap_sigmaMap_point_contractTail_contractTail htail₁ hm₁ htail₂ hm₂ hne hp l
    have h₂ := C.sigmaMap_sigmaMap_point_contractTail_contractTail htail₂ hm₂ htail₁ hm₁ hne.symm
      hp.symm l
    refine h₁.trans (h₂.trans ?_).symm
    split_ifs <;> simp_all
  exact AuxiliaryIso.ofMatching σ e φ
    (fun q ↦ ⟨q.2, hν₂ (by rw [hν, hνflag₁, hνflag₂, Equiv.coe_coe_subtypeSubtypeComm_apply])⟩)
    (Equiv.refl R) (fun _ ↦ hmark _) (fun _ ↦ hmark _)

end AuxiliaryMarkedCurve

end TauCeti.NodalGluing

end
