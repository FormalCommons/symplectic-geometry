/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Contraction
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.SetTheory.Cardinal.NatCard

/-!
# Contraction steps on bundled marked nodal curves

Tau Ceti's `NodalGluing/Contraction.lean` contracts a tail or a bridge of a nodal curve given by
flag-pair data and a marking. This file carries these contractions over to the bundled curves
`TauCeti.NodalGluing.AuxiliaryMarkedCurve I n N R`, and defines one step of the stabilization of
a marked nodal curve: the contraction of a component of genus zero that is a tail carrying at most
one mark, or a bridge carrying no mark.

The contracted curve has the components other than the contracted one, each with the topology and
the charts it has in the original curve; its gluing data and marks are those of Tau Ceti's
contractions. A step removes exactly one component, so iterated steps on a curve with finitely
many components end.

## Main definitions

* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.contractTail`: the curve with a tail contracted, on
  the gluing data `FlagPairData.deleteComponent` and the marks `Marking.contractTail`.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.contractBridge`: the curve with a bridge contracted,
  on the gluing data `FlagPairData.contractBridge` and the marks `Marking.contractBridge`.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.forgetAuxiliary`: the curve with its auxiliary marks
  forgotten, with labels `N ⊕ Empty`.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep C C'`: the curve `C'` is obtained from
  `C` by contracting a genus-zero tail carrying at most one mark, or a genus-zero bridge carrying
  no mark.

## Main results

* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.natCard_ι_add_one`: a step removes
  exactly one component.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.wellFounded_contractionStep`: there is no infinite
  sequence of steps through curves with finitely many components.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], for the contraction of tails and
  bridges, as cited in Tau Ceti's `NodalGluing/Contraction.lean`.
-/

public noncomputable section

open scoped ContDiff

universe u₁ u₂

namespace TauCeti.NodalGluing.AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

/-! ### Contracting a tail -/

section Tail

variable (C : AuxiliaryMarkedCurve I n N R) {v : C.ι} {p₀ : C.Flag × Bool}
  (htail : ∀ p, (flagPoint C.data p).1 = v ↔ p = p₀)
  (hm : {l | (C.marking.point l).1 = v}.Subsingleton)

/-- **Contracting a tail.** When the component `v` of `C` is a tail, carrying exactly the flag
point `p₀`, and carries at most one mark, this is the curve on the other components, with their
topologies and charts, the gluing data with `v` and its node deleted, and the marks of `C` with a
mark on `v` moved to the point where the tail was attached.

It is exposed so that other files see its components and flag pairs as those of Tau Ceti's
`FlagPairData.deleteComponent`, and can apply Tau Ceti's lemmas about these data to it. -/
@[expose, simps -isSimp X data marking]
def contractTail : AuxiliaryMarkedCurve I n N R where
  ι := {i // i ≠ v}
  Flag := {f : C.Flag // C.data.fst f ≠ v ∧ C.data.snd f ≠ v}
  X i := C.X i
  data := C.data.deleteComponent v
  marking := C.marking.contractTail htail hm

instance [Finite C.ι] : Finite (C.contractTail htail hm).ι :=
  Subtype.finite

/-- Contracting a tail removes exactly one component. -/
theorem natCard_ι_contractTail_add_one [Finite C.ι] :
    Nat.card (C.contractTail htail hm).ι + 1 = Nat.card C.ι :=
  Nat.card_subtype_ne_add_one v

/-- A mark on the contracted tail moves to the point where the tail was attached. -/
@[simp]
theorem marking_point_contractTail_of_fst_eq {l : N ⊕ R} (hl : (C.marking.point l).1 = v) :
    (C.contractTail htail hm).marking.point l = attachPoint C.data htail :=
  C.marking.point_contractTail_of_fst_eq htail hm hl

/-- A mark off the contracted tail stays where it is. -/
@[simp]
theorem sigmaMap_marking_point_contractTail_of_fst_ne {l : N ⊕ R}
    (hl : (C.marking.point l).1 ≠ v) :
    Sigma.map Subtype.val (fun _ ↦ id) ((C.contractTail htail hm).marking.point l) =
      C.marking.point l :=
  C.marking.sigmaMap_point_contractTail_of_fst_ne htail hm hl

/-- The flag points of the curve with a tail contracted are flag points of `C`. -/
@[simp]
theorem sigmaMap_flagPoint_data_contractTail (q : (C.contractTail htail hm).Flag × Bool) :
    Sigma.map Subtype.val (fun _ ↦ id) (flagPoint (C.contractTail htail hm).data q) =
      flagPoint C.data (q.1.val, q.2) :=
  sigmaMap_flagPoint_deleteComponent q

end Tail

/-! ### Contracting a bridge -/

section Bridge

variable (C : AuxiliaryMarkedCurve I n N R) {v : C.ι} {p : Fin 2 → C.Flag × Bool}
  (hbridge : ∀ q, (flagPoint C.data q).1 = v ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)
  (hm : ∀ l, (C.marking.point l).1 ≠ v)

/-- **Contracting a bridge.** When the component `v` of `C` is a bridge, carrying exactly the flag
points `p 0` and `p 1` of two different nodes, and carries no mark, this is the curve on the other
components, with their topologies and charts, the gluing data with `v` deleted and its two
attaching points glued to each other, and the marks of `C`.

It is exposed so that other files see its components and flag pairs as those of Tau Ceti's
`FlagPairData.contractBridge`, and can apply Tau Ceti's lemmas about these data to it. -/
@[expose, simps -isSimp X data marking]
def contractBridge : AuxiliaryMarkedCurve I n N R where
  ι := {i // i ≠ v}
  Flag := Option {f : C.Flag // C.data.fst f ≠ v ∧ C.data.snd f ≠ v}
  X i := C.X i
  data := C.data.contractBridge hbridge hp
  marking := C.marking.contractBridge hbridge hp hm

instance [Finite C.ι] : Finite (C.contractBridge hbridge hp hm).ι :=
  Subtype.finite

/-- Contracting a bridge removes exactly one component. -/
theorem natCard_ι_contractBridge_add_one [Finite C.ι] :
    Nat.card (C.contractBridge hbridge hp hm).ι + 1 = Nat.card C.ι :=
  Nat.card_subtype_ne_add_one v

/-- The marks of the curve with a bridge contracted are the marks of `C`, as points of the
components other than the bridge. -/
theorem marking_point_contractBridge (l : N ⊕ R) :
    (C.contractBridge hbridge hp hm).marking.point l =
      ⟨⟨(C.marking.point l).1, hm l⟩, (C.marking.point l).2⟩ :=
  C.marking.point_contractBridge hbridge hp hm l

/-- The marks of the curve with a bridge contracted are the marks of `C`. -/
@[simp]
theorem sigmaMap_marking_point_contractBridge (l : N ⊕ R) :
    Sigma.map Subtype.val (fun _ ↦ id) ((C.contractBridge hbridge hp hm).marking.point l) =
      C.marking.point l :=
  C.marking.sigmaMap_point_contractBridge hbridge hp hm l

/-- The flag points of the old nodes of the curve with a bridge contracted are flag points
of `C`. -/
@[simp]
theorem sigmaMap_flagPoint_data_contractBridge_some
    (f : {f : C.Flag // C.data.fst f ≠ v ∧ C.data.snd f ≠ v}) (b : Bool) :
    Sigma.map Subtype.val (fun _ ↦ id)
        (flagPoint (C.contractBridge hbridge hp hm).data (some f, b)) =
      flagPoint C.data (f.val, b) :=
  (congrArg (Sigma.map Subtype.val fun _ ↦ id)
    (flagPoint_selfClutch_some (m := bridgeAttachMarking C.data hbridge hp) f b)).trans
    (sigmaMap_flagPoint_deleteComponent (f, b))

/-- The first branch of the new node of the curve with a bridge contracted is the attaching point
`0` of the bridge. -/
@[simp]
theorem fstPoint_data_contractBridge_none :
    fstPoint (C.contractBridge hbridge hp hm).data none = bridgeAttachPoint C.data hbridge hp 0 :=
  fstPoint_selfClutch_none.trans (point_bridgeAttachMarking_inr hbridge hp 0)

/-- The second branch of the new node of the curve with a bridge contracted is the attaching
point `1` of the bridge. -/
@[simp]
theorem sndPoint_data_contractBridge_none :
    sndPoint (C.contractBridge hbridge hp hm).data none = bridgeAttachPoint C.data hbridge hp 1 :=
  sndPoint_selfClutch_none.trans (point_bridgeAttachMarking_inr hbridge hp 1)

end Bridge

/-! ### Forgetting the auxiliary marks -/

section Forget

variable (C : AuxiliaryMarkedCurve I n N R)

/-- **Forgetting the auxiliary marks.** The same curve with the distinguished marks of `C` only,
as a curve with no auxiliary label. -/
@[expose, simps -isSimp X data marking]
def forgetAuxiliary : AuxiliaryMarkedCurve I n N Empty where
  ι := C.ι
  Flag := C.Flag
  X := C.X
  data := C.data
  marking := C.marking.reindex ((Function.Embedding.refl N).sumMap Function.Embedding.ofIsEmpty)

/-- Forgetting the auxiliary marks keeps each distinguished mark. -/
@[simp]
theorem marking_point_forgetAuxiliary_inl (a : N) :
    C.forgetAuxiliary.marking.point (.inl a) = C.marking.point (.inl a) :=
  C.marking.point_reindex _ (Sum.inl a : N ⊕ Empty)

end Forget

/-! ### One step of the stabilization -/

/-- **One contraction step.** `ContractionStep C C'` says that `C'` is obtained from `C` by
contracting a component of genus zero that is a tail carrying at most one mark
(`AuxiliaryMarkedCurve.contractTail`), or a component of genus zero that is a bridge carrying no
mark (`AuxiliaryMarkedCurve.contractBridge`). The genus of a component is
`TauCeti.surfaceGenus`. -/
inductive ContractionStep :
    AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R → AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R → Prop
  /-- Contracting a tail of genus zero carrying at most one mark. -/
  | tail (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v : C.ι} {p₀ : C.Flag × Bool}
      (htail : ∀ p, (flagPoint C.data p).1 = v ↔ p = p₀)
      (hm : {l | (C.marking.point l).1 = v}.Subsingleton) (hg : surfaceGenus (C.X v) = 0) :
      ContractionStep C (C.contractTail htail hm)
  /-- Contracting a bridge of genus zero carrying no mark. -/
  | bridge (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v : C.ι}
      {p : Fin 2 → C.Flag × Bool} (hbridge : ∀ q, (flagPoint C.data q).1 = v ↔ q = p 0 ∨ q = p 1)
      (hp : (p 0).1 ≠ (p 1).1) (hm : ∀ l, (C.marking.point l).1 ≠ v)
      (hg : surfaceGenus (C.X v) = 0) :
      ContractionStep C (C.contractBridge hbridge hp hm)

variable {C C' : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R}

namespace ContractionStep

/-- A contraction step removes exactly one component. -/
theorem natCard_ι_add_one [Finite C.ι] (h : ContractionStep C C') :
    Nat.card C'.ι + 1 = Nat.card C.ι := by
  cases h with
  | tail => exact natCard_ι_contractTail_add_one ..
  | bridge => exact natCard_ι_contractBridge_add_one ..

/-- A contraction step from a curve with finitely many components gives a curve with finitely
many components. -/
theorem finite_ι [Finite C.ι] (h : ContractionStep C C') : Finite C'.ι := by
  cases h <;> infer_instance

/-- A contraction step from a curve with finitely many components lowers the number of
components. -/
theorem natCard_ι_lt [Finite C.ι] (h : ContractionStep C C') : Nat.card C'.ι < Nat.card C.ι := by
  have := h.natCard_ι_add_one
  omega

end ContractionStep

/-- **Iterated contraction steps end.** There is no infinite sequence of contraction steps
`C₀ → C₁ → C₂ → ⋯` through curves with finitely many components: the converse of the step
relation, restricted to steps out of curves with finitely many components, is well founded. -/
theorem wellFounded_contractionStep :
    WellFounded fun C' C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R ↦
      ContractionStep C C' ∧ Finite C.ι :=
  Subrelation.wf (fun {_ _} h ↦ haveI := h.2; h.1.natCard_ι_lt)
    (InvImage.wf (fun C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R ↦ Nat.card C.ι)
      wellFounded_lt)

end TauCeti.NodalGluing.AuxiliaryMarkedCurve

end
