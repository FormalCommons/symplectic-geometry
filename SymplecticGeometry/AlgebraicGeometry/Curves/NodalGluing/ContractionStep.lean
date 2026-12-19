/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Contraction
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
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
many components end. On dual graphs, a step is a stabilization step of Tau Ceti's
`DualGraph/Contraction.lean`, up to isomorphism, and a curve admits a step exactly when its dual
graph admits one.

Two steps that contract the same component give isomorphic curves: two tail contractions of one
component are equal, and two bridge contractions of one component, which may list its two nodes
in either order, are isomorphic by the identity of the normalization, an arrow built with
`TauCeti.NodalGluing.AuxiliaryIso.ofMatching`. No component is both a tail and a bridge. This is
the case of the diamond of two steps in which both steps contract the same component.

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
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.contractBridgeCongr`: the arrow between two
  contractions of the same bridge, the identity on the normalization.

## Main results

* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.natCard_ι_add_one`: a step removes
  exactly one component.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.wellFounded_contractionStep`: there is no infinite
  sequence of steps through curves with finitely many components.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_forall_not`: from
  a curve with finitely many components, iterated steps reach a curve that admits no step. The
  proof adapts Tau Ceti's
  `TauCeti.DualGraph.exists_reflTransGen_labelledStabilizationStep_forall_not`, by well-founded
  induction along `wellFounded_contractionStep` in place of induction on the number of vertices.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.exists_stabilizationStep_iso`: a step
  gives a `TauCeti.DualGraph.StabilizationStep` of the dual graph, labelled by the genera of the
  components, to a graph isomorphic to the dual graph of the contracted curve. The graph is Tau
  Ceti's contraction of the dual graph, through `dualGraphContractTailIso` and
  `dualGraphContractBridgeIso`.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_contractionStep_iff`: a curve admits a step
  exactly when its dual graph admits a stabilization step. The translation of rational tails and
  bridges of the dual graph into tails and bridges of the curve is
  `TauCeti.NodalGluing.isRationalTail_dualGraph_iff` and
  `TauCeti.NodalGluing.isRationalBridge_dualGraph_iff`.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.contractTail_eq_contractTail`: two contractions of
  the same tail are equal.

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

It is exposed and reducible so that other files, and `simp`, see its components and flag pairs
as those of Tau Ceti's `FlagPairData.deleteComponent`, and apply Tau Ceti's lemmas about these
data to it. -/
@[expose, reducible, simps -isSimp X data marking]
def contractTail : AuxiliaryMarkedCurve I n N R where
  ι := {i // i ≠ v}
  Flag := {f : C.Flag // C.data.fst f ≠ v ∧ C.data.snd f ≠ v}
  X i := C.X i
  data := C.data.deleteComponent v
  marking := C.marking.contractTail htail hm

/-- Contracting a tail removes exactly one component. -/
theorem natCard_ι_contractTail_add_one [Finite C.ι] :
    Nat.card (C.contractTail htail hm).ι + 1 = Nat.card C.ι :=
  Nat.card_subtype_ne_add_one v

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

It is exposed and reducible so that other files, and `simp`, see its components and flag pairs
as those of Tau Ceti's `FlagPairData.contractBridge`, and apply Tau Ceti's lemmas about these
data to it. -/
@[expose, reducible, simps -isSimp X data marking]
def contractBridge : AuxiliaryMarkedCurve I n N R where
  ι := {i // i ≠ v}
  Flag := Option {f : C.Flag // C.data.fst f ≠ v ∧ C.data.snd f ≠ v}
  X i := C.X i
  data := C.data.contractBridge hbridge hp
  marking := C.marking.contractBridge hbridge hp hm

/-- Contracting a bridge removes exactly one component. -/
theorem natCard_ι_contractBridge_add_one [Finite C.ι] :
    Nat.card (C.contractBridge hbridge hp hm).ι + 1 = Nat.card C.ι :=
  Nat.card_subtype_ne_add_one v

end Bridge

/-! ### Two contractions of the same component -/

section SameComponent

variable (C : AuxiliaryMarkedCurve I n N R) {v : C.ι}

/-- **No component is both a tail and a bridge**: a tail carries a single flag point, and a bridge
two flag points of different nodes. -/
theorem _root_.TauCeti.NodalGluing.false_of_tail_of_bridge {ι Flag : Type*} {X : ι → Type*}
    {d : FlagPairData ι Flag X} {v : ι} {p₀ : Flag × Bool} {p : Fin 2 → Flag × Bool}
    (htail : ∀ q, (flagPoint d q).1 = v ↔ q = p₀)
    (hbridge : ∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1) :
    False :=
  hp <| congrArg Prod.fst <| ((htail _).mp ((hbridge _).mpr (.inl rfl))).trans
    ((htail _).mp ((hbridge _).mpr (.inr rfl))).symm

/-- **The attaching points of a bridge do not depend on the order of its nodes.** If `p` and `p'`
list the flag points of the same bridge, each attaching point for `p` is an attaching point for
`p'`. -/
theorem _root_.TauCeti.NodalGluing.exists_bridgeAttachPoint_eq {ι Flag : Type*} {X : ι → Type*}
    {d : FlagPairData ι Flag X} {v : ι} {p p' : Fin 2 → Flag × Bool}
    (hbridge : ∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)
    (hbridge' : ∀ q, (flagPoint d q).1 = v ↔ q = p' 0 ∨ q = p' 1) (hp' : (p' 0).1 ≠ (p' 1).1)
    (k : Fin 2) : ∃ k', bridgeAttachPoint d hbridge hp k = bridgeAttachPoint d hbridge' hp' k' := by
  have hk : (flagPoint d (p k)).1 = v := (hbridge _).mpr (by fin_cases k <;> simp)
  have hinj : Function.Injective
      (Sigma.map (Subtype.val : {i // i ≠ v} → ι) fun i ↦ (id : X i → X i)) :=
    Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id
  rcases (hbridge' _).mp hk with h | h
  · exact ⟨0, hinj (by rw [sigmaMap_bridgeAttachPoint, sigmaMap_bridgeAttachPoint, h])⟩
  · exact ⟨1, hinj (by rw [sigmaMap_bridgeAttachPoint, sigmaMap_bridgeAttachPoint, h])⟩

/-- **Two tail contractions of the same component are equal.** A tail carries a single flag
point, so the flag point of the contraction is determined by the component. -/
theorem contractTail_eq_contractTail {p₀ p₀' : C.Flag × Bool}
    (htail : ∀ p, (flagPoint C.data p).1 = v ↔ p = p₀)
    (htail' : ∀ p, (flagPoint C.data p).1 = v ↔ p = p₀')
    (hm hm' : {l | (C.marking.point l).1 = v}.Subsingleton) :
    C.contractTail htail hm = C.contractTail htail' hm' := by
  obtain rfl : p₀ = p₀' := (htail' p₀).mp ((htail p₀).mpr rfl)
  rfl

variable {p p' : Fin 2 → C.Flag × Bool}
  (hbridge : ∀ q, (flagPoint C.data q).1 = v ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)
  (hbridge' : ∀ q, (flagPoint C.data q).1 = v ↔ q = p' 0 ∨ q = p' 1) (hp' : (p' 0).1 ≠ (p' 1).1)
  (hm : ∀ l, (C.marking.point l).1 ≠ v)

/-- **Two bridge contractions of the same component are isomorphic.** When `p` and `p'` list the
two flag points of the same bridge, possibly in the other order (`p' = p ∘ Fin.rev`), the two
contracted curves have the same components and marks, and their new nodes join the same two
points. The arrow is the identity on the normalization, with the identity permutation of the
auxiliary labels, built by `TauCeti.NodalGluing.AuxiliaryIso.ofMatching`; as an arrow of
`unorderedAuxiliaryIsomorphismGroupoid`, it goes from the first contracted curve to the second. -/
def contractBridgeCongr :
    AuxiliaryIso I n (C.contractBridge hbridge hp hm).marking
      (C.contractBridge hbridge' hp' hm).marking :=
  AuxiliaryIso.ofMatching (Equiv.refl _) (fun i ↦ Diffeomorph.refl I (C.X i) n) (Equiv.refl _)
    (fun
      | (some f, b) => ⟨b, by simp⟩
      | (none, b) => by
        obtain ⟨k, hk⟩ : ∃ k, flagPoint (C.data.contractBridge hbridge hp) (none, b) =
            bridgeAttachPoint C.data hbridge' hp' k := by
          cases b
          · simpa using exists_bridgeAttachPoint_eq hbridge hp hbridge' hp' 0
          · simpa using exists_bridgeAttachPoint_eq hbridge hp hbridge' hp' 1
        fin_cases k
        · exact ⟨false, by simpa using hk⟩
        · exact ⟨true, by simpa using hk⟩)
    (Equiv.refl R) (fun _ ↦ by simp [Marking.point_contractBridge])
    (fun _ ↦ by simp [Marking.point_contractBridge])

/-- The arrow between two bridge contractions of the same component is the identity on the
normalization. -/
@[simp]
theorem contractBridgeCongr_apply (x : Σ i : {i // i ≠ v}, C.X i) :
    C.contractBridgeCongr hbridge hp hbridge' hp' hm x = x :=
  AuxiliaryIso.ofMatching_apply ..

/-- The arrow between two bridge contractions of the same component does not permute the
auxiliary labels. -/
@[simp]
theorem perm_contractBridgeCongr :
    (C.contractBridgeCongr hbridge hp hbridge' hp' hm).perm = Equiv.refl R :=
  AuxiliaryIso.perm_ofMatching ..

end SameComponent

/-! ### Forgetting the auxiliary marks -/

section Forget

variable (C : AuxiliaryMarkedCurve I n N R)

/-- **Forgetting the auxiliary marks.** The same curve with the distinguished marks of `C` only,
as a curve with no auxiliary label. It is reducible, so that `simp` applies Tau Ceti's lemmas
about `Marking.reindex` to its marks. -/
@[expose, reducible, simps -isSimp X data marking]
def forgetAuxiliary : AuxiliaryMarkedCurve I n N Empty where
  ι := C.ι
  Flag := C.Flag
  X := C.X
  data := C.data
  marking := C.marking.reindex ((Function.Embedding.refl N).sumMap Function.Embedding.ofIsEmpty)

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

/-- **Iterated contraction steps reach a curve admitting none.** From a curve with finitely many
components, contraction steps can be run until a curve is reached that admits no contraction
step. -/
theorem exists_reflTransGen_contractionStep_forall_not
    (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) [Finite C.ι] :
    ∃ C', Relation.ReflTransGen ContractionStep C C' ∧ ∀ C'', ¬ ContractionStep C' C'' := by
  -- The finiteness of the components goes into the motive: the induction runs along steps out of
  -- curves with finitely many components.
  revert ‹Finite C.ι›
  induction C using wellFounded_contractionStep.induction with
  | _ C ih =>
    intro hC
    by_cases hs : ∃ C', ContractionStep C C'
    · obtain ⟨C', h⟩ := hs
      have := h.finite_ι
      obtain ⟨D, hD, hDs⟩ := ih C' ⟨h, hC⟩
      exact ⟨D, .head h hD, hDs⟩
    · exact ⟨C, .refl, fun C' h ↦ hs ⟨C', h⟩⟩

end TauCeti.NodalGluing.AuxiliaryMarkedCurve

/-! ### Contraction steps and stabilization steps of the dual graph -/

namespace TauCeti.NodalGluing

section DualGraph

universe u

variable {ι Flag : Type u} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ConnectedSpace (X i)] {d : FlagPairData ι Flag X} [ConnectedSpace (GluedCurve d)]
  [Fintype ι] [DecidableEq ι] [Fintype Flag] [DecidableEq Flag] {L : Type*}
  (g : ι → ℕ) (m : Marking d L) {v : ι}

/-- The valence of a component in the dual graph is the number of flag points on it. -/
theorem valence_dualGraph_eq_ncard (v : ι) :
    (dualGraph g m).valence v = {q | (flagPoint d q).1 = v}.ncard := by
  rw [valence_dualGraph, flagPointSet_eq_range,
    Set.ncard_preimage_sigmaMk_range (flagPoint_injective d).injOn]

/-- A component has valence one in the dual graph exactly when it carries a single flag point,
that is, when it is a tail. -/
theorem valence_dualGraph_eq_one_iff :
    (dualGraph g m).valence v = 1 ↔ ∃ p₀, ∀ p, (flagPoint d p).1 = v ↔ p = p₀ := by
  simp [valence_dualGraph_eq_ncard, Set.ncard_eq_one, Set.ext_iff]

/-- A component has valence two and carries no loop in the dual graph exactly when it carries
exactly two flag points, of two different nodes, that is, when it is a bridge. -/
theorem valence_dualGraph_eq_two_and_forall_endpoint_one_ne_iff :
    ((dualGraph g m).valence v = 2 ∧
        ∀ f, (dualGraph g m).endpoint f 0 = v → (dualGraph g m).endpoint f 1 ≠ v) ↔
      ∃ p : Fin 2 → Flag × Bool,
        (∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) ∧ (p 0).1 ≠ (p 1).1 := by
  refine ⟨fun ⟨h2, hloop⟩ ↦ ?_, fun ⟨p, hbridge, hp⟩ ↦
    ⟨valence_dualGraph_of_bridge g m hbridge hp, forall_endpoint_one_ne_of_bridge g m hbridge hp⟩⟩
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp ((valence_dualGraph_eq_ncard g m v).symm.trans h2)
  have hq (q : Flag × Bool) : (flagPoint d q).1 = v ↔ q = a ∨ q = b := by
    simpa using Set.ext_iff.mp hs q
  refine ⟨![a, b], by simpa using hq, fun hf ↦ ?_⟩
  -- Two flag points of one node on `v` are its two branches, which would make it a loop.
  obtain ⟨f, x⟩ := a
  obtain ⟨f', y⟩ := b
  obtain rfl : f = f' := hf
  have hx := (hq (f, x)).mpr (.inl rfl)
  have hy := (hq (f, y)).mpr (.inr rfl)
  refine hloop f ?_ ?_ <;> cases x <;> cases y <;>
    simp_all [fstPoint_def, sndPoint_def]

/-- A component is a rational tail of the dual graph exactly when its genus label is zero and it
is a tail, carrying a single flag point. -/
theorem isRationalTail_dualGraph_iff :
    (dualGraph g m).IsRationalTail v ↔ g v = 0 ∧ ∃ p₀, ∀ p, (flagPoint d p).1 = v ↔ p = p₀ := by
  rw [DualGraph.isRationalTail_iff, genus_dualGraph, valence_dualGraph_eq_one_iff]

/-- A component is a rational bridge of the dual graph exactly when its genus label is zero and it
is a bridge, carrying exactly two flag points, of two different nodes. -/
theorem isRationalBridge_dualGraph_iff :
    (dualGraph g m).IsRationalBridge v ↔ g v = 0 ∧ ∃ p : Fin 2 → Flag × Bool,
      (∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) ∧ (p 0).1 ≠ (p 1).1 := by
  rw [DualGraph.isRationalBridge_iff, genus_dualGraph,
    ← valence_dualGraph_eq_two_and_forall_endpoint_one_ne_iff]

/-- A component carries at most one marking of the dual graph exactly when it carries at most one
mark. -/
theorem numMarkings_dualGraph_le_one_iff [Fintype L] :
    (dualGraph g m).numMarkings v ≤ 1 ↔ {l | (m.point l).1 = v}.Subsingleton := by
  simp [DualGraph.numMarkings_def, Finset.card_le_one, Set.Subsingleton]

/-- **Contracting a tail of genus label zero is a stabilization step of the dual graph**, when the
tail carries at most one mark. -/
theorem stabilizationStep_dualGraph_contractTail [Fintype L] {p₀ : Flag × Bool}
    (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) (hm : {l | (m.point l).1 = v}.Subsingleton)
    (hg : g v = 0) :
    (dualGraph g m).StabilizationStep
      ((dualGraph g m).contractTail (valence_dualGraph_of_tail g m htail)) :=
  .contractTail _ ((isRationalTail_dualGraph_iff g m).mpr ⟨hg, _, htail⟩)
    ((numMarkings_dualGraph_le_one_iff g m).mpr hm)

/-- **Contracting a bridge of genus label zero is a stabilization step of the dual graph**, when
the bridge carries no mark. -/
theorem stabilizationStep_dualGraph_contractBridge [Fintype L] {p : Fin 2 → Flag × Bool}
    (hbridge : ∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)
    (hm : ∀ l, (m.point l).1 ≠ v) (hg : g v = 0) :
    (dualGraph g m).StabilizationStep
      ((dualGraph g m).contractBridge (valence_dualGraph_of_bridge g m hbridge hp)
        (forall_endpoint_one_ne_of_bridge g m hbridge hp) hm) :=
  .contractBridge _ ((isRationalBridge_dualGraph_iff g m).mpr ⟨hg, p, hbridge, hp⟩) hm

end DualGraph

namespace AuxiliaryMarkedCurve

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*} [Fintype N] [Fintype R] {C C' : AuxiliaryMarkedCurve.{u, u, 0} I n N R}
  [∀ i, ConnectedSpace (C.X i)] [ConnectedSpace (GluedCurve C.data)]
  [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag] [DecidableEq C.Flag]

/-- **A contraction step is a stabilization step of the dual graph.** If `C'` is obtained from `C`
by a contraction step, then the dual graph of `C`, with the genera `TauCeti.surfaceGenus` of the
components as labels, has a stabilization step to a graph `G` isomorphic to the dual graph of
`C'`. -/
theorem ContractionStep.exists_stabilizationStep_iso
    [∀ i, ConnectedSpace (C'.X i)] [ConnectedSpace (GluedCurve C'.data)]
    [Fintype C'.ι] [DecidableEq C'.ι] [Fintype C'.Flag] [DecidableEq C'.Flag]
    (h : ContractionStep C C') :
    ∃ G, (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).StabilizationStep G ∧
      Nonempty ((dualGraph (fun i ↦ surfaceGenus (C'.X i)) C'.marking).Iso G) := by
  -- `G` is the contracted dual graph, and the isomorphism is Tau Ceti's comparison. The instances
  -- on `C'` agree with those that the comparison uses, as instances of subsingleton classes, and
  -- `convert` leaves only the genus labels of the remaining components.
  cases h with
  | tail htail hm hg =>
    refine ⟨_,
      stabilizationStep_dualGraph_contractTail (fun i ↦ surfaceGenus (C.X i)) _ htail hm hg, ?_⟩
    convert (⟨dualGraphContractTailIso _ _ htail hm⟩ : Nonempty (DualGraph.Iso _ _))
    simp only [contractTail_X]
  | bridge hbridge hp hm hg =>
    refine ⟨_,
      stabilizationStep_dualGraph_contractBridge (fun i ↦ surfaceGenus (C.X i)) _ hbridge hp hm hg,
      ?_⟩
    convert (⟨dualGraphContractBridgeIso _ _ hbridge hp hm⟩ : Nonempty (DualGraph.Iso _ _))
    simp only [contractBridge_X]

/-- **A curve admits a contraction step exactly when its dual graph admits a stabilization
step.** The dual graph has the genera `TauCeti.surfaceGenus` of the components as labels; a
rational tail of it carrying at most one marking is a component of genus zero that is a tail
carrying at most one mark, and an unmarked rational bridge is a component of genus zero that is a
bridge carrying no mark. -/
theorem exists_contractionStep_iff :
    (∃ C', ContractionStep C C') ↔
      ∃ G, (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).StabilizationStep G := by
  refine ⟨fun ⟨C', h⟩ ↦ ?_, fun ⟨G, hG⟩ ↦ ?_⟩
  · cases h with
    | tail htail hm hg =>
      exact ⟨_, stabilizationStep_dualGraph_contractTail (fun i ↦ surfaceGenus (C.X i)) _ htail
        hm hg⟩
    | bridge hbridge hp hm hg =>
      exact ⟨_, stabilizationStep_dualGraph_contractBridge (fun i ↦ surfaceGenus (C.X i)) _ hbridge
        hp hm hg⟩
  · cases hG with
    | contractTail hv hm =>
      obtain ⟨hg, p₀, htail⟩ := (isRationalTail_dualGraph_iff _ _).mp hv
      exact ⟨_, .tail C htail ((numMarkings_dualGraph_le_one_iff _ _).mp hm) hg⟩
    | contractBridge hv hm =>
      obtain ⟨hg, p, hbridge, hp⟩ := (isRationalBridge_dualGraph_iff _ _).mp hv
      exact ⟨_, .bridge C hbridge hp hm hg⟩

end AuxiliaryMarkedCurve

end TauCeti.NodalGluing

end
