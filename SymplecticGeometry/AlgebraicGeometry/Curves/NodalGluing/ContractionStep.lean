/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Sigma
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Contraction
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import SymplecticGeometry.Data.Sigma.Basic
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

Steps can be carried along isomorphisms of curves whose components are connected. An isomorphism
restricts to the components other than a given one, and carries a tail or a bridge, its attaching
points and the marks on it to a tail or a bridge of the image, with the same genus, by
`Iso.componentDiffeomorph`. This is the curve version of Tau Ceti's
`TauCeti.DualGraph.LabelledStabilizationStep.exists_iso`, whose case split on tails and bridges the
proof follows.

A step is stated with `Marking.IsContractibleTail` or `Marking.IsUnmarkedBridge`, and contracts at
the flag points that these choose. Two steps that contract the same component therefore give the
same curve. A tail contracted at any listing of its flag point gives the same curve as at the
chosen one, and a bridge contracted with its two nodes listed in either order gives a curve
isomorphic to it by the identity of the normalization, an arrow built with
`TauCeti.NodalGluing.AuxiliaryIso.ofMatching`; so these contractions are steps, up to that arrow
for bridges. No component is both a tail and a bridge.

## Main definitions

* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.contractTail`: the curve with a tail contracted, on
  the gluing data `FlagPairData.deleteComponent` and the marks `Marking.contractTail`.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.contractBridge`: the curve with a bridge contracted,
  on the gluing data `FlagPairData.contractBridge` and the marks `Marking.contractBridge`.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.forgetAuxiliary`: the curve with its auxiliary marks
  forgotten, with labels `N ⊕ R'` for an empty type `R'`. An arrow of curves gives an arrow of
  the curves with the auxiliary marks forgotten
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.forgetAuxiliaryHom`).
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep C C'`: the curve `C'` is obtained from
  `C` by contracting a genus-zero tail carrying at most one mark, or a genus-zero bridge carrying
  no mark.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.stabilize`: a chosen curve reached from a curve, with
  its auxiliary marks forgotten, by contraction steps, and admitting no further step
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.reflTransGen_contractionStep_stabilize`,
  `TauCeti.NodalGluing.AuxiliaryMarkedCurve.not_contractionStep_stabilize`).
* `TauCeti.NodalGluing.Marking.IsContractibleTail`, `TauCeti.NodalGluing.Marking.IsUnmarkedBridge`:
  a component is a tail with at most one mark, or a bridge of two different nodes with no mark;
  the chosen flag points of `IsContractibleTail.flag` and `IsUnmarkedBridge.flags` give the
  hypotheses of Tau Ceti's `Marking.contractTail` and `Marking.contractBridge`.
* `TauCeti.NodalGluing.Iso.deleteComponent`: the restriction of an isomorphism to the components
  other than `v`, between the data `FlagPairData.deleteComponent`, whose diffeomorphism is
  `Iso.deleteComponentDiffeomorph`, the `Diffeomorph.sigmaCongr` of the restricted component map
  and the restrictions `Iso.componentDiffeomorph` (`Iso.toDiffeomorph_deleteComponent`,
  `Iso.sigmaMap_deleteComponentDiffeomorph_apply`). It acts on components, nodes
  and branches as the isomorphism does (`Iso.coe_vertexEquiv_deleteComponent_apply`,
  `Iso.coe_edgeEquiv_deleteComponent_apply`, `Iso.prodMap_branchEquiv_deleteComponent_apply`).
* `TauCeti.NodalGluing.Iso.contractBridge`: the restriction of an isomorphism to the curves with a
  bridge and its image contracted, between the data `FlagPairData.contractBridge`. It acts on
  components and old nodes as `Iso.deleteComponent` does, and carries the new node to the new
  node (`Iso.edgeEquiv_contractBridge_none`).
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
  With the conditions on marks, these are
  `TauCeti.NodalGluing.isRationalTail_dualGraph_and_numMarkings_le_one_iff` and
  `TauCeti.NodalGluing.isRationalBridge_dualGraph_and_forall_marking_ne_iff`, in terms of
  `Marking.IsContractibleTail` and `Marking.IsUnmarkedBridge`.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.exists_iso`: if `C` has a step to `C'`
  and `e : C ⟶ D` is an arrow of the groupoid `unorderedAuxiliaryIsomorphismGroupoid` between
  curves whose components are connected, then `D` has a step to a curve `D'` with an arrow
  `C' ⟶ D'`. Hence isomorphic curves admit steps together
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_contractionStep_congr`), and admit none
  together (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.forall_not_contractionStep_congr`).
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_iso`: the same for
  a chain of steps, which keeps the components connected
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.connectedSpace`). The proof adapts
  Tau Ceti's `TauCeti.DualGraph.exists_reflTransGen_labelledStabilizationStep_iso`
  (`DualGraph/Iso.lean`), by the same induction along the chain, from labelled dual graphs to
  curves.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.contractTail_eq_contractTail`: a contraction of a
  tail at its flag point is the contraction at the chosen flag point. Hence it is a step
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.of_contractTail`), and a contraction
  of a bridge with its nodes in a given order has an arrow to a step
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.exists_contractBridge_iso`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], for the contraction of tails and
  bridges, as cited in Tau Ceti's `NodalGluing/Contraction.lean`.
-/

public noncomputable section

open scoped ContDiff Manifold

universe u₁ u₂

namespace TauCeti.NodalGluing

/-! ### Tails and bridges to contract -/

section TailBridge

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}

namespace Marking

/-- A component `v` of a marked nodal curve is a **tail with at most one mark** when exactly one
flag point lies on `v` and at most one mark does. These are the hypotheses under which Tau Ceti's
`TauCeti.NodalGluing.Marking.contractTail` contracts `v`. -/
structure IsContractibleTail (m : Marking d L) (v : ι) : Prop where
  /-- Exactly one flag point lies on `v`. -/
  exists_flagPoint_fst_eq_iff : ∃ p₀ : Flag × Bool, ∀ p, (flagPoint d p).1 = v ↔ p = p₀
  /-- At most one mark lies on `v`. -/
  subsingleton_marks : {l | (m.point l).1 = v}.Subsingleton

/-- A component `v` of a marked nodal curve is an **unmarked bridge** when exactly two flag
points lie on `v`, of two different nodes, and no mark does. These are the hypotheses under which
Tau Ceti's `TauCeti.NodalGluing.Marking.contractBridge` contracts `v`. -/
structure IsUnmarkedBridge (m : Marking d L) (v : ι) : Prop where
  /-- Exactly two flag points lie on `v`, and they belong to two different nodes. -/
  exists_flagPoint_fst_eq_iff : ∃ p : Fin 2 → Flag × Bool,
    (∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) ∧ (p 0).1 ≠ (p 1).1
  /-- No mark lies on `v`. -/
  point_fst_ne : ∀ l, (m.point l).1 ≠ v

variable {m : Marking d L} {v : ι}

/-- Unfolding `TauCeti.NodalGluing.Marking.IsContractibleTail`. -/
theorem isContractibleTail_iff : m.IsContractibleTail v ↔
    (∃ p₀ : Flag × Bool, ∀ p, (flagPoint d p).1 = v ↔ p = p₀) ∧
      {l | (m.point l).1 = v}.Subsingleton :=
  ⟨fun h ↦ ⟨h.exists_flagPoint_fst_eq_iff, h.subsingleton_marks⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Unfolding `TauCeti.NodalGluing.Marking.IsUnmarkedBridge`. -/
theorem isUnmarkedBridge_iff : m.IsUnmarkedBridge v ↔
    (∃ p : Fin 2 → Flag × Bool,
      (∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) ∧ (p 0).1 ≠ (p 1).1) ∧
      ∀ l, (m.point l).1 ≠ v :=
  ⟨fun h ↦ ⟨h.exists_flagPoint_fst_eq_iff, h.point_fst_ne⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsContractibleTail

/-- The flag point on a tail with at most one mark. -/
def flag (h : m.IsContractibleTail v) : Flag × Bool :=
  h.exists_flagPoint_fst_eq_iff.choose

/-- The flag points on a tail with at most one mark are its chosen flag point `h.flag`: this is
the hypothesis on flag points of `TauCeti.NodalGluing.Marking.contractTail`. -/
theorem flagPoint_fst_eq_iff (h : m.IsContractibleTail v) (p : Flag × Bool) :
    (flagPoint d p).1 = v ↔ p = h.flag :=
  h.exists_flagPoint_fst_eq_iff.choose_spec p

end IsContractibleTail

namespace IsUnmarkedBridge

/-- The two flag points on an unmarked bridge. -/
def flags (h : m.IsUnmarkedBridge v) : Fin 2 → Flag × Bool :=
  h.exists_flagPoint_fst_eq_iff.choose

/-- The flag points on an unmarked bridge are its two chosen flag points `h.flags 0` and
`h.flags 1`: this is the first hypothesis on flag points of
`TauCeti.NodalGluing.Marking.contractBridge`. -/
theorem flagPoint_fst_eq_iff (h : m.IsUnmarkedBridge v) (q : Flag × Bool) :
    (flagPoint d q).1 = v ↔ q = h.flags 0 ∨ q = h.flags 1 :=
  h.exists_flagPoint_fst_eq_iff.choose_spec.1 q

/-- The two chosen flag points of an unmarked bridge belong to two different nodes: this is the
second hypothesis on flag points of `TauCeti.NodalGluing.Marking.contractBridge`. -/
theorem fst_flags_zero_ne_fst_flags_one (h : m.IsUnmarkedBridge v) :
    (h.flags 0).1 ≠ (h.flags 1).1 :=
  h.exists_flagPoint_fst_eq_iff.choose_spec.2

end IsUnmarkedBridge

end Marking

end TailBridge

end TauCeti.NodalGluing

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
    Sigma.map_val_injective
  rcases (hbridge' _).mp hk with h | h
  · exact ⟨0, hinj (by rw [sigmaMap_bridgeAttachPoint, sigmaMap_bridgeAttachPoint, h])⟩
  · exact ⟨1, hinj (by rw [sigmaMap_bridgeAttachPoint, sigmaMap_bridgeAttachPoint, h])⟩

/-- **A tail contraction is the contraction at the chosen flag point.** A tail carries a single
flag point, so contracting `v` at any flag point `p₀` of it gives the contraction at the flag
point `hv.flag` chosen by `hv : C.marking.IsContractibleTail v`. -/
theorem contractTail_eq_contractTail (hv : C.marking.IsContractibleTail v) {p₀ : C.Flag × Bool}
    (htail : ∀ p, (flagPoint C.data p).1 = v ↔ p = p₀) :
    C.contractTail htail hv.subsingleton_marks =
      C.contractTail hv.flagPoint_fst_eq_iff hv.subsingleton_marks := by
  obtain rfl : p₀ = hv.flag := (hv.flagPoint_fst_eq_iff p₀).mp ((htail p₀).mpr rfl)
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

variable (C : AuxiliaryMarkedCurve I n N R) (R' : Type*) [IsEmpty R']

/-- **Forgetting the auxiliary marks.** The same curve with the distinguished marks of `C` only,
as a curve whose type `R'` of auxiliary labels is empty. It is reducible, so that `simp` applies
Tau Ceti's lemmas about `Marking.reindex` to its marks. -/
@[expose, reducible, simps -isSimp X data marking]
def forgetAuxiliary : AuxiliaryMarkedCurve I n N R' where
  ι := C.ι
  Flag := C.Flag
  X := C.X
  data := C.data
  marking := C.marking.reindex ((Function.Embedding.refl N).sumMap Function.Embedding.ofIsEmpty)

variable {C C' : AuxiliaryMarkedCurve I n N R} {R'}

/-- **An arrow of curves after forgetting the auxiliary marks.** An arrow `C ⟶ C'` of the groupoid
`unorderedAuxiliaryIsomorphismGroupoid` fixes the distinguished marks, so its isomorphism of nodal
curves is an arrow between the curves with the auxiliary marks forgotten. -/
def forgetAuxiliaryHom (e : C ⟶ C') : C.forgetAuxiliary R' ⟶ C'.forgetAuxiliary R' where
  toIso := e.toIso
  perm := Equiv.refl R'
  apply_inl' a := by simp [Marking.point_reindex, e.apply_inl a]
  apply_inr' j := isEmptyElim j

/-- The arrow after forgetting the auxiliary marks has the same isomorphism of nodal curves. -/
@[simp]
theorem toIso_forgetAuxiliaryHom (e : C ⟶ C') :
    (forgetAuxiliaryHom (R' := R') e).toIso = e.toIso :=
  (rfl)

/-- The arrow after forgetting the auxiliary marks acts on the normalization as the arrow does. -/
-- The arrows `C ⟶ C'` have no coercion to functions of their own, so the statement names the type
-- `AuxiliaryIso` of the coercion. Its marks are written as `Marking.reindex`, which is what the
-- reducible `forgetAuxiliary` unfolds to: written as `(C.forgetAuxiliary R').marking`, the key of
-- the lemma for `simp` holds the unfolded structure and matches no goal.
@[simp]
theorem forgetAuxiliaryHom_apply (e : C ⟶ C') (x : Σ i, C.X i) :
    DFunLike.coe (F := AuxiliaryIso I n
        (C.marking.reindex ((Function.Embedding.refl N).sumMap (.ofIsEmpty (α := R'))))
        (C'.marking.reindex ((Function.Embedding.refl N).sumMap (.ofIsEmpty (α := R')))))
        (forgetAuxiliaryHom e) x =
      DFunLike.coe (F := AuxiliaryIso I n C.marking C'.marking) e x :=
  (rfl)

example (e : C ⟶ C') (x : Σ i, C.X i) :
    DFunLike.coe (F := AuxiliaryIso I n (C.forgetAuxiliary R').marking
        (C'.forgetAuxiliary R').marking) (forgetAuxiliaryHom e) x =
      DFunLike.coe (F := AuxiliaryIso I n C.marking C'.marking) e x := by
  simp

/-- The arrow after forgetting the auxiliary marks does not permute the auxiliary labels. -/
@[simp]
theorem perm_forgetAuxiliaryHom (e : C ⟶ C') :
    (forgetAuxiliaryHom (R' := R') e).perm = Equiv.refl R' :=
  (rfl)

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
  | tail (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v : C.ι}
      (hv : C.marking.IsContractibleTail v) (hg : surfaceGenus (C.X v) = 0) :
      ContractionStep C (C.contractTail hv.flagPoint_fst_eq_iff hv.subsingleton_marks)
  /-- Contracting a bridge of genus zero carrying no mark. -/
  | bridge (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v : C.ι}
      (hv : C.marking.IsUnmarkedBridge v) (hg : surfaceGenus (C.X v) = 0) :
      ContractionStep C
        (C.contractBridge hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one
          hv.point_fst_ne)

variable {C C' : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R}

namespace ContractionStep

/-- **Contracting a tail at a given flag point is a contraction step.** The contraction of a tail
of genus zero carrying at most one mark, at its flag point `p₀`, is the contraction at the flag
point that `ContractionStep.tail` chooses (`AuxiliaryMarkedCurve.contractTail_eq_contractTail`). -/
theorem of_contractTail (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v : C.ι}
    {p₀ : C.Flag × Bool} (htail : ∀ p, (flagPoint C.data p).1 = v ↔ p = p₀)
    (hm : {l | (C.marking.point l).1 = v}.Subsingleton) (hg : surfaceGenus (C.X v) = 0) :
    ContractionStep C (C.contractTail htail hm) := by
  rw [C.contractTail_eq_contractTail ⟨⟨p₀, htail⟩, hm⟩ htail]
  exact .tail C _ hg

/-- **Contracting a bridge in a given order of its nodes is a contraction step, up to an
arrow.** The contraction of a bridge of genus zero carrying no mark, with its flag points listed
as `p`, has an arrow, the identity on the normalization (`contractBridgeCongr`), to the
contraction that `ContractionStep.bridge` makes with the chosen flag points. -/
theorem exists_contractBridge_iso (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) {v : C.ι}
    {p : Fin 2 → C.Flag × Bool} (hbridge : ∀ q, (flagPoint C.data q).1 = v ↔ q = p 0 ∨ q = p 1)
    (hp : (p 0).1 ≠ (p 1).1) (hm : ∀ l, (C.marking.point l).1 ≠ v)
    (hg : surfaceGenus (C.X v) = 0) :
    ∃ C', ContractionStep C C' ∧ Nonempty (C.contractBridge hbridge hp hm ⟶ C') :=
  ⟨_, .bridge C ⟨⟨p, hbridge, hp⟩, hm⟩ hg, ⟨C.contractBridgeCongr hbridge hp _ _ hm⟩⟩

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

/-! ### Stabilization -/

section Stabilize

variable (R' : Type*) [IsEmpty R'] (C : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R) [Finite C.ι]

/-- **The stabilization of a curve.** Forget the auxiliary marks of `C`, with the empty type `R'`
of auxiliary labels (`AuxiliaryMarkedCurve.forgetAuxiliary`), and contract genus-zero tails
carrying at most one mark and genus-zero bridges carrying no mark until no contraction step
applies (`AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_forall_not`). The result is a
chosen such curve. -/
def stabilize : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R' :=
  (C.forgetAuxiliary R').exists_reflTransGen_contractionStep_forall_not.choose

/-- The stabilization of `C` is reached from `C`, with its auxiliary marks forgotten, by finitely
many contraction steps. -/
theorem reflTransGen_contractionStep_stabilize :
    Relation.ReflTransGen ContractionStep (C.forgetAuxiliary R') (C.stabilize R') :=
  (C.forgetAuxiliary R').exists_reflTransGen_contractionStep_forall_not.choose_spec.1

/-- The stabilization of `C` admits no contraction step. -/
theorem not_contractionStep_stabilize (D : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R') :
    ¬ ContractionStep (C.stabilize R') D :=
  (C.forgetAuxiliary R').exists_reflTransGen_contractionStep_forall_not.choose_spec.2 D

end Stabilize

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

/-- A component is a rational tail of the dual graph with at most one marking exactly when its
genus label is zero and it is a tail with at most one mark. -/
theorem isRationalTail_dualGraph_and_numMarkings_le_one_iff [Fintype L] :
    ((dualGraph g m).IsRationalTail v ∧ (dualGraph g m).numMarkings v ≤ 1) ↔
      g v = 0 ∧ m.IsContractibleTail v := by
  rw [isRationalTail_dualGraph_iff, numMarkings_dualGraph_le_one_iff,
    Marking.isContractibleTail_iff, and_assoc]

/-- A component is a rational bridge of the dual graph carrying no marking exactly when its genus
label is zero and it is an unmarked bridge. -/
theorem isRationalBridge_dualGraph_and_forall_marking_ne_iff :
    ((dualGraph g m).IsRationalBridge v ∧ ∀ l, (dualGraph g m).marking l ≠ v) ↔
      g v = 0 ∧ m.IsUnmarkedBridge v := by
  rw [isRationalBridge_dualGraph_iff, Marking.isUnmarkedBridge_iff, and_assoc]

/-- **Contracting a tail of genus label zero is a stabilization step of the dual graph**, when the
tail carries at most one mark. -/
theorem stabilizationStep_dualGraph_contractTail [Fintype L] (hv : m.IsContractibleTail v)
    (hg : g v = 0) :
    (dualGraph g m).StabilizationStep
      ((dualGraph g m).contractTail (valence_dualGraph_of_tail g m hv.flagPoint_fst_eq_iff)) :=
  .contractTail _ ((isRationalTail_dualGraph_and_numMarkings_le_one_iff g m).mpr ⟨hg, hv⟩).1
    ((isRationalTail_dualGraph_and_numMarkings_le_one_iff g m).mpr ⟨hg, hv⟩).2

/-- **Contracting a bridge of genus label zero is a stabilization step of the dual graph**, when
the bridge carries no mark. -/
theorem stabilizationStep_dualGraph_contractBridge [Fintype L] (hv : m.IsUnmarkedBridge v)
    (hg : g v = 0) :
    (dualGraph g m).StabilizationStep
      ((dualGraph g m).contractBridge
        (valence_dualGraph_of_bridge g m hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one)
        (forall_endpoint_one_ne_of_bridge g m hv.flagPoint_fst_eq_iff
          hv.fst_flags_zero_ne_fst_flags_one) hv.point_fst_ne) :=
  .contractBridge _ ((isRationalBridge_dualGraph_and_forall_marking_ne_iff g m).mpr ⟨hg, hv⟩).1
    hv.point_fst_ne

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
  | tail hv hg =>
    refine ⟨_, stabilizationStep_dualGraph_contractTail (fun i ↦ surfaceGenus (C.X i)) _ hv hg, ?_⟩
    convert (⟨dualGraphContractTailIso _ _ hv.flagPoint_fst_eq_iff hv.subsingleton_marks⟩ :
      Nonempty (DualGraph.Iso _ _))
    simp only [contractTail_X]
  | bridge hv hg =>
    refine ⟨_, stabilizationStep_dualGraph_contractBridge (fun i ↦ surfaceGenus (C.X i)) _ hv hg,
      ?_⟩
    convert (⟨dualGraphContractBridgeIso _ _ hv.flagPoint_fst_eq_iff
      hv.fst_flags_zero_ne_fst_flags_one hv.point_fst_ne⟩ : Nonempty (DualGraph.Iso _ _))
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
    | tail hv hg =>
      exact ⟨_, stabilizationStep_dualGraph_contractTail (fun i ↦ surfaceGenus (C.X i)) _ hv hg⟩
    | bridge hv hg =>
      exact ⟨_, stabilizationStep_dualGraph_contractBridge (fun i ↦ surfaceGenus (C.X i)) _ hv hg⟩
  · cases hG with
    | contractTail hv hm =>
      obtain ⟨hg, hv⟩ := (isRationalTail_dualGraph_and_numMarkings_le_one_iff _ _).mp ⟨hv, hm⟩
      exact ⟨_, .tail C hv hg⟩
    | contractBridge hv hm =>
      obtain ⟨hg, hv⟩ := (isRationalBridge_dualGraph_and_forall_marking_ne_iff _ _).mp ⟨hv, hm⟩
      exact ⟨_, .bridge C hv hg⟩

end AuxiliaryMarkedCurve

end TauCeti.NodalGluing

/-! ### Contraction steps along isomorphisms -/

namespace TauCeti.NodalGluing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}

namespace Iso

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, ConnectedSpace (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)] [∀ i, ConnectedSpace (X' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}

/-- The diffeomorphism of the disjoint unions of the components other than `v` and of those other
than `e.vertexEquiv v`, along the restricted component map, acting on each component by
`Iso.componentDiffeomorph`. -/
def deleteComponentDiffeomorph (e : Iso I n d d') (v : ι) :
    (Σ i : {i // i ≠ v}, X i) ≃ₘ^n⟮I, I⟯ Σ j : {j // j ≠ e.vertexEquiv v}, X' j :=
  Diffeomorph.sigmaCongr
    (e.vertexEquiv.subtypeEquiv (p := (· ≠ v)) (q := (· ≠ e.vertexEquiv v))
      fun _ ↦ e.vertexEquiv.injective.ne_iff.symm)
    fun i ↦ e.componentDiffeomorph i

/-- `Iso.deleteComponentDiffeomorph` is `Diffeomorph.sigmaCongr` of the restricted component map
and the diffeomorphisms `Iso.componentDiffeomorph`. -/
theorem deleteComponentDiffeomorph_def (e : Iso I n d d') (v : ι) :
    e.deleteComponentDiffeomorph v = Diffeomorph.sigmaCongr
      (e.vertexEquiv.subtypeEquiv (p := (· ≠ v)) (q := (· ≠ e.vertexEquiv v))
        fun _ ↦ e.vertexEquiv.injective.ne_iff.symm)
      fun i ↦ e.componentDiffeomorph i :=
  (rfl)

/-- The diffeomorphism `Iso.deleteComponentDiffeomorph` acts as the isomorphism, on the points of
the components other than `v`. -/
@[simp]
theorem sigmaMap_deleteComponentDiffeomorph_apply (e : Iso I n d d') (v : ι)
    (x : Σ i : {i // i ≠ v}, X i) :
    Sigma.map Subtype.val (fun _ ↦ id) (e.deleteComponentDiffeomorph v x) =
      e (Sigma.map Subtype.val (fun _ ↦ id) x) := by
  obtain ⟨i, y⟩ := x
  rw [deleteComponentDiffeomorph_def, Diffeomorph.sigmaMap_sigmaCongr_subtypeEquiv_apply,
    mk_componentDiffeomorph_apply, Sigma.map_mk, id_eq]

/-- **The restriction of an isomorphism to the other components.** An isomorphism `e` carries the
components other than `v` onto the components other than `e.vertexEquiv v`, and restricts to an
isomorphism of the curves with these components deleted, `FlagPairData.deleteComponent`. -/
def deleteComponent (e : Iso I n d d') (v : ι) :
    Iso I n (d.deleteComponent v) (d'.deleteComponent (e.vertexEquiv v)) where
  toDiffeomorph := e.deleteComponentDiffeomorph v
  flagRel_apply_iff' x y := by
    rw [flagRel_deleteComponent_iff, flagRel_deleteComponent_iff, ← e.flagRel_apply_iff,
      sigmaMap_deleteComponentDiffeomorph_apply, sigmaMap_deleteComponentDiffeomorph_apply]

variable (e : Iso I n d d') (v : ι)

/-- The diffeomorphism of the restriction of an isomorphism to the components other than `v` is
`Iso.deleteComponentDiffeomorph`. -/
theorem toDiffeomorph_deleteComponent :
    (e.deleteComponent v).toDiffeomorph = e.deleteComponentDiffeomorph v :=
  (rfl)

/-- The restriction of an isomorphism to the components other than `v` acts as the isomorphism,
on the points of these components. -/
@[simp]
theorem sigmaMap_deleteComponent_apply (x : Σ i : {i // i ≠ v}, X i) :
    Sigma.map Subtype.val (fun _ ↦ id) (e.deleteComponent v x) =
      e (Sigma.map Subtype.val (fun _ ↦ id) x) := by
  rw [← coe_toDiffeomorph, toDiffeomorph_deleteComponent,
    sigmaMap_deleteComponentDiffeomorph_apply]

/-- The restriction of an isomorphism to the components other than `v` sends `x` to `y` exactly
when the isomorphism sends `x` to `y`, as points of the whole normalizations. -/
theorem deleteComponent_apply_eq_iff (x : Σ i : {i // i ≠ v}, X i)
    (y : Σ j : {j // j ≠ e.vertexEquiv v}, X' j) :
    e.deleteComponent v x = y ↔
      e (Sigma.map Subtype.val (fun _ ↦ id) x) = Sigma.map Subtype.val (fun _ ↦ id) y := by
  rw [← sigmaMap_deleteComponent_apply,
    Sigma.map_val_injective.eq_iff]

/-- The restriction of an isomorphism to the components other than `v` carries a component to its
image under the isomorphism. -/
@[simp]
theorem coe_vertexEquiv_deleteComponent_apply (i : {i // i ≠ v}) :
    ((e.deleteComponent v).vertexEquiv i : ι') = e.vertexEquiv i := by
  have h := congrArg Sigma.fst
    (e.sigmaMap_deleteComponent_apply v ⟨i, Classical.arbitrary (X i)⟩)
  simp only [Sigma.map, fst_apply] at h
  exact h

/-- The restriction of an isomorphism to the components other than `v` acts as the isomorphism on
branches, as branches of the whole curves. -/
theorem prodMap_branchEquiv_deleteComponent_apply
    (p : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool) :
    Prod.map Subtype.val id ((e.deleteComponent v).branchEquiv p) =
      e.branchEquiv (Prod.map Subtype.val id p) := by
  have h := sigmaMap_flagPoint_deleteComponent ((e.deleteComponent v).branchEquiv p)
  rw [flagPoint_branchEquiv, sigmaMap_deleteComponent_apply, sigmaMap_flagPoint_deleteComponent]
    at h
  refine flagPoint_injective d' ?_
  rw [flagPoint_branchEquiv]
  exact h.symm

/-- The restriction of an isomorphism to the components other than `v` carries a branch to a
branch with the same index in its flag pair as the image of the branch under the isomorphism. -/
@[simp]
theorem snd_branchEquiv_deleteComponent_apply
    (p : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool) :
    ((e.deleteComponent v).branchEquiv p).2 = (e.branchEquiv (p.1.val, p.2)).2 :=
  congrArg Prod.snd (e.prodMap_branchEquiv_deleteComponent_apply v p)

/-- The restriction of an isomorphism to the components other than `v` carries a node to its image
under the isomorphism. -/
@[simp]
theorem coe_edgeEquiv_deleteComponent_apply (f : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v}) :
    ((e.deleteComponent v).edgeEquiv f : Flag') = e.edgeEquiv f := by
  rw [edgeEquiv_apply _ f false, edgeEquiv_apply _ _ false]
  exact congrArg Prod.fst (e.prodMap_branchEquiv_deleteComponent_apply v (f, false))

/-! #### Tails and bridges along an isomorphism -/

section Tail

variable {p₀ : Flag × Bool} (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀)
include htail

/-- **An isomorphism carries a tail to a tail.** If the component `v` carries exactly the flag
point `p₀`, then its image carries exactly the image of `p₀`. -/
theorem fst_flagPoint_eq_vertexEquiv_iff_of_tail (q : Flag' × Bool) :
    (flagPoint d' q).1 = e.vertexEquiv v ↔ q = e.branchEquiv p₀ := by
  obtain ⟨p, rfl⟩ := e.branchEquiv.surjective q
  rw [fst_flagPoint_branchEquiv, e.vertexEquiv.apply_eq_iff_eq, htail,
    e.branchEquiv.apply_eq_iff_eq]

/-- The restriction of an isomorphism to the components other than a tail carries the attaching
point of the tail to the attaching point of its image. -/
theorem deleteComponent_apply_attachPoint :
    e.deleteComponent v (attachPoint d htail) =
      attachPoint d' (e.fst_flagPoint_eq_vertexEquiv_iff_of_tail v htail) := by
  rw [deleteComponent_apply_eq_iff, sigmaMap_attachPoint, sigmaMap_attachPoint,
    ← flagPoint_branchEquiv, branchEquiv_swap]

end Tail

/-- The restriction of an isomorphism to the components other than a tail carries the marks of
the curve with the tail contracted to the marks of the curve with its image contracted: a mark
`l` carried to the mark `l'` stays carried to it. The tail is contracted at its chosen flag point
`hv.flag`, and its image at the image of that flag point. -/
theorem deleteComponent_apply_point_contractTail {L L' : Type*} {m : Marking d L}
    {m' : Marking d' L'} (hv : m.IsContractibleTail v)
    (hm' : {l | (m'.point l).1 = e.vertexEquiv v}.Subsingleton) {l : L} {l' : L'}
    (h : e (m.point l) = m'.point l') :
    e.deleteComponent v ((m.contractTail hv.flagPoint_fst_eq_iff hv.subsingleton_marks).point l) =
      (m'.contractTail (e.fst_flagPoint_eq_vertexEquiv_iff_of_tail v hv.flagPoint_fst_eq_iff)
        hm').point l' := by
  by_cases hl : (m.point l).1 = v
  · have hl' : (m'.point l').1 = e.vertexEquiv v := by rw [← h, fst_apply, hl]
    rw [Marking.point_contractTail_of_fst_eq _ _ _ hl,
      Marking.point_contractTail_of_fst_eq _ _ _ hl',
      deleteComponent_apply_attachPoint]
  · have hl' : (m'.point l').1 ≠ e.vertexEquiv v := by
      rw [← h, fst_apply]
      exact e.vertexEquiv.injective.ne hl
    rw [deleteComponent_apply_eq_iff, Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hl,
      Marking.sigmaMap_point_contractTail_of_fst_ne _ _ _ hl', h]

section Bridge

variable {p : Fin 2 → Flag × Bool} (hbridge : ∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1)
  (hp : (p 0).1 ≠ (p 1).1)

include hbridge in
/-- **An isomorphism carries a bridge to a bridge.** If the component `v` carries exactly the flag
points `p 0` and `p 1`, then its image carries exactly their images. -/
theorem fst_flagPoint_eq_vertexEquiv_iff_of_bridge (q : Flag' × Bool) :
    (flagPoint d' q).1 = e.vertexEquiv v ↔
      q = e.branchEquiv (p 0) ∨ q = e.branchEquiv (p 1) := by
  obtain ⟨r, rfl⟩ := e.branchEquiv.surjective q
  rw [fst_flagPoint_branchEquiv, e.vertexEquiv.apply_eq_iff_eq, hbridge,
    e.branchEquiv.apply_eq_iff_eq, e.branchEquiv.apply_eq_iff_eq]

omit [∀ i, ConnectedSpace (X i)] [∀ i, ConnectedSpace (X' i)] in
include hp in
/-- An isomorphism carries the two different nodes of a bridge to two different nodes. -/
theorem fst_branchEquiv_ne_of_bridge : (e.branchEquiv (p 0)).1 ≠ (e.branchEquiv (p 1)).1 := by
  rw [fst_branchEquiv, fst_branchEquiv]
  exact e.edgeEquiv.injective.ne hp

/-- The restriction of an isomorphism to the components other than a bridge carries each
attaching point of the bridge to the corresponding attaching point of its image. -/
theorem deleteComponent_apply_bridgeAttachPoint (k : Fin 2) :
    e.deleteComponent v (bridgeAttachPoint d hbridge hp k) =
      bridgeAttachPoint d' (p := fun k ↦ e.branchEquiv (p k))
        (e.fst_flagPoint_eq_vertexEquiv_iff_of_bridge v hbridge) (e.fst_branchEquiv_ne_of_bridge hp)
        k := by
  rw [deleteComponent_apply_eq_iff, sigmaMap_bridgeAttachPoint, sigmaMap_bridgeAttachPoint,
    ← flagPoint_branchEquiv, branchEquiv_swap]

/-- **The restriction of an isomorphism to the curves with a bridge contracted.** The restriction of
an isomorphism `e` to the components other than a bridge `v` is an isomorphism of the curves with
`v` and its image contracted, `FlagPairData.contractBridge`. -/
def contractBridge :
    Iso I n (d.contractBridge hbridge hp)
      (d'.contractBridge (p := fun k ↦ e.branchEquiv (p k))
        (e.fst_flagPoint_eq_vertexEquiv_iff_of_bridge v hbridge)
        (e.fst_branchEquiv_ne_of_bridge hp)) :=
  (e.deleteComponent v).selfClutch <| by
    simp only [point_bridgeAttachMarking_inr, deleteComponent_apply_bridgeAttachPoint]

/-- The restriction of an isomorphism to the curves with a bridge contracted acts as the
restriction to the components other than the bridge. -/
@[simp]
theorem contractBridge_apply (x : Σ i : {i // i ≠ v}, X i) :
    e.contractBridge v hbridge hp x = e.deleteComponent v x :=
  selfClutch_apply _ _ x

/-- The restriction of an isomorphism to the curves with a bridge contracted carries a component to
its image under the isomorphism. -/
@[simp]
theorem coe_vertexEquiv_contractBridge_apply (i : {i // i ≠ v}) :
    ((e.contractBridge v hbridge hp).vertexEquiv i : ι') = e.vertexEquiv i := by
  rw [← coe_vertexEquiv_deleteComponent_apply]
  refine congrArg Subtype.val <| (vertexEquiv_apply_eq_iff _ _ _).mpr ⟨Classical.arbitrary _, ?_⟩
  rw [contractBridge_apply, fst_apply]

/-- The restriction of an isomorphism to the curves with a bridge contracted acts on the branches
of the old nodes as the restriction to the components other than the bridge. -/
@[simp]
theorem branchEquiv_contractBridge_some (f : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v}) (b : Bool) :
    (e.contractBridge v hbridge hp).branchEquiv (some f, b) =
      (some ((e.deleteComponent v).branchEquiv (f, b)).1,
        ((e.deleteComponent v).branchEquiv (f, b)).2) :=
  branchEquiv_selfClutch_some _ _ f b

/-- The restriction of an isomorphism to the curves with a bridge contracted acts on the old nodes
as the restriction to the components other than the bridge. -/
@[simp]
theorem edgeEquiv_contractBridge_some (f : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v}) :
    (e.contractBridge v hbridge hp).edgeEquiv (some f) = some ((e.deleteComponent v).edgeEquiv f) :=
  edgeEquiv_selfClutch_some _ _ f

/-- The restriction of an isomorphism to the curves with a bridge contracted carries the node that
replaces the bridge to the node that replaces its image. -/
@[simp]
theorem edgeEquiv_contractBridge_none : (e.contractBridge v hbridge hp).edgeEquiv none = none :=
  edgeEquiv_selfClutch_none _ _

end Bridge

/-- The restriction of an isomorphism to the curves with an unmarked bridge and its image
contracted carries the marks to the marks: a mark `l` carried to the mark `l'` stays carried to
it. The bridge is contracted at its chosen flag points `hv.flags`, and its image at their
images. -/
theorem contractBridge_apply_point_contractBridge {L L' : Type*} {m : Marking d L}
    {m' : Marking d' L'} (hv : m.IsUnmarkedBridge v)
    (hm' : ∀ l, (m'.point l).1 ≠ e.vertexEquiv v) {l : L} {l' : L'}
    (h : e (m.point l) = m'.point l') :
    e.contractBridge v hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one
        ((m.contractBridge hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one
          hv.point_fst_ne).point l) =
      (m'.contractBridge (p := fun k ↦ e.branchEquiv (hv.flags k))
        (e.fst_flagPoint_eq_vertexEquiv_iff_of_bridge v hv.flagPoint_fst_eq_iff)
        (e.fst_branchEquiv_ne_of_bridge hv.fst_flags_zero_ne_fst_flags_one) hm').point l' := by
  rw [contractBridge_apply, deleteComponent_apply_eq_iff, Marking.sigmaMap_point_contractBridge,
    Marking.sigmaMap_point_contractBridge, h]

end Iso

namespace AuxiliaryMarkedCurve

variable {N R : Type*} {C C' D : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R}
  [∀ i, ConnectedSpace (C.X i)] [∀ i, ConnectedSpace (D.X i)]

/-- **Contraction steps along isomorphisms.** If `C'` is obtained from `C` by a contraction step and
`e : C ⟶ D` is an arrow of curves whose components are connected, then `D` admits a contraction
step to a curve `D'` with an arrow `C' ⟶ D'`. -/
theorem ContractionStep.exists_iso (h : ContractionStep C C') (e : C ⟶ D) :
    ∃ D', ContractionStep D D' ∧ Nonempty (C' ⟶ D') := by
  -- A mark of `D` on the image of a component `v` is the image of a mark of `C` on `v`, the one
  -- that the inverse arrow gives.
  have key {v : C.ι} {l : N ⊕ R} (hl : (D.marking.point l).1 = e.toIso.vertexEquiv v) :
      ∃ l₀, (C.marking.point l₀).1 = v ∧ e.toIso (C.marking.point l₀) = D.marking.point l := by
    have h := AuxiliaryIso.apply_point (m := D.marking) (m' := C.marking)
      (AuxiliaryIso.symm (m := C.marking) e) l
    rw [← AuxiliaryIso.coe_toIso, AuxiliaryIso.toIso_symm,
      Iso.symm_apply_eq] at h
    refine ⟨_, ?_, h.symm⟩
    rw [← e.toIso.vertexEquiv.apply_eq_iff_eq, ← Iso.fst_apply, ← h, hl]
  -- `D'` contracts the image of the component that the step on `C` contracts, and the arrow
  -- `C' ⟶ D'` is the restriction of `e`, with the same permutation of the auxiliary labels.
  cases h with
  | @tail v hv hg =>
    have hm' : {l | (D.marking.point l).1 = e.toIso.vertexEquiv v}.Subsingleton := by
      intro l₁ hl₁ l₂ hl₂
      obtain ⟨k₁, hk₁, he₁⟩ := key hl₁
      obtain ⟨k₂, hk₂, he₂⟩ := key hl₂
      exact D.marking.point_injective (by rw [← he₁, ← he₂, hv.subsingleton_marks hk₁ hk₂])
    have hg' : surfaceGenus (D.X (e.toIso.vertexEquiv v)) = 0 := by
      rw [e.toIso.surfaceGenus_vertexEquiv, hg]
    refine ⟨_, .of_contractTail D (e.toIso.fst_flagPoint_eq_vertexEquiv_iff_of_tail v
        hv.flagPoint_fst_eq_iff) hm' hg',
      ⟨{ toIso := e.toIso.deleteComponent v
         perm := e.perm
         apply_inl' a := e.toIso.deleteComponent_apply_point_contractTail v hv hm' (e.apply_inl a)
         apply_inr' j := e.toIso.deleteComponent_apply_point_contractTail v hv hm'
          (e.apply_inr j) }⟩⟩
  | @bridge v hv hg =>
    have hm' (l : N ⊕ R) : (D.marking.point l).1 ≠ e.toIso.vertexEquiv v := fun hl ↦ by
      obtain ⟨k, hk, -⟩ := key hl
      exact hv.point_fst_ne k hk
    have hg' : surfaceGenus (D.X (e.toIso.vertexEquiv v)) = 0 := by
      rw [e.toIso.surfaceGenus_vertexEquiv, hg]
    -- The arrow goes to the contraction of the image at the images of the chosen flag points,
    -- and on to the contraction that the step makes.
    obtain ⟨D', hD', ⟨e'⟩⟩ := ContractionStep.exists_contractBridge_iso D
      (p := fun k ↦ e.toIso.branchEquiv (hv.flags k))
      (e.toIso.fst_flagPoint_eq_vertexEquiv_iff_of_bridge v hv.flagPoint_fst_eq_iff)
      (e.toIso.fst_branchEquiv_ne_of_bridge hv.fst_flags_zero_ne_fst_flags_one) hm' hg'
    let e₀ : AuxiliaryIso I n
        (C.marking.contractBridge hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one
          hv.point_fst_ne)
        (D.marking.contractBridge _ (e.toIso.fst_branchEquiv_ne_of_bridge
          hv.fst_flags_zero_ne_fst_flags_one) hm') :=
      { toIso := e.toIso.contractBridge v hv.flagPoint_fst_eq_iff
          hv.fst_flags_zero_ne_fst_flags_one
        perm := e.perm
        apply_inl' a := e.toIso.contractBridge_apply_point_contractBridge v hv hm' (e.apply_inl a)
        apply_inr' j := e.toIso.contractBridge_apply_point_contractBridge v hv hm'
          (e.apply_inr j) }
    -- `≫` is the composition of `PartialEquiv`s under `open scoped Manifold`.
    exact ⟨D', hD', ⟨CategoryTheory.CategoryStruct.comp e₀ e'⟩⟩

/-- **Isomorphic curves admit contraction steps together.** If `e : C ⟶ D` is an arrow of curves
whose components are connected, then `C` admits a contraction step exactly when `D` does. -/
theorem exists_contractionStep_congr (e : C ⟶ D) :
    (∃ C', ContractionStep C C') ↔ ∃ D', ContractionStep D D' :=
  ⟨fun ⟨_, h⟩ ↦ (h.exists_iso e).imp fun _ ↦ And.left,
    fun ⟨_, h⟩ ↦ (h.exists_iso (CategoryTheory.Groupoid.inv e)).imp fun _ ↦ And.left⟩

/-- **Isomorphic curves admit no contraction step together.** If `e : C ⟶ D` is an arrow of curves
whose components are connected, then `C` admits no contraction step exactly when `D` admits
none. -/
theorem forall_not_contractionStep_congr (e : C ⟶ D) :
    (∀ C', ¬ ContractionStep C C') ↔ ∀ D', ¬ ContractionStep D D' := by
  simpa only [not_exists] using (exists_contractionStep_congr e).not

/-- **A contraction step keeps the components connected**: the components of the contracted curve
are components of the original one. -/
theorem ContractionStep.connectedSpace (h : ContractionStep C C') (i : C'.ι) :
    ConnectedSpace (C'.X i) := by
  -- The contractions are reducible, with components `C.X i.val`.
  cases h with
  | tail => exact inferInstanceAs (ConnectedSpace (C.X i.val))
  | bridge => exact inferInstanceAs (ConnectedSpace (C.X i.val))

/-- **Chains of contraction steps along isomorphisms.** If `C'` is reached from `C` by finitely
many contraction steps and `e : C ⟶ D` is an arrow of curves whose components are connected, then
some `D'` is reached from `D` by finitely many contraction steps, with an arrow `C' ⟶ D'`. -/
theorem exists_reflTransGen_contractionStep_iso (h : Relation.ReflTransGen ContractionStep C C')
    (e : C ⟶ D) :
    ∃ D', Relation.ReflTransGen ContractionStep D D' ∧ Nonempty (C' ⟶ D') := by
  -- The connectedness of the components goes along the chain, for `ContractionStep.exists_iso`.
  suffices ∃ D', Relation.ReflTransGen ContractionStep D D' ∧ Nonempty (C' ⟶ D') ∧
      (∀ i, ConnectedSpace (C'.X i)) ∧ ∀ i, ConnectedSpace (D'.X i) from
    this.imp fun _ h ↦ ⟨h.1, h.2.1⟩
  induction h with
  | refl => exact ⟨D, .refl, ⟨e⟩, inferInstance, inferInstance⟩
  | tail _ hs ih =>
    obtain ⟨D₁, hD₁, ⟨e₁⟩, _, _⟩ := ih
    obtain ⟨D₂, hD₂, e₂⟩ := hs.exists_iso e₁
    exact ⟨D₂, hD₁.tail hD₂, e₂, hs.connectedSpace, hD₂.connectedSpace⟩

end AuxiliaryMarkedCurve

end TauCeti.NodalGluing

end
