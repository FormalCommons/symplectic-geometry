/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Perfect
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Iso
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Range
import SymplecticGeometry.Topology.Perfect

/-!
# Special points of a marked nodal curve

Complements to Tau Ceti's `TauCeti.NodalGluing.Marking.specialPoints`, the set of points of a
normalization component that are flag points or marks: its unfolding
(`TauCeti.NodalGluing.Marking.specialPoints_def`), a point outside it on every infinite component
(`TauCeti.NodalGluing.Marking.nonempty_compl_specialPoints`), and its invariance under a
relabelling of the marks by a bijection (`TauCeti.NodalGluing.Marking.specialPoints_reindex`),
and more generally under a relabelling along an embedding that forgets only marks lying off the
component (`TauCeti.NodalGluing.Marking.specialPoints_reindex_of_forall_notMem_range`).
The special points are indexed by the branches of the nodes and the labels
(`TauCeti.NodalGluing.Marking.specialPoint`): distinct indices name distinct points
(`TauCeti.NodalGluing.Marking.specialPoint_injective`), and the special points of a component are
those named by some index (`TauCeti.NodalGluing.Marking.specialPoints_eq_preimage_range`), as
many as the indices lying on it (`TauCeti.NodalGluing.Marking.encard_specialPoints`); the
indices on a component form a finite set (`TauCeti.NodalGluing.Marking.componentIndices`).
When every component has the same type, each component carries as special points the positions
of the indices that lie on it (`TauCeti.NodalGluing.Marking.specialPoints_eq_image`), and two
indices on one component at the same position are equal
(`TauCeti.NodalGluing.Marking.eq_of_specialPoint_snd_eq`). Membership in the special points of a
component then unfolds to an index on that component that names the point
(`TauCeti.NodalGluing.Marking.mem_specialPoints_iff_exists_specialPoint`).
A point of the glued curve is a node, a mark, or the image of a point that is not special
(`TauCeti.NodalGluing.Marking.exists_eq_nodeOfFlag_or`); in the last case its chosen lift is not
special (`TauCeti.NodalGluing.Marking.out_snd_notMem_specialPoints`). The chosen lift of the class
of a point that is not a flag point is that point
(`TauCeti.NodalGluing.out_mk_of_notMem_flagPointSet`), and at such a point the quotient map sends
neighbourhoods onto neighbourhoods (`TauCeti.NodalGluing.map_mk_nhds_of_notMem_flagPointSet`).
Flag-pair data can be carried along bijections `e i : X i ≃ Y i` of the components, keeping the
components and the flag pairs and moving each flag point by `e i`
(`TauCeti.NodalGluing.FlagPairData.mapComponents`, with its flag points
`TauCeti.NodalGluing.FlagPairData.flagPoint_mapComponents`).
Flag-pair data is determined by its flag points (`TauCeti.NodalGluing.FlagPairData.ext`) and a
marking by its marks (`TauCeti.NodalGluing.Marking.ext`); relabelling along
embeddings of labels is functorial (`TauCeti.NodalGluing.Marking.reindex_refl`,
`TauCeti.NodalGluing.Marking.reindex_reindex`). An isomorphism of nodal curves carries a marking
to a marking of its target (`TauCeti.NodalGluing.Marking.map`), compatibly with relabelling
(`TauCeti.NodalGluing.Marking.reindex_map`). Two markings labelled by `L ⊕ Fin r` and
`L ⊕ Fin s` with the same marks of the labels in `L` are both relabellings of one marking labelled
by `L ⊕ Fin k`, along embeddings `Fin r ↪ Fin k` and `Fin s ↪ Fin k` whose ranges cover `Fin k`
(`TauCeti.NodalGluing.Marking.exists_reindex_sumMap_eq_and_eq`).
A relabelling is the marking whose marks are those it picks out
(`TauCeti.NodalGluing.Marking.reindex_eq_iff`).
A point of a component that is neither a flag point nor a mark carries a new mark labelled `none`
(`TauCeti.NodalGluing.Marking.optionElim`), which adds it to the special points of its component
(`TauCeti.NodalGluing.Marking.specialPoints_optionElim`) and which relabelling along
`Function.Embedding.some` forgets. More generally, an injective family of points labelled by `R`,
none of them a flag point or a mark, carries new marks labelled through `Sum.inr`
(`TauCeti.NodalGluing.Marking.sumElim`), which relabelling along `Function.Embedding.inl`
forgets (`TauCeti.NodalGluing.Marking.reindex_inl_sumElim`). In particular a finite set of such
points, numbered by `Fin r`, becomes a set of new marks
(`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_and_range_eq`).
The flag point of a branch lies on the component of that branch
(`TauCeti.NodalGluing.fst_flagPoint_false`, `TauCeti.NodalGluing.fst_flagPoint_true`).
It also records that a mark is never a flag point
(`TauCeti.NodalGluing.Marking.point_ne_flagPoint`), which points of the normalization are glued
to a flag point (`TauCeti.NodalGluing.mk_eq_mk_flagPoint_iff`), that two points form a flag pair
exactly when they are the flag points of the two branches of one node
(`TauCeti.NodalGluing.flagRel_iff_exists_flagPoint`), that a component that no node joins to
itself injects into the glued curve, and embeds as a closed subset when it is compact
(`TauCeti.NodalGluing.injective_mk_sigmaMk`, `TauCeti.NodalGluing.isClosedEmbedding_mk_sigmaMk`),
and that the points of the
normalization that are not flag points are dense when the components have no isolated points
(`TauCeti.NodalGluing.dense_compl_flagPointSet_of_perfectSpace`).

Finally, it defines the components that Tau Ceti's contractions of a marked nodal curve apply
to: `TauCeti.NodalGluing.Marking.IsContractibleTail`, a tail, carrying a single flag point, with
at most one mark, and `TauCeti.NodalGluing.Marking.IsUnmarkedBridge`, a bridge, carrying two flag
points of two different nodes, with no mark. The flag points that they choose
(`TauCeti.NodalGluing.Marking.IsContractibleTail.flag`,
`TauCeti.NodalGluing.Marking.IsUnmarkedBridge.flags`) give the hypotheses of Tau Ceti's
`TauCeti.NodalGluing.Marking.contractTail` and `TauCeti.NodalGluing.Marking.contractBridge`.
-/

public section

open Set

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}

/-- Flag-pair data is determined by its flag points: the flag points of a flag pair give its two
components and the points on them. -/
@[ext]
theorem FlagPairData.ext {d' : FlagPairData ι Flag X} (h : ∀ p, flagPoint d p = flagPoint d' p) :
    d = d' := by
  revert h
  obtain ⟨fst, snd, fstPt, sndPt, -⟩ := d
  obtain ⟨fst', snd', fstPt', sndPt', -⟩ := d'
  intro h
  simp only [Prod.forall, Bool.forall_bool, flagPoint_false, flagPoint_true, fstPoint_def,
    sndPoint_def, Sigma.mk.injEq, forall_and] at h
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := h
  obtain rfl : fst = fst' := funext h₁
  obtain rfl : snd = snd' := funext h₂
  congr
  · exact funext fun f ↦ eq_of_heq (h₁' f)
  · exact funext fun f ↦ eq_of_heq (h₂' f)

/-! ### The components of the flag points -/

/-- The first point of a flag pair lies on its first component. -/
@[simp]
theorem fst_fstPoint (d : FlagPairData ι Flag X) (f : Flag) : (fstPoint d f).1 = d.fst f := by
  rw [fstPoint_def]

/-- The second point of a flag pair lies on its second component. -/
@[simp]
theorem fst_sndPoint (d : FlagPairData ι Flag X) (f : Flag) : (sndPoint d f).1 = d.snd f := by
  rw [sndPoint_def]

/-- The flag point selected by `false` lies on the first component of its flag pair. -/
theorem fst_flagPoint_false (d : FlagPairData ι Flag X) (f : Flag) :
    (flagPoint d (f, false)).1 = d.fst f := by
  rw [flagPoint_false, fst_fstPoint]

/-- The flag point selected by `true` lies on the second component of its flag pair. -/
theorem fst_flagPoint_true (d : FlagPairData ι Flag X) (f : Flag) :
    (flagPoint d (f, true)).1 = d.snd f := by
  rw [flagPoint_true, fst_sndPoint]

/-- Both flag points of a flag pair lie on components of a set `S` exactly when its first and its
second component are in `S`. -/
theorem forall_fst_flagPoint_mem_iff {S : Set ι} {f : Flag} :
    (∀ c, (flagPoint d (f, c)).1 ∈ S) ↔ d.fst f ∈ S ∧ d.snd f ∈ S := by
  rw [Bool.forall_bool, fst_flagPoint_false, fst_flagPoint_true]

namespace FlagPairData

variable {Y : ι → Type*}

/-- **Flag-pair data carried along bijections of the components.** The flag-pair data on the
components `Y i` with the same flag pairs and the same components as `d`, whose flag points are
the images under `e i : X i ≃ Y i` of those of `d`. -/
def mapComponents (d : FlagPairData ι Flag X) (e : ∀ i, X i ≃ Y i) : FlagPairData ι Flag Y where
  fst := d.fst
  snd := d.snd
  fstPt f := e _ (d.fstPt f)
  sndPt f := e _ (d.sndPt f)
  flagPointOf_injective' := by
    have h (p : Flag × Bool) : flagPointOf d.fst d.snd (fun f ↦ e _ (d.fstPt f))
        (fun f ↦ e _ (d.sndPt f)) p = Equiv.sigmaCongrRight e (flagPoint d p) := by
      obtain ⟨f, _ | _⟩ := p <;> simp [fstPoint_def, sndPoint_def]
    intro p q hpq
    rw [h, h] at hpq
    exact flagPoint_injective d ((Equiv.sigmaCongrRight e).injective hpq)

variable (d : FlagPairData ι Flag X) (e : ∀ i, X i ≃ Y i)

/-- Carrying flag-pair data along bijections of the components keeps the first components. -/
@[simp]
theorem fst_mapComponents : (d.mapComponents e).fst = d.fst :=
  (rfl)

/-- Carrying flag-pair data along bijections of the components keeps the second components. -/
@[simp]
theorem snd_mapComponents : (d.mapComponents e).snd = d.snd :=
  (rfl)

/-- The first point of a flag pair of the carried data is the image of its first point. -/
@[simp]
theorem fstPoint_mapComponents (f : Flag) :
    fstPoint (d.mapComponents e) f = ⟨d.fst f, e _ (d.fstPt f)⟩ :=
  -- `fstPoint` is not exposed; once unfolded, both sides agree by the definition above.
  fstPoint_def _ f

/-- The second point of a flag pair of the carried data is the image of its second point. -/
@[simp]
theorem sndPoint_mapComponents (f : Flag) :
    sndPoint (d.mapComponents e) f = ⟨d.snd f, e _ (d.sndPt f)⟩ :=
  sndPoint_def _ f

/-- The flag point of a branch of the carried data is the image of its flag point in `d`. -/
@[simp]
theorem flagPoint_mapComponents (p : Flag × Bool) :
    flagPoint (d.mapComponents e) p = ⟨(flagPoint d p).1, e _ (flagPoint d p).2⟩ := by
  obtain ⟨f, _ | _⟩ := p
  · rw [flagPoint_false, flagPoint_false, fstPoint_mapComponents, fstPoint_def]
  · rw [flagPoint_true, flagPoint_true, sndPoint_mapComponents, sndPoint_def]

end FlagPairData

/-- When the flag pairs are finitely many and the components are T1 spaces without isolated
points, the points of the normalization that are not flag points are dense. -/
theorem dense_compl_flagPointSet_of_perfectSpace [∀ i, TopologicalSpace (X i)]
    [∀ i, T1Space (X i)] [∀ i, PerfectSpace (X i)] [Finite Flag] (d : FlagPairData ι Flag X) :
    Dense (flagPointSet d)ᶜ :=
  (flagPointSet_finite d).dense_compl

-- High priority, so that `simp` uses it before `mem_nodeSet` unfolds the membership into an
-- existential.
/-- The class of a point of the normalization is a node of the glued curve exactly when the point
is a flag point. -/
@[simp high]
theorem mk_mem_nodeSet_iff {x : Σ i, X i} :
    Quotient.mk (gluedRelSetoid d) x ∈ nodeSet d ↔ x ∈ flagPointSet d :=
  Set.ext_iff.1 (preimage_nodeSet d) x

/-- The chosen lift to the normalization of a point of the glued curve that is not a node is not
a flag point. -/
theorem out_notMem_flagPointSet {y : GluedCurve d} (hy : y ∉ nodeSet d) :
    y.out ∉ flagPointSet d := by
  rwa [← mk_mem_nodeSet_iff, Quotient.out_eq]

/-- The chosen lift to the normalization of the class of a point that is not a flag point is that
point. -/
theorem out_mk_of_notMem_flagPointSet {x : Σ i, X i} (hx : x ∉ flagPointSet d) :
    (Quotient.mk (gluedRelSetoid d) x).out = x :=
  (eq_of_mk_eq_of_notMem_flagPointSet hx (Quotient.out_eq _).symm).symm

open Filter Topology in
/-- At a point of the normalization that is not a flag point, the quotient map to the glued curve
sends the neighbourhoods of the point onto those of its class. -/
theorem map_mk_nhds_of_notMem_flagPointSet [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]
    [Finite Flag] {x : Σ i, X i} (hx : x ∉ flagPointSet d) :
    map (Quotient.mk (gluedRelSetoid d)) (𝓝 x) = 𝓝 (Quotient.mk (gluedRelSetoid d) x) := by
  have hF : (flagPointSet d)ᶜ ∈ 𝓝 x := (flagPointSet_finite d).isClosed.isOpen_compl.mem_nhds hx
  rw [← map_nhds_subtypeVal_eq_nhds (p := (· ∈ (flagPointSet d)ᶜ)) hx hF, map_map]
  exact (isOpenEmbedding_domRestrict_quotient_mk d).map_nhds_eq ⟨x, hx⟩

/-- **The points glued to a flag point.** A point of the normalization has the same class in the
glued curve as the flag point selected by `p` exactly when it is that flag point or the other point
of the same flag pair. -/
theorem mk_eq_mk_flagPoint_iff {x : Σ i, X i} {p : Flag × Bool} :
    Quotient.mk (gluedRelSetoid d) x = Quotient.mk _ (flagPoint d p) ↔
      x = flagPoint d p ∨ x = flagPoint d (p.1, !p.2) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases (gluedRel_def _ _ _).1 ((gluedRelSetoid_r _ _ _).1 (Quotient.exact h)) with h | h
    · exact .inl h
    · have hx := (mem_flagPointSet_iff_exists_flagRel d x).2 ⟨_, h⟩
      rw [flagPointSet_eq_range] at hx
      obtain ⟨q, rfl⟩ := hx
      exact .inr (by rw [(flagRel_flagPoint_iff d _ _).1 (flagRel_symm d h)])
  · rintro (rfl | rfl)
    · rfl
    · rw [mk_flagPoint, mk_flagPoint]

/-- Two points are the two points of a flag pair exactly when they are the flag points of some
branch and of the other branch of its node. -/
theorem flagRel_iff_exists_flagPoint {x y : Σ i, X i} :
    flagRel d x y ↔ ∃ p : Flag × Bool, x = flagPoint d p ∧ y = flagPoint d (p.1, !p.2) := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hx, hy⟩ ↦ by rw [hx, hy, flagRel_flagPoint_iff]⟩
  obtain ⟨f, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := (flagRel_def d x y).mp h
  · exact ⟨(f, false), by simpa using hx, by simpa using hy⟩
  · exact ⟨(f, true), by simpa using hx, by simpa using hy⟩

/-- **A component injects into the glued curve** when no node joins it to itself: two distinct
points of one normalization component never have the same class in the glued curve. -/
theorem injective_mk_sigmaMk (i : ι) (hd : ∀ f, d.fst f = i → d.snd f ≠ i) :
    Function.Injective fun x : X i ↦ Quotient.mk (gluedRelSetoid d) (⟨i, x⟩ : Σ i, X i) := by
  intro x y h
  rcases (gluedRel_def _ _ _).1 ((gluedRelSetoid_r _ _ _).1 (Quotient.exact h)) with h | h
  · exact eq_of_heq (Sigma.mk.inj h).2
  · obtain ⟨f, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := (flagRel_def d _ _).mp h
    · rw [fstPoint_def] at hx
      rw [sndPoint_def] at hy
      exact (hd f (Sigma.mk.inj hx).1.symm (Sigma.mk.inj hy).1.symm).elim
    · rw [sndPoint_def] at hx
      rw [fstPoint_def] at hy
      exact (hd f (Sigma.mk.inj hy).1.symm (Sigma.mk.inj hx).1.symm).elim

/-- **A compact component embeds in the glued curve** as a closed subset, when no node joins it to
itself, the components are Hausdorff and there are finitely many nodes. -/
theorem isClosedEmbedding_mk_sigmaMk [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [Finite Flag] (i : ι) (hd : ∀ f, d.fst f = i → d.snd f ≠ i) [CompactSpace (X i)] :
    Topology.IsClosedEmbedding
      fun x : X i ↦ Quotient.mk (gluedRelSetoid d) (⟨i, x⟩ : Σ i, X i) :=
  (continuous_quotient_mk'.comp continuous_sigmaMk).isClosedEmbedding (injective_mk_sigmaMk i hd)

namespace Marking

/-- A marking is determined by its marks. -/
@[ext]
theorem ext {m m' : Marking d L} (h : ∀ l, m.point l = m'.point l) : m = m' := by
  cases m
  cases m'
  congr
  exact funext h

/-- Relabelling along the identity of the labels does not change the marks. -/
@[simp]
theorem reindex_refl (m : Marking d L) : m.reindex (Function.Embedding.refl L) = m :=
  ext fun _ ↦ point_reindex _ _ _

/-- Relabelling twice is relabelling along the composite embedding of labels. -/
@[simp]
theorem reindex_reindex {L' L'' : Type*} (m : Marking d L) (e : L' ↪ L) (e' : L'' ↪ L') :
    (m.reindex e).reindex e' = m.reindex (e'.trans e) :=
  ext fun l ↦ by simp only [point_reindex, Function.Embedding.trans_apply]

/-- A relabelling of `m` along `e` is the marking `m'` exactly when the mark of `e l` of `m` is
the mark of `l` of `m'` for every label `l`. -/
theorem reindex_eq_iff {L' : Type*} {m : Marking d L} {e : L' ↪ L} {m' : Marking d L'} :
    m.reindex e = m' ↔ ∀ l, m.point (e l) = m'.point l :=
  ⟨fun h l ↦ by rw [← h, point_reindex], fun h ↦ ext fun l ↦ by rw [point_reindex, h]⟩

section Map

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)]
  {ι'' Flag'' : Type*} {X'' : ι'' → Type*} [∀ i, TopologicalSpace (X'' i)]
  [∀ i, ChartedSpace H (X'' i)]
  {d' : FlagPairData ι' Flag' X'} {d'' : FlagPairData ι'' Flag'' X''}

/-- **The marks carried along an isomorphism.** The marking of `d'` whose mark of each label is
the image under the isomorphism `f` of the mark of that label of `m`. -/
noncomputable def map (f : Iso I n d d') (m : Marking d L) : Marking d' L where
  point l := f (m.point l)
  point_injective := (EquivLike.injective f).comp m.point_injective
  point_notMem_flagPointSet l :=
    (f.apply_mem_flagPointSet_iff _).not.2 (m.point_notMem_flagPointSet l)

/-- The mark of a label of the marking carried along `f` is the image under `f` of its mark. -/
@[simp]
theorem point_map (f : Iso I n d d') (m : Marking d L) (l : L) :
    (m.map f).point l = f (m.point l) :=
  (rfl)

/-- Carrying a marking along the identity does not change it. -/
@[simp]
theorem map_refl (m : Marking d L) : m.map (Iso.refl I n d) = m :=
  ext fun _ ↦ by rw [point_map, Iso.refl_apply]

/-- Carrying a marking along two isomorphisms in turn is carrying it along their composite. -/
@[simp]
theorem map_map (f : Iso I n d d') (f' : Iso I n d' d'') (m : Marking d L) :
    (m.map f).map f' = m.map (f.trans f') :=
  ext fun _ ↦ by rw [point_map, point_map, point_map, Iso.trans_apply]

/-- Carrying a marking along an isomorphism commutes with relabelling. -/
theorem reindex_map {L' : Type*} (f : Iso I n d d') (m : Marking d L) (e : L' ↪ L) :
    (m.map f).reindex e = (m.reindex e).map f :=
  ext fun l ↦ by simp only [point_reindex, point_map]

end Map

/-- A mark is never a flag point. -/
theorem point_ne_flagPoint (m : Marking d L) (l : L) (p : Flag × Bool) :
    m.point l ≠ flagPoint d p :=
  fun h ↦ m.point_notMem_flagPointSet l (h ▸ (flagPointSet_eq_range d).symm ▸ ⟨p, rfl⟩)

/-- The special points of the component `i` are the points of `X i` whose image in the disjoint
union is a flag point or a mark. -/
theorem specialPoints_def (m : Marking d L) (i : ι) :
    m.specialPoints i = Sigma.mk i ⁻¹' (flagPointSet d ∪ range m.point) :=
  Set.ext fun _ ↦ mem_specialPoints_iff

/-- With finitely many node flags and marks, an infinite component has a point that is not
special. -/
theorem nonempty_compl_specialPoints [Finite Flag] [Finite L] (m : Marking d L) (i : ι)
    [Infinite (X i)] : (m.specialPoints i)ᶜ.Nonempty :=
  (m.finite_specialPoints i).infinite_compl.nonempty

/-- The special points of a marked nodal curve, indexed by its branches and its labels: the index
`.inl p` names the flag point of the branch `p`, and `.inr l` the mark of `l`. -/
def specialPoint (m : Marking d L) : Flag × Bool ⊕ L → Σ i, X i :=
  Sum.elim (flagPoint d) m.point

/-- The definition of the indexed special points. -/
theorem specialPoint_def (m : Marking d L) : m.specialPoint = Sum.elim (flagPoint d) m.point :=
  (rfl)

/-- The special point of a branch is its flag point. -/
@[simp]
theorem specialPoint_inl (m : Marking d L) (p : Flag × Bool) :
    m.specialPoint (.inl p) = flagPoint d p :=
  (rfl)

/-- The special point of a label is its mark. -/
@[simp]
theorem specialPoint_inr (m : Marking d L) (l : L) : m.specialPoint (.inr l) = m.point l :=
  (rfl)

/-- Distinct branches and labels name distinct special points. -/
theorem specialPoint_injective (m : Marking d L) : Function.Injective m.specialPoint :=
  (flagPoint_injective d).sumElim m.point_injective fun p l ↦ (m.point_ne_flagPoint l p).symm

/-- The special points of the component `i` are the points of `X i` named by a branch or a
label. -/
theorem specialPoints_eq_preimage_range (m : Marking d L) (i : ι) :
    m.specialPoints i = Sigma.mk i ⁻¹' range m.specialPoint := by
  rw [specialPoints_def, specialPoint_def, Sum.elim_range, flagPointSet_eq_range]

/-- The special points of the component `i` are as many as the indices, branches and labels,
whose special point lies on `i`. -/
theorem encard_specialPoints (m : Marking d L) (i : ι) :
    (m.specialPoints i).encard = {p | (m.specialPoint p).1 = i}.encard := by
  rw [← sigma_mk_injective.encard_image, ← m.specialPoint_injective.encard_image]
  congr 1
  ext z
  simp only [mem_image, specialPoints_eq_preimage_range, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨p, hp⟩, rfl⟩
    exact ⟨p, by rw [hp], hp⟩
  · rintro ⟨p, h, rfl⟩
    rcases hsp : m.specialPoint p with ⟨j, x⟩
    rw [hsp] at h
    subst h
    exact ⟨x, ⟨p, hsp⟩, rfl⟩

/-- The special point that a branch or a label names lies among the special points of its
component. -/
theorem specialPoint_snd_mem_specialPoints (m : Marking d L) (p : Flag × Bool ⊕ L) :
    (m.specialPoint p).2 ∈ m.specialPoints (m.specialPoint p).1 := by
  rw [specialPoints_eq_preimage_range]
  exact ⟨p, rfl⟩

open scoped Classical in
/-- The indices of the special points on the component `i`: the branches and the labels whose
special point lies on `i`. -/
noncomputable def componentIndices [Fintype Flag] [Fintype L] (m : Marking d L) (i : ι) :
    Finset (Flag × Bool ⊕ L) :=
  {p | (m.specialPoint p).1 = i}

@[simp]
theorem mem_componentIndices_iff [Fintype Flag] [Fintype L] {m : Marking d L} {i : ι}
    {p : Flag × Bool ⊕ L} : p ∈ m.componentIndices i ↔ (m.specialPoint p).1 = i := by
  classical
  simp [componentIndices]

section ConstantFamily

variable {Y : Type*} {d : FlagPairData ι Flag fun _ ↦ Y}

/-- The point of a node on its first component is a special point of that component. -/
theorem fstPoint_snd_mem_specialPoints (m : Marking d L) (f : Flag) :
    (fstPoint d f).2 ∈ m.specialPoints (d.fst f) := by
  simpa only [specialPoint_def, Sum.elim_inl, flagPoint_false, fstPoint_def] using
    m.specialPoint_snd_mem_specialPoints (.inl (f, false))

/-- The point of a node on its second component is a special point of that component. -/
theorem sndPoint_snd_mem_specialPoints (m : Marking d L) (f : Flag) :
    (sndPoint d f).2 ∈ m.specialPoints (d.snd f) := by
  simpa only [specialPoint_def, Sum.elim_inl, flagPoint_true, sndPoint_def] using
    m.specialPoint_snd_mem_specialPoints (.inl (f, true))

/-- When all components have the same type, two indices of special points on the same component
that name the same point are equal. -/
theorem eq_of_specialPoint_snd_eq (m : Marking d L) {p q : Flag × Bool ⊕ L}
    (h₁ : (m.specialPoint p).1 = (m.specialPoint q).1)
    (h₂ : (m.specialPoint p).2 = (m.specialPoint q).2) : p = q :=
  m.specialPoint_injective (Sigma.ext h₁ (heq_of_eq h₂))

/-- When all components have the same type, each component carries as special points the
positions of the indices lying on it. -/
theorem specialPoints_eq_image (m : Marking d L) (v : ι) :
    m.specialPoints v = (fun p ↦ (m.specialPoint p).2) '' {p | (m.specialPoint p).1 = v} := by
  ext z
  rw [specialPoints_eq_preimage_range]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg Sigma.fst hp, by simp [hp]⟩, fun ⟨p, hp, hz⟩ ↦ ⟨p, ?_⟩⟩
  exact Sigma.ext hp (heq_of_eq hz)

/-- When all components have the same type, a point of the component `v` is special exactly when
some branch or label names a special point on `v` at that position. -/
theorem mem_specialPoints_iff_exists_specialPoint (m : Marking d L) {v : ι} {z : Y} :
    z ∈ m.specialPoints v ↔ ∃ p, (m.specialPoint p).1 = v ∧ (m.specialPoint p).2 = z := by
  simp only [specialPoints_eq_image, mem_image, mem_ofPred_eq]

end ConstantFamily

/-- Relabelling the marks along an embedding of labels does not change the special points of a
component `i` on which no forgotten mark lies: every label outside the range of `e` has its mark
on another component. -/
theorem specialPoints_reindex_of_forall_notMem_range {L' : Type*} (m : Marking d L) (e : L' ↪ L)
    {i : ι} (h : ∀ l, l ∉ range e → (m.point l).1 ≠ i) :
    (m.reindex e).specialPoints i = m.specialPoints i := by
  ext x
  simp only [mem_specialPoints_iff, point_reindex]
  refine or_congr_right ⟨fun ⟨l, hl⟩ ↦ ⟨e l, hl⟩, fun ⟨l, hl⟩ ↦ ?_⟩
  by_cases hr : l ∈ range e
  · obtain ⟨l', rfl⟩ := hr
    exact ⟨l', hl⟩
  · exact (h l hr (congrArg Sigma.fst hl)).elim

/-- Relabelling the marks along a bijection of labels does not change the special points. -/
@[simp]
theorem specialPoints_reindex {L' : Type*} (m : Marking d L) (e : L' ≃ L) (i : ι) :
    (m.reindex e.toEmbedding).specialPoints i = m.specialPoints i :=
  m.specialPoints_reindex_of_forall_notMem_range _ fun _ hl ↦
    (hl (by rw [Equiv.coe_toEmbedding, EquivLike.range_eq_univ]; exact mem_univ _)).elim

/-- A point of the glued curve that is neither a node nor a mark lifts, under the chosen
representative `Quotient.out`, to a point that is not special on its component. -/
theorem out_snd_notMem_specialPoints (m : Marking d L) {x : GluedCurve d} (hn : x ∉ nodeSet d)
    (hm : ¬ ∃ l, Quotient.mk _ (m.point l) = x) :
    x.out.2 ∉ m.specialPoints x.out.1 := by
  rw [mem_specialPoints_iff]
  rintro (h | ⟨l, hl⟩)
  · exact out_notMem_flagPointSet hn h
  · exact hm ⟨l, by rw [hl, Quotient.out_eq]⟩

/-- **A point of the glued curve is a node, a mark, or the image of a point that is not
special.** -/
theorem exists_eq_nodeOfFlag_or (m : Marking d L) (x : GluedCurve d) :
    (∃ f, x = nodeOfFlag d f) ∨ (∃ l, x = Quotient.mk _ (m.point l)) ∨
      ∃ i z, z ∉ m.specialPoints i ∧ x = Quotient.mk _ ⟨i, z⟩ := by
  by_cases hn : x ∈ nodeSet d
  · obtain ⟨f, hf⟩ := (mem_nodeSet _ x).1 hn
    exact .inl ⟨f, hf.symm⟩
  by_cases hm : ∃ l, Quotient.mk _ (m.point l) = x
  · obtain ⟨l, hl⟩ := hm
    exact .inr (.inl ⟨l, hl.symm⟩)
  exact .inr (.inr ⟨_, _, m.out_snd_notMem_specialPoints hn hm, (Quotient.out_eq x).symm⟩)

/-! ### A new mark at a point that is not special -/

section OptionElim

/-- **A new mark at a point that is not special.** The marks of `m`, labelled by `some l`,
together with the new mark `none` at the point `x` of the component `i`, which is neither a flag
point nor a mark of `m`. -/
def optionElim (m : Marking d L) (i : ι) (x : X i) (hx : x ∉ m.specialPoints i) :
    Marking d (Option L) where
  point o := o.elim ⟨i, x⟩ m.point
  point_injective := Option.injective_iff.2
    ⟨m.point_injective, fun ⟨l, h⟩ ↦ hx (mem_specialPoints_iff.2 (.inr ⟨l, h⟩))⟩
  point_notMem_flagPointSet
    | none => fun h ↦ hx (mem_specialPoints_iff.2 (.inl h))
    | some l => m.point_notMem_flagPointSet l

variable (m : Marking d L) (i : ι) (x : X i) (hx : x ∉ m.specialPoints i)

/-- The new mark `none` is at the point `x` of the component `i`. -/
@[simp]
theorem point_optionElim_none : (m.optionElim i x hx).point none = ⟨i, x⟩ :=
  (rfl)

/-- The mark `some l` is the mark `l` of `m`. -/
@[simp]
theorem point_optionElim_some (l : L) : (m.optionElim i x hx).point (some l) = m.point l :=
  (rfl)

/-- Forgetting the new mark gives back the marks of `m`. -/
@[simp]
theorem reindex_some_optionElim : (m.optionElim i x hx).reindex Function.Embedding.some = m :=
  reindex_eq_iff.2 fun _ ↦ point_optionElim_some ..

/-- The special points of a component, after the new mark is added, are those before, with the
point `x` added when the component is `i`. -/
theorem specialPoints_optionElim (j : ι) :
    (m.optionElim i x hx).specialPoints j = m.specialPoints j ∪ Sigma.mk j ⁻¹' {⟨i, x⟩} := by
  ext y
  simp only [mem_specialPoints_iff, Option.exists, point_optionElim_none, point_optionElim_some,
    mem_union, mem_preimage, mem_singleton_iff]
  tauto

/-- On the component `i`, the new mark adds the point `x` to the special points. -/
@[simp]
theorem specialPoints_optionElim_self :
    (m.optionElim i x hx).specialPoints i = insert x (m.specialPoints i) := by
  ext y
  simp [specialPoints_optionElim, or_comm]

/-- On a component other than `i`, the new mark does not change the special points. -/
@[simp]
theorem specialPoints_optionElim_of_ne {j : ι} (hj : j ≠ i) :
    (m.optionElim i x hx).specialPoints j = m.specialPoints j := by
  ext y
  simp [specialPoints_optionElim, hj]

end OptionElim

/-! ### New marks at points that are not special -/

section SumElim

variable {R : Type*}

/-- **New marks at points that are not special.** The marks of `m`, labelled by `inl l`, together
with a new mark `inr j` at the point `x j` for each `j : R`, where the points `x j` are pairwise
distinct and none of them is a flag point or a mark of `m`. -/
def sumElim (m : Marking d L) (x : R → Σ i, X i) (hx : Function.Injective x)
    (hs : ∀ j, x j ∉ flagPointSet d ∧ ∀ l, x j ≠ m.point l) : Marking d (L ⊕ R) where
  point := Sum.elim m.point x
  point_injective := m.point_injective.sumElim hx fun l j h ↦ (hs j).2 l h.symm
  point_notMem_flagPointSet
    | .inl l => m.point_notMem_flagPointSet l
    | .inr j => (hs j).1

variable (m : Marking d L) (x : R → Σ i, X i) (hx : Function.Injective x)
  (hs : ∀ j, x j ∉ flagPointSet d ∧ ∀ l, x j ≠ m.point l)

/-- The mark `inl l` is the mark `l` of `m`. -/
@[simp]
theorem point_sumElim_inl (l : L) : (m.sumElim x hx hs).point (.inl l) = m.point l :=
  (rfl)

/-- The new mark `inr j` is at the point `x j`. -/
@[simp]
theorem point_sumElim_inr (j : R) : (m.sumElim x hx hs).point (.inr j) = x j :=
  (rfl)

/-- Forgetting the new marks gives back the marks of `m`. -/
@[simp]
theorem reindex_inl_sumElim : (m.sumElim x hx hs).reindex .inl = m :=
  reindex_eq_iff.2 fun _ ↦ point_sumElim_inl ..

/-- The special points of a component, after the new marks are added, are those before, together
with the points `x j` that lie on it. -/
@[simp]
theorem specialPoints_sumElim (i : ι) :
    (m.sumElim x hx hs).specialPoints i = m.specialPoints i ∪ Sigma.mk i ⁻¹' range x := by
  ext y
  simp only [mem_specialPoints_iff, Sum.exists, point_sumElim_inl, point_sumElim_inr, mem_union,
    mem_preimage, mem_range]
  tauto

end SumElim

/-- **Adding a finite set of points as marks.** Let `S` be a finite set of points of the
normalization, none of them a flag point or a mark of `m`. Numbering its points by `Fin r` gives a
marking `m'` labelled by `L ⊕ Fin r` whose marks `inl l` are those of `m` and whose marks `inr k`
are exactly the points of `S`. On each component `i`, `m'` has as special points those of `m`
and the points of `S` lying on `i`. -/
theorem exists_reindex_inl_eq_and_range_eq (m : Marking d L) {S : Set (Σ i, X i)} (hS : S.Finite)
    (hSm : ∀ x ∈ S, x ∉ flagPointSet d ∧ ∀ l, x ≠ m.point l) :
    ∃ (r : ℕ) (m' : Marking d (L ⊕ Fin r)), m'.reindex .inl = m ∧
      range (fun k ↦ m'.point (.inr k)) = S ∧
        ∀ i, m'.specialPoints i = m.specialPoints i ∪ Sigma.mk i ⁻¹' S := by
  obtain ⟨r, y, hy, rfl⟩ := hS.fin_param
  exact ⟨r, m.sumElim y hy fun k ↦ hSm _ ⟨k, rfl⟩, reindex_inl_sumElim .., rfl,
    fun i ↦ specialPoints_sumElim ..⟩

/-- **Two markings with common marks merge into one.** Let `m` and `m'` be markings labelled by
`L ⊕ Fin r` and `L ⊕ Fin s` with the same marks of the labels `inl l`. Then there are a marking
`m''` labelled by `L ⊕ Fin k`, for some `k`, and embeddings `e : Fin r ↪ Fin k` and
`e' : Fin s ↪ Fin k` whose ranges cover `Fin k`, such that relabelling `m''` along `e` and `e'`
(and the identity of `L`) gives `m` and `m'`. -/
theorem exists_reindex_sumMap_eq_and_eq {r s : ℕ} (m : Marking d (L ⊕ Fin r))
    (m' : Marking d (L ⊕ Fin s)) (h : ∀ l, m.point (.inl l) = m'.point (.inl l)) :
    ∃ (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k) (m'' : Marking d (L ⊕ Fin k)),
      m''.reindex (Function.Embedding.sumMap (.refl L) e) = m ∧
        m''.reindex (Function.Embedding.sumMap (.refl L) e') = m' ∧
          ∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t := by
  -- The marks `inr t` of `m''` are the points carrying a mark `inr i` of `m` or `inr j` of `m'`,
  -- enumerated; a point can carry both, so `k` can be less than `r + s`.
  let g : Fin r ⊕ Fin s → Σ i, X i :=
    Sum.elim (fun i ↦ m.point (.inr i)) fun j ↦ m'.point (.inr j)
  have hg (a) : g a ∉ flagPointSet d ∧ ∀ l, g a ≠ m.point (.inl l) := by
    rcases a with i | j
    · exact ⟨m.point_notMem_flagPointSet _, fun l h ↦ Sum.inr_ne_inl (m.point_injective h)⟩
    · exact ⟨m'.point_notMem_flagPointSet _, fun l h' ↦ Sum.inr_ne_inl (m'.point_injective
        (h'.trans (h l)))⟩
  obtain ⟨k, m'', hm'', hr, -⟩ := (m.reindex .inl).exists_reindex_inl_eq_and_range_eq
    (finite_range g) fun _ ⟨a, ha⟩ ↦ ha ▸ by
      simpa only [point_reindex, Function.Embedding.inl_apply] using hg a
  -- Each `g a` is the mark of a label `idx a` of `m''`, and every new label of `m''` is one.
  have hmem (a) : ∃ t, m''.point (.inr t) = g a := by
    rw [← mem_range (f := fun t ↦ m''.point (.inr t)), hr]
    exact mem_range_self a
  choose idx hidx using hmem
  have hinl (l : L) : m''.point (.inl l) = m.point (.inl l) := by
    simpa only [point_reindex, Function.Embedding.inl_apply] using congrArg (point · l) hm''
  let e : Fin r ↪ Fin k := ⟨idx ∘ Sum.inl, fun i j hij ↦ Sum.inr_injective <| m.point_injective <|
    (hidx (.inl i)).symm.trans ((congrArg (m''.point ∘ Sum.inr) hij).trans (hidx (.inl j)))⟩
  let e' : Fin s ↪ Fin k := ⟨idx ∘ Sum.inr, fun i j hij ↦ Sum.inr_injective <| m'.point_injective <|
    (hidx (.inr i)).symm.trans ((congrArg (m''.point ∘ Sum.inr) hij).trans (hidx (.inr j)))⟩
  refine ⟨k, e, e', m'', ext fun l ↦ ?_, ext fun l ↦ ?_, fun t ↦ ?_⟩
  rotate_left 2
  · obtain ⟨a, ha⟩ : m''.point (.inr t) ∈ range g := hr ▸ mem_range_self t
    have hat : idx a = t := Sum.inr_injective (m''.point_injective ((hidx a).trans ha))
    rcases a with i | j
    exacts [.inl ⟨i, hat⟩, .inr ⟨j, hat⟩]
  all_goals
    rcases l with l | i <;>
    simp only [point_reindex, Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr,
      Function.Embedding.refl_apply, hinl]
  · exact hidx (.inl i)
  · exact h l
  · exact hidx (.inr i)

/-! ### Tails and bridges to contract -/

section TailBridge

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
noncomputable def flag (h : m.IsContractibleTail v) : Flag × Bool :=
  h.exists_flagPoint_fst_eq_iff.choose

/-- The flag points on a tail with at most one mark are its chosen flag point `h.flag`: this is
the hypothesis on flag points of `TauCeti.NodalGluing.Marking.contractTail`. -/
theorem flagPoint_fst_eq_iff (h : m.IsContractibleTail v) (p : Flag × Bool) :
    (flagPoint d p).1 = v ↔ p = h.flag :=
  h.exists_flagPoint_fst_eq_iff.choose_spec p

end IsContractibleTail

namespace IsUnmarkedBridge

/-- The two flag points on an unmarked bridge. -/
noncomputable def flags (h : m.IsUnmarkedBridge v) : Fin 2 → Flag × Bool :=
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

end TailBridge

end Marking

end TauCeti.NodalGluing

end
