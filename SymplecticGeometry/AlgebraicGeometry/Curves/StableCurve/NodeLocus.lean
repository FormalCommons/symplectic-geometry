/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree

/-!
# The node locus of the universal curve

This file describes, by cross ratios, the points of the universal curve `Moduli (Option L)` at
which the moving mark sits at a node of its fibre, and reads them off the fibre homeomorphism
`TreeCurve.fiberHomeomorph` of `UniversalCurve.lean`.

The node locus `nodeLocus L` of the universal curve is described by cross ratios: a point lies in
it when the labels split into two sets, of at least two labels each, such that the cross ratio of
`(none, some b, some a, some a')` is `∞` whenever `a` and `a'` lie in one set and `b` in the
other. This is a closed condition (`isClosed_nodeLocus`). On the fibre over a stable tree `C` it
picks out the nodes (`fiberHomeomorph_symm_mem_nodeSet_iff`). At the node of a flag `f`, split the
labels by the two sides of `f`: on the new sphere the new mark sits at `1`, the labels of one side
at `0` and those of the other at `∞`, so each such cross ratio is `cr 1 p q q = ∞`. At the mark of
a label `i`, the new component carries `none`, `i` and the rest at `1`, `0` and `∞`, so the
quadruple `(none, some j, some i, some k)` with `k` on the side of `i` and `j` on the other has
cross ratio `1`. At a point that is not special, take a component on which three marks project to
distinct points; two of them lie in the same set, and a mark of the other set gives a quadruple
whose four projections are distinct, or distinct away from the last two, with cross ratio not `∞`.

## Main definitions

* `SymplecticGeometry.StableCurve.nodeLocus`: the points of the universal curve where the new
  mark sits on a sphere with two nodes and no other mark, described by cross ratios.

## Main results

* `SymplecticGeometry.StableCurve.isClosed_nodeLocus`: the node locus is closed.
* `SymplecticGeometry.StableCurve.markSection_notMem_nodeLocus`: the sections of the marks avoid
  the node locus.
* `SymplecticGeometry.StableCurve.eventually_forall_markSection_ne`: no section of a mark comes
  near a point of the node locus.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_mem_nodeLocus_of_pointToward`,
  `mem_iff_mem_iff_pointToward_eq_of_crossRatios_optionQuad`:
  where the marks project onto a component to two points other than that of `none`, the split of
  the labels by these two points witnesses the node locus, and no other set of labels does.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_addMark_mem_nodeLocus_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.fiberHomeomorph_symm_mem_nodeSet_iff`: the new mark at a
  point of the glued curve of a stable tree is in the node locus exactly at a node, so the node
  locus meets the fibre in the image of the nodes.
* `SymplecticGeometry.StableCurve.TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff`: the image of a
  point under `fiberHomeomorph` is in the node locus exactly when the point is a node.
* `SymplecticGeometry.StableCurve.TreeCurve.not_isStable_reindex_some_addMark`,
  `SymplecticGeometry.StableCurve.notMem_nodeLocus_of_mem_reindexStableLocus`: forgetting the new
  mark at a node leaves an unmarked bridge, so a point of the universal curve whose stable trees
  stay stable with the new mark forgotten is off the node locus.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

section NodeLocus

variable {L : Type*} [Fintype L]

variable (L) in
/-- **The node locus of the universal curve.** The set of points `w` of `Moduli (Option L)` for
which the labels split into a set `A` and its complement, each with at least two elements, such
that the cross ratio of `w` at every quadruple `(none, some b, some a, some a')` with `a`, `a'` on
one side and `b` on the other is `∞`. In terms of stable trees, these are the points whose tree
carries the mark `none` on a component with no other mark and two nodes: the fibre over the point
of a stable tree `C` meets it in the image of the nodes of `C`
(`TreeCurve.fiberHomeomorph_symm_mem_nodeSet_iff`). -/
def nodeLocus : Set (Moduli (Option L)) :=
  {w : Moduli (Option L) | ∃ A : Set L, (∃ a ∈ A, ∃ a' ∈ A, a ≠ a') ∧ (∃ b ∉ A, ∃ b' ∉ A, b ≠ b') ∧
    ∀ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) →
      (b ∈ A ↔ a ∉ A) →
        (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (optionQuad b a a' hba hba' haa') = OnePoint.infty}

theorem nodeLocus_def : nodeLocus L =
    {w : Moduli (Option L) | ∃ A : Set L, (∃ a ∈ A, ∃ a' ∈ A, a ≠ a') ∧
      (∃ b ∉ A, ∃ b' ∉ A, b ≠ b') ∧
      ∀ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) →
        (b ∈ A ↔ a ∉ A) →
          (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (optionQuad b a a' hba hba' haa') =
            OnePoint.infty} :=
  (rfl)

theorem mem_nodeLocus_iff {w : Moduli (Option L)} :
    w ∈ nodeLocus L ↔ ∃ A : Set L, (∃ a ∈ A, ∃ a' ∈ A, a ≠ a') ∧ (∃ b ∉ A, ∃ b' ∉ A, b ≠ b') ∧
      ∀ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) →
        (b ∈ A ↔ a ∉ A) →
          (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (optionQuad b a a' hba hba' haa') =
            OnePoint.infty :=
  Iff.rfl

/-- **The node locus of the universal curve is closed**: it is a finite union, over the sets of
labels, of sets cut out by conditions `w q = OnePoint.infty` on coordinates. -/
theorem isClosed_nodeLocus : IsClosed (nodeLocus L) := by
  rw [nodeLocus_def, ofPred_exists]
  refine isClosed_iUnion_of_finite fun A ↦ ?_
  simp only [ofPred_and, ofPred_forall]
  refine isClosed_const.inter (isClosed_const.inter ?_)
  repeat refine isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (Moduli.continuous_coe_apply _) continuous_const

/-- **The sections of the marks avoid the node locus.** For a set `A` of labels as in
`nodeLocus L`, take a second label `a'` on the side of `i` and a label `b` on the other side: the
cross ratio of `markSection i w` at `(none, some b, some i, some a')` is `1`, not `∞`. -/
theorem markSection_notMem_nodeLocus (i : L) (w : Moduli L) : markSection i w ∉ nodeLocus L := by
  intro hmem
  obtain ⟨A, ⟨a₁, ha₁, a₂, ha₂, ha⟩, ⟨b₁, hb₁, b₂, hb₂, hb⟩, hA⟩ := mem_nodeLocus_iff.1 hmem
  -- A label `a'` on the side of `i` other than `i`, and a label `b` on the other side.
  obtain ⟨a', b, hia', ha', hb⟩ :
      ∃ a' b : L, i ≠ a' ∧ (a' ∈ A ↔ i ∈ A) ∧ (b ∈ A ↔ i ∉ A) := by
    by_cases hi : i ∈ A
    · obtain ⟨a', ha'A, hia'⟩ : ∃ a' ∈ A, i ≠ a' := by
        by_cases h : i = a₁
        · exact ⟨a₂, ha₂, h ▸ ha⟩
        · exact ⟨a₁, ha₁, h⟩
      exact ⟨a', b₁, hia', by simp [hi, ha'A], by simp [hi, hb₁]⟩
    · obtain ⟨a', ha'A, hia'⟩ : ∃ a' ∉ A, i ≠ a' := by
        by_cases h : i = b₁
        · exact ⟨b₂, hb₂, h ▸ hb⟩
        · exact ⟨b₁, hb₁, h⟩
      exact ⟨a', a₁, hia', by simp [hi, ha'A], by simp [hi, ha₁]⟩
  have hbi : b ≠ i := by rintro rfl; tauto
  have hba' : b ≠ a' := by rintro rfl; tauto
  have h := hA b i a' hbi hba' hia' ha' hb
  rw [markSection_apply_of_eq_none_of_eq_some i w (a := 0) (b := 2) (by simp) (by simp)] at h
  simp at h

open Topology in
/-- **No section of a mark comes near a point of the node locus.** For `x ∈ nodeLocus L` and any
`b : Moduli L`, every `(b', y)` near `(b, x)` has `markSection i b' ≠ y` for every label `i`: the
sections are continuous and avoid the node locus (`markSection_notMem_nodeLocus`). -/
theorem eventually_forall_markSection_ne {x : Moduli (Option L)} (hx : x ∈ nodeLocus L)
    (b : Moduli L) : ∀ᶠ p in 𝓝 (b, x), ∀ i, markSection i p.1 ≠ p.2 :=
  Filter.eventually_all.2 fun i ↦ (isOpen_ne_fun ((continuous_markSection i).comp continuous_fst)
    continuous_snd).mem_nhds fun (h : markSection i b = x) ↦
      markSection_notMem_nodeLocus i b (h ▸ hx)

end NodeLocus

namespace TreeCurve

section NodeLocus

variable {L : Type*} {C : TreeCurve L} [Fintype L]

omit [Fintype L] in
/-- **Cross ratios of the node locus from projections onto a component.** On a component `v` of a
tree with labels `Option L`, let the marks of the labels in `A` project to `P₁`, those of the
other labels to `P₂ ≠ P₁`, and the mark `none` to neither. Then the cross ratio at
`(none, some b, some a, some a')` is `∞` whenever `a` and `a'` lie on one side of `A` and `b` on
the other: on `v` the last two points agree and the first three are distinct. -/
theorem crossRatios_optionQuad_eq_infty_of_pointToward {D : TreeCurve (Option L)} {v : D.V}
    {A : Set L} {P₁ P₂ : OnePoint ℂ} (hP : P₁ ≠ P₂) (h₁ : D.pointToward v none ≠ P₁)
    (h₂ : D.pointToward v none ≠ P₂) (hA : ∀ e ∈ A, D.pointToward v (some e) = P₁)
    (hAc : ∀ e ∉ A, D.pointToward v (some e) = P₂) {b a a' : L} (hba : b ≠ a) (hba' : b ≠ a')
    (haa' : a ≠ a') (ha' : a' ∈ A ↔ a ∈ A) (hb : b ∈ A ↔ a ∉ A) :
    D.crossRatios (optionQuad b a a' hba hba' haa') = OnePoint.infty := by
  have hn (e : L) : D.pointToward v none ≠ D.pointToward v (some e) := by
    by_cases he : e ∈ A <;> simp [hA, hAc, he, h₁, h₂]
  have hside : D.pointToward v (some a') = D.pointToward v (some a) ∧
      D.pointToward v (some b) ≠ D.pointToward v (some a) := by
    by_cases haA : a ∈ A <;> simp [hA, hAc, haA, ha', hb, hP, hP.symm]
  simp only [crossRatios_eq_infty_iff_of_pairwise_ne (v := v), coe_optionQuad, Matrix.cons_val,
    hn, hside, ne_eq, not_false_eq_true]

/-- **A point of the universal curve read off a component is in the node locus.** For a stable
tree `D` with labels `Option L` and a component `v`, let the marks of the labels in `A` project to
`P₁`, those of the other labels to `P₂ ≠ P₁`, and the mark `none` to neither, with at least two
labels in `A` and two outside it. Then the point of `D` lies in `nodeLocus L`. -/
theorem toModuli_mem_nodeLocus_of_pointToward {D : TreeCurve (Option L)} (hD : D.IsStable)
    {v : D.V} {A : Set L} {P₁ P₂ : OnePoint ℂ} (hP : P₁ ≠ P₂) (h₁ : D.pointToward v none ≠ P₁)
    (h₂ : D.pointToward v none ≠ P₂) (hA : ∀ e ∈ A, D.pointToward v (some e) = P₁)
    (hAc : ∀ e ∉ A, D.pointToward v (some e) = P₂) (hA₂ : ∃ a ∈ A, ∃ a' ∈ A, a ≠ a')
    (hAc₂ : ∃ b ∉ A, ∃ b' ∉ A, b ≠ b') :
    D.toModuli hD ∈ nodeLocus L := by
  refine mem_nodeLocus_iff.2 ⟨A, hA₂, hAc₂, fun b a a' hba hba' haa' ha' hb ↦ ?_⟩
  rw [coe_toModuli]
  exact crossRatios_optionQuad_eq_infty_of_pointToward hP h₁ h₂ hA hAc hba hba' haa' ha' hb

/-- **The set of labels of the node locus at a component is determined by projections.** For a
stable tree `D` with labels `Option L` and a component `v`, let the mark of every label `some j`
project onto `v` to `P₁` or `P₂`, and the mark `none` to neither. Let `A` be a set of labels, with
a label in it and one outside it, such that the cross ratio at `(none, some b, some a, some a')` is
`∞` whenever `a` and `a'` lie on one side of `A` and `b` on the other. Then two labels lie on the
same side of `A` exactly when their marks project to the same point of `v`; so `A` is the set of
labels whose marks project to `P₁`, or the set of those that project to `P₂`. This is a converse
to `toModuli_mem_nodeLocus_of_pointToward`. -/
theorem mem_iff_mem_iff_pointToward_eq_of_crossRatios_optionQuad {D : TreeCurve (Option L)}
    (hD : D.IsStable) {v : D.V} {A : Set L} {P₁ P₂ : OnePoint ℂ}
    (h₁ : D.pointToward v none ≠ P₁) (h₂ : D.pointToward v none ≠ P₂)
    (hP : ∀ j, D.pointToward v (some j) = P₁ ∨ D.pointToward v (some j) = P₂)
    (hAin : ∃ a, a ∈ A) (hAout : ∃ b, b ∉ A)
    (hA : ∀ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) →
      (b ∈ A ↔ a ∉ A) → D.crossRatios (optionQuad b a a' hba hba' haa') = OnePoint.infty)
    (j k : L) :
    (j ∈ A ↔ k ∈ A) ↔ D.pointToward v (some j) = D.pointToward v (some k) := by
  have hn (j : L) : D.pointToward v none ≠ D.pointToward v (some j) := by
    rcases hP j with h | h <;> rw [h] <;> assumption
  -- Each point of `v` is missed by the mark of some label of `L`.
  have hm (P : OnePoint ℂ) : ∃ m : L, D.pointToward v (some m) ≠ P := by
    obtain ⟨i, i', hii', hi, hi'⟩ := exists_pointToward_ne_ne hD v (D.pointToward v none)
    have hsome (x : Option L) (h₀ : D.pointToward v x ≠ D.pointToward v none)
        (hx : D.pointToward v x ≠ P) : ∃ m : L, D.pointToward v (some m) ≠ P := by
      cases x with
      | none => exact absurd rfl h₀
      | some m => exact ⟨m, hx⟩
    by_cases h : D.pointToward v i = P
    · exact hsome i' hi' fun h' ↦ hii' (h.trans h'.symm)
    · exact hsome i hi h
  -- Two labels whose marks project to the same point lie on the same side of `A`: otherwise a
  -- label `m` projecting elsewhere gives a quadruple whose cross ratio is not `∞`.
  have same (j k : L) (hjk : D.pointToward v (some j) = D.pointToward v (some k)) :
      (j ∈ A ↔ k ∈ A) := by
    by_contra hne
    obtain ⟨m, hm⟩ := hm (D.pointToward v (some j))
    have hmj : m ≠ j := by rintro rfl; exact hm rfl
    have hmk : m ≠ k := by rintro rfl; exact hm hjk.symm
    have hjk' : j ≠ k := by rintro rfl; exact hne Iff.rfl
    by_cases hmA : m ∈ A ↔ j ∈ A
    · refine crossRatios_ne_infty_of_pointToward_eq (v := v) ?_ ?_ ?_
        (hA k j m hjk'.symm hmk.symm hmj.symm hmA (by tauto))
      · simpa using hjk.symm
      · simpa using hn j
      · simpa using hm
    · refine crossRatios_ne_infty_of_pointToward_eq (v := v) ?_ ?_ ?_
        (hA j k m hjk' hmj.symm hmk.symm (by tauto) (by tauto))
      · simpa using hjk
      · simpa using hn k
      · simpa [← hjk] using hm
  refine ⟨fun h ↦ ?_, same j k⟩
  by_contra hjk
  -- Otherwise every label projects where `j` or `k` does, so all lie on the side of `j`.
  have hall (l : L) : l ∈ A ↔ j ∈ A := by
    have hl : D.pointToward v (some l) = D.pointToward v (some j) ∨
        D.pointToward v (some l) = D.pointToward v (some k) := by
      rcases hP l with hl | hl <;> rcases hP j with hj | hj <;> rcases hP k with hk | hk <;>
        first
        | exact Or.inl (hl.trans hj.symm)
        | exact Or.inr (hl.trans hk.symm)
        | exact absurd (hj.trans hk.symm) hjk
    rcases hl with hl | hl
    · exact same l j hl
    · exact (same l k hl).trans h.symm
  obtain ⟨a, ha⟩ := hAin
  obtain ⟨b, hb⟩ := hAout
  exact hb ((hall b).2 ((hall a).1 ha))

open Classical in
/-- **The new mark at a node lies in the node locus**, with the labels split by the two sides of
the node. -/
private theorem toModuli_bubbleNode_mem_nodeLocus (hC : C.IsStable) (f : C.Flag) :
    (C.bubbleNode f).toModuli (IsStable.bubbleNode C f hC) ∈ nodeLocus L := by
  set A : Set L := {j | C.pointToward (C.data.snd f) j = (sndPoint C.data f).2}
  have hp (j : L) : (C.bubbleNode f).pointToward none (some j) =
      if j ∈ A then ((0 : ℂ) : OnePoint ℂ) else OnePoint.infty :=
    pointToward_bubbleNode_none_some f j
  -- On the new sphere the new mark sits at `1`, the labels of `A` at `0` and the others at `∞`.
  refine toModuli_mem_nodeLocus_of_pointToward _ (v := none) (A := A)
    (P₁ := ((0 : ℂ) : OnePoint ℂ)) (P₂ := OnePoint.infty) (OnePoint.coe_ne_infty _)
    (by rw [pointToward_bubbleNode_none_none]; simp)
    (by rw [pointToward_bubbleNode_none_none]; exact OnePoint.coe_ne_infty _)
    (fun j hj ↦ by rw [hp, ite_eq_left hj]) (fun j hj ↦ by rw [hp, ite_eq_right hj]) ?_ ?_
  · -- Two marks lie beyond the branch `(f, true)`, on the side of `C.data.fst f`.
    obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC (f, true)
    rw [serreGraph_src_true] at hi hj
    have hmem {k : L} (hk : (serreGraph C.data).Crosses (C.data.snd f) (C.marking.point k).1
        (f, true)) : k ∈ A :=
      (pointToward_data_snd_eq_sndPoint_iff f k).2 hk
    exact ⟨i, hmem hi, j, hmem hj, hij⟩
  · -- Two marks lie beyond the branch `(f, false)`, on the side of `C.data.snd f`.
    obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC (f, false)
    rw [serreGraph_src_false] at hi hj
    have hnmem {k : L} (hk : (serreGraph C.data).Crosses (C.data.fst f) (C.marking.point k).1
        (f, false)) : k ∉ A := by
      intro hkA
      have h := pointToward_bubbleNode_none_some_of_crosses_false hk
      rw [hp, ite_eq_left hkA] at h
      exact OnePoint.coe_ne_infty _ h
    exact ⟨i, hnmem hi, j, hnmem hj, hij⟩

variable [DecidableEq L]

omit [Fintype L] in
/-- **The new mark at a mark does not satisfy the condition of the node locus.** For labels `j`
and `k` other than `i`, the cross ratio of `(none, some j, some i, some k)` in `C.bubbleMark i` is
`1`: on the new component the four marks sit at `1`, `∞`, `0`, `∞`. -/
private theorem crossRatios_bubbleMark_optionQuad {i j k : L} (hji : j ≠ i) (hjk : j ≠ k)
    (hik : i ≠ k) :
    (C.bubbleMark i).crossRatios (optionQuad j i k hji hjk hik) = ((1 : ℂ) : OnePoint ℂ) := by
  have e0 : (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i)
      (optionQuad j i k hji hjk hik 0) = ((1 : ℂ) : OnePoint ℂ) := by
    simp
  have e1 : (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i)
      (optionQuad j i k hji hjk hik 1) = OnePoint.infty := by
    simp [hji]
  have e2 : (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i)
      (optionQuad j i k hji hjk hik 2) = ((0 : ℂ) : OnePoint ℂ) := by
    simp
  have e3 : (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i)
      (optionQuad j i k hji hjk hik 3) = OnePoint.infty := by
    simp [hik.symm]
  exact (crossRatios_eq_one_iff_of_pairwise_ne (by rw [e0, e1]; simp) (by rw [e0, e2]; simp)
    (by rw [e1, e2]; simp)).2 (e3.trans e1.symm)

/-- **The new mark at a point of the glued curve is in the node locus exactly at a node.** For a
stable tree `C` and a point `x` of its glued curve, the point of `C.addMark x` lies in
`nodeLocus L` exactly when `x` is a node. -/
theorem toModuli_addMark_mem_nodeLocus_iff (hC : C.IsStable) (x : GluedCurve C.data) :
    (C.addMark x).toModuli (hC.addMark x) ∈ nodeLocus L ↔ x ∈ nodeSet C.data := by
  rw [mem_nodeLocus_iff, coe_toModuli]
  refine ⟨fun ⟨A, ⟨a₁, ha₁, a₂, ha₂, ha⟩, ⟨b₁, hb₁, b₂, hb₂, hb⟩, H⟩ ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx
    obtain ⟨f, rfl⟩ | ⟨i, rfl⟩ | ⟨v, z, hz, rfl⟩ := C.marking.exists_eq_nodeOfFlag_or x
    · exact hx ((mem_nodeSet _ _).2 ⟨f, rfl⟩)
    · -- At the mark of `i`: a label `k ≠ i` on the side of `i` and a label `j` on the other side.
      obtain ⟨j, k, hji, hki, hjk, hk, hj⟩ : ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (k ∈ A ↔ i ∈ A) ∧
          (j ∈ A ↔ i ∉ A) := by
        by_cases hi : i ∈ A
        · obtain ⟨k, hk, hki⟩ : ∃ k ∈ A, k ≠ i := by
            by_cases h : a₁ = i
            · exact ⟨a₂, ha₂, fun h' ↦ ha (h.trans h'.symm)⟩
            · exact ⟨a₁, ha₁, h⟩
          exact ⟨b₁, k, fun h ↦ hb₁ (h ▸ hi), hki, fun h ↦ hb₁ (h ▸ hk), by tauto, by tauto⟩
        · obtain ⟨k, hk, hki⟩ : ∃ k ∉ A, k ≠ i := by
            by_cases h : b₁ = i
            · exact ⟨b₂, hb₂, fun h' ↦ hb (h.trans h'.symm)⟩
            · exact ⟨b₁, hb₁, h⟩
          exact ⟨a₁, k, fun h ↦ hi (h ▸ ha₁), hki, fun h ↦ hk (h ▸ ha₁), by tauto, by tauto⟩
      have h := H j i k hji hjk hki.symm hk hj
      rw [addMark_mk_marking_point, crossRatios_bubbleMark_optionQuad] at h
      exact OnePoint.coe_ne_infty _ h
    · -- At a point that is not special: the new mark projects onto `v` away from all marks.
      rw [addMark_mk_of_notMem C v z hz] at H
      have hzp (j : L) : z ≠ C.pointToward v j :=
        fun h ↦ hz (h ▸ C.pointToward_mem_specialPoints v j)
      -- A cross ratio `(none, some b, some c, some c')` read on `v`, with the projections of `b`
      -- and `c`, and of `c` and `c'`, distinct, is not `∞`.
      have key (b c c' : L) (hcc' : c ≠ c') (hc' : c' ∈ A ↔ c ∈ A) (hb : b ∈ A ↔ c ∉ A)
          (hbc : C.pointToward v b ≠ C.pointToward v c)
          (hcp : C.pointToward v c ≠ C.pointToward v c') : False := by
        have h := H b c c' (by rintro rfl; tauto) (by rintro rfl; tauto) hcc' hc' hb
        have h' := (crossRatios_eq_infty_iff_of_pairwise_ne (C := C.markAt v z hz) (v := v)
          (by simpa [pointToward_markAt_none_self, pointToward_markAt_some] using hzp b)
          (by simpa [pointToward_markAt_none_self, pointToward_markAt_some] using hzp c)
          (by simpa [pointToward_markAt_some] using hbc)).1 h
        simp only [coe_optionQuad, Matrix.cons_val, pointToward_markAt_some] at h'
        exact hcp h'.symm
      -- Two of three labels with distinct projections onto `v` lie on the same side of `A`.
      obtain ⟨t, ht⟩ := exists_embedding_injective_pointToward hC v
      obtain ⟨k, l, hkl, hkl'⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun m ↦ t m ∈ A) (by simp)
      replace hkl' : t l ∈ A ↔ t k ∈ A := iff_of_eq hkl'.symm
      have hp : C.pointToward v (t k) ≠ C.pointToward v (t l) := ht.ne hkl
      obtain ⟨b, hb⟩ : ∃ b, b ∈ A ↔ t k ∉ A := by
        by_cases h : t k ∈ A
        · exact ⟨b₁, by tauto⟩
        · exact ⟨a₁, by tauto⟩
      by_cases hbk : C.pointToward v b = C.pointToward v (t k)
      · exact key b (t l) (t k) (t.injective.ne hkl.symm) hkl'.symm (by tauto)
          (fun h ↦ hp (hbk.symm.trans h))
          hp.symm
      · exact key b (t k) (t l) (t.injective.ne hkl) hkl' hb hbk hp
  · obtain ⟨f, rfl⟩ := (mem_nodeSet _ _).1 hx
    have h := toModuli_bubbleNode_mem_nodeLocus hC f
    rw [mem_nodeLocus_iff, coe_toModuli] at h
    rwa [addMark_nodeOfFlag]

/-- **The node locus meets each fibre in the nodes.** For a stable tree of spheres `C`, a point of
the fibre of `proj` over the point of `C` lies in `nodeLocus L` exactly when its preimage under
`fiberHomeomorph` is a node of the glued curve of `C`. -/
theorem fiberHomeomorph_symm_mem_nodeSet_iff (hC : C.IsStable)
    (w : proj (C.three_le_card_of_isStable hC) ⁻¹' {C.toModuli hC}) :
    (fiberHomeomorph hC).symm w ∈ nodeSet C.data ↔ (w : Moduli (Option L)) ∈ nodeLocus L := by
  conv_rhs => rw [← (fiberHomeomorph hC).apply_symm_apply w]
  rw [fiberHomeomorph_apply, coe_toFiber, toModuli_addMark_mem_nodeLocus_iff hC]

/-- **The image of a point is in the node locus exactly at a node.** For a stable tree of spheres
`C`, the image under `fiberHomeomorph` of a point `x` of the glued curve lies in `nodeLocus L`
exactly when `x` is a node. -/
theorem coe_fiberHomeomorph_mem_nodeLocus_iff (hC : C.IsStable) (x : GluedCurve C.data) :
    (fiberHomeomorph hC x : Moduli (Option L)) ∈ nodeLocus L ↔ x ∈ nodeSet C.data := by
  rw [← fiberHomeomorph_symm_mem_nodeSet_iff, Homeomorph.symm_apply_apply]

/-- **Forgetting the new mark at a node does not keep the tree stable.** For a node `x` of the
glued curve of `C`, the tree `C.addMark x` with the mark `none` forgotten is not stable: the new
sphere becomes a bridge with no mark. -/
theorem not_isStable_reindex_some_addMark {x : GluedCurve C.data} (hx : x ∈ nodeSet C.data) :
    ¬ ((C.addMark x).reindex Function.Embedding.some).IsStable := by
  obtain ⟨f, rfl⟩ := (mem_nodeSet _ x).1 hx
  rw [addMark_nodeOfFlag]
  exact fun h ↦ h.not_isUnmarkedBridge none (isUnmarkedBridge_reindex_bubbleNode_none C f)

end NodeLocus

end TreeCurve

section NodeLocus

variable {L : Type*} [Fintype L]

/-- **Where forgetting the moving point keeps the tree stable, the point is not a node.** A point
`w` of the universal curve `Moduli (Option L)` whose stable trees stay stable with the mark `none`
forgotten is not in the node locus. -/
theorem notMem_nodeLocus_of_mem_reindexStableLocus {w : Moduli (Option L)}
    (hw : w ∈ reindexStableLocus (Function.Embedding.some : L ↪ Option L)) :
    w ∉ nodeLocus L := by
  classical
  rw [mem_reindexStableLocus_iff] at hw
  intro hwn
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq w
  have hL : 3 ≤ Fintype.card L := by
    simpa using (C.reindex Function.Embedding.some).three_le_card_of_isStable (hw C hC hCw)
  obtain ⟨D, hD, hDw⟩ := TreeCurve.exists_toModuli_eq (proj hL w)
  obtain ⟨x, hx⟩ := TreeCurve.exists_toModuli_addMark_eq hD hDw.symm
  rw [← hx, TreeCurve.toModuli_addMark_mem_nodeLocus_iff hD] at hwn
  exact TreeCurve.not_isStable_reindex_some_addMark hwn (hw _ _ hx)

end NodeLocus

end SymplecticGeometry.StableCurve

end
