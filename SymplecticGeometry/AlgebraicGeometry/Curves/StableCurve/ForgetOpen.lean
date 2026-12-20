/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.InjectiveContraction
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.ProjOpen
import TauCeti.Topology.Maps.DomRestrict

/-!
# Forgetting marks is open where nothing is contracted

For an embedding of labels `e : L' ↪ L` with at least three labels in `L'`, let `S` be the set of
points of `Moduli L` whose stable trees stay stable with only the marks of the labels of `L'`
(`StableCurve.isOpen_setOfPred_isStable_reindex`). Forgetting along `e` is an open map on `S`
(`SymplecticGeometry.StableCurve.isOpenMap_forget_restrict`): if forgetting some marks of a curve
contracts no component, the forgotten marks can be followed into every nearby curve with the
remaining marks.

The proof forgets one label at a time, by induction on the number of labels outside the range of
`e`. Forgetting a label `a` is forgetting along the bijection
`Equiv.optionSubtypeNe a : Option {b // b ≠ a} ≃ L`, a homeomorphism of the spaces of stable
curves (`StableCurve.forgetHomeomorph`), followed by the projection `proj` of
the universal curve. If forgetting `a` keeps a stable tree stable, the mark `a` is not on a
component with two nodes and no other mark: the new sphere of `TreeCurve.bubbleNode` becomes an
unmarked bridge once its mark is forgotten (`TreeCurve.isUnmarkedBridge_reindex_bubbleNode_none`).
So the point lies off the node locus (`StableCurve.notMem_nodeLocus_of_isStable_reindex_some`),
where `proj` sends neighbourhoods to neighbourhoods (`StableCurve.image_proj_mem_nhds`). The
stability of the remaining marks passes to every intermediate set of labels
(`TreeCurve.IsStable.of_reindex`), and to the image under forgetting
(`StableCurve.forget_mem_setOfPred_isStable_reindex`), so the induction goes on.

## Main results

* `SymplecticGeometry.StableCurve.image_forget_mem_nhds`: at a point whose stable trees keep the
  remaining marks stable, forgetting marks sends neighbourhoods to neighbourhoods.
* `SymplecticGeometry.StableCurve.isOpenMap_forget_restrict`: the restriction of forgetting marks
  to the set of such points is an open map.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26, for
  following added points into nearby domains.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Function Set Filter Topology TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L L' L'' : Type*}

/-- **Forgetting the new mark at a node does not keep the tree stable.** For a node `x` of the
glued curve of `C`, the tree `C.addMark x` with the mark `none` forgotten is not stable: the new
sphere becomes a bridge with no mark. -/
theorem not_isStable_reindex_some_addMark [DecidableEq L] [Fintype L] {C : TreeCurve L}
    {x : GluedCurve C.data} (hx : x ∈ nodeSet C.data) :
    ¬ ((C.addMark x).reindex Function.Embedding.some).IsStable := by
  obtain ⟨f, rfl⟩ := (mem_nodeSet _ x).1 hx
  rw [addMark_nodeOfFlag]
  exact fun h ↦ h.not_isUnmarkedBridge none (isUnmarkedBridge_reindex_bubbleNode_none C f)

end TreeCurve

variable {L L' L'' : Type*} [Fintype L] [Fintype L'] [Fintype L'']

/-- **Where forgetting the moving point keeps the tree stable, the point is not a node.** A point
`w` of the universal curve `Moduli (Option L)` whose stable trees stay stable with the mark `none`
forgotten is not in the node locus. -/
theorem notMem_nodeLocus_of_isStable_reindex_some {w : Moduli (Option L)}
    (hw : ∀ (C : TreeCurve (Option L)) (hC : C.IsStable), C.toModuli hC = w →
      (C.reindex Function.Embedding.some).IsStable) :
    w ∉ nodeLocus L := by
  classical
  intro hwn
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq w
  have hL : 3 ≤ Fintype.card L := by
    simpa using (C.reindex Function.Embedding.some).three_le_card_of_isStable (hw C hC hCw)
  obtain ⟨D, hD, hDw⟩ := TreeCurve.exists_toModuli_eq (proj hL w)
  obtain ⟨x, hx⟩ := TreeCurve.exists_toModuli_addMark_eq hD hDw.symm
  rw [← hx, TreeCurve.toModuli_addMark_mem_nodeLocus_iff hD] at hwn
  exact TreeCurve.not_isStable_reindex_some_addMark hwn (hw _ _ hx)

/-- **Forgetting marks keeps the stability of fewer marks.** If the stable trees of a point `w` of
`Moduli L` stay stable with only the marks of the labels of `L''`, embedded through
`e' : L'' ↪ L'` and `e : L' ↪ L`, then the stable trees of its image under forgetting along `e`
stay stable with only the marks of the labels of `L''`. -/
theorem forget_mem_setOfPred_isStable_reindex (e' : L'' ↪ L') (e : L' ↪ L)
    (h : 3 ≤ Fintype.card L') {w : Moduli L}
    (hw : ∀ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w →
      (C.reindex (e'.trans e)).IsStable) :
    ∀ (C : TreeCurve L') (hC : C.IsStable), C.toModuli hC = forget e h w →
      (C.reindex e').IsStable := by
  intro C' hC' hC'w
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  have he : (C.reindex e).IsStable :=
    TreeCurve.IsStable.of_reindex (e := e')
      (by simpa only [TreeCurve.reindex_reindex] using hw C hC rfl)
  rw [C.toModuli_reindex e hC he] at hC'w
  rw [TreeCurve.isStable_reindex_iff_of_toModuli_eq e' hC' he hC'w, TreeCurve.reindex_reindex]
  exact hw C hC rfl

/-- **Forgetting marks sends neighbourhoods to neighbourhoods where nothing is contracted.** Let
`e : L' ↪ L` be an embedding of labels with at least three labels in `L'`, and `w` a point of
`Moduli L` whose stable trees stay stable with only the marks of the labels of `L'`. Then the
image under `forget e h` of every neighbourhood of `w` is a neighbourhood of `forget e h w`. -/
theorem image_forget_mem_nhds (e : L' ↪ L) (h : 3 ≤ Fintype.card L') {w : Moduli L}
    (hw : ∀ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w → (C.reindex e).IsStable)
    {U : Set (Moduli L)} (hU : U ∈ 𝓝 w) :
    forget e h '' U ∈ 𝓝 (forget e h w) := by
  classical
  -- Induction on the number `n` of labels of `L` outside the range of `e`.
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card L = Fintype.card L' + n :=
    Nat.exists_eq_add_of_le (Fintype.card_le_of_embedding e)
  induction n generalizing L with
  | zero =>
    have hb : Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, hn.symm⟩
    have hσ : (Equiv.ofBijective e hb).toEmbedding = e := by ext; simp
    simpa [hσ] using (forgetHomeomorph (Equiv.ofBijective e hb) h).isOpenMap.image_mem_nhds hU
  | succ n ih =>
    -- A label `a` outside the range of `e`, and `e` through the labels other than `a`.
    obtain ⟨a, ha⟩ : ∃ a, a ∉ range e := by
      by_contra! H
      have := Fintype.card_le_of_surjective e fun a ↦ H a
      omega
    set σ := Equiv.optionSubtypeNe a
    let j : {b // b ≠ a} ↪ L := Function.Embedding.subtype _
    let e' : L' ↪ {b // b ≠ a} := e.codRestrict {b | b ≠ a} fun l hl ↦ ha ⟨l, hl⟩
    have hee : e = e'.trans j := rfl
    have hj : j = Function.Embedding.some.trans σ.toEmbedding := by ext; simp [σ, j]
    have hcard : Fintype.card {b // b ≠ a} + 1 = Fintype.card L := by
      rw [← Fintype.card_option, Fintype.card_congr σ]
    have h'' : 3 ≤ Fintype.card {b // b ≠ a} := by
      have := Fintype.card_le_of_embedding e'
      omega
    have h₁ : 3 ≤ Fintype.card (Option {b // b ≠ a}) := by
      rw [Fintype.card_option]
      omega
    -- Forgetting along `j` is forgetting along `σ`, then `proj`.
    have hforget : forget j h'' = proj h'' ∘ forget σ.toEmbedding h₁ := by
      rw [proj_def, ← forget_trans, ← hj]
    have hwj : ∀ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w →
        (C.reindex (Function.Embedding.some.trans σ.toEmbedding)).IsStable := fun C hC hCw ↦ by
      rw [← hj]
      exact TreeCurve.IsStable.of_reindex (e := e')
        (by simpa only [TreeCurve.reindex_reindex, ← hee] using hw C hC hCw)
    have hU₁ : forget σ.toEmbedding h₁ '' U ∈ 𝓝 (forget σ.toEmbedding h₁ w) := by
      simpa using (forgetHomeomorph σ h₁).isOpenMap.image_mem_nhds hU
    have hU₂ : forget j h'' '' U ∈ 𝓝 (forget j h'' w) := by
      rw [hforget, image_comp, comp_apply]
      exact image_proj_mem_nhds h'' (notMem_nodeLocus_of_isStable_reindex_some
        (forget_mem_setOfPred_isStable_reindex _ _ h₁ hwj)) hU₁
    have hw' := forget_mem_setOfPred_isStable_reindex e' j h'' (hee ▸ hw)
    have := ih e' hw' hU₂ (by omega)
    rwa [← image_comp, ← comp_apply (f := forget e' h), ← forget_trans, ← hee] at this

/-- **Forgetting marks is open where nothing is contracted.** For an embedding of labels
`e : L' ↪ L` with at least three labels in `L'`, the restriction of `forget e h` to the open set
of points whose stable trees stay stable with only the marks of the labels of `L'`
(`isOpen_setOfPred_isStable_reindex`) is an open map. -/
theorem isOpenMap_forget_restrict (e : L' ↪ L) (h : 3 ≤ Fintype.card L') :
    IsOpenMap ({w : Moduli L | ∀ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w →
      (C.reindex e).IsStable}.domRestrict (forget e h)) :=
  TauCeti.isOpenMap_domRestrict_iff.2 fun _ hw _ ht ↦ image_forget_mem_nhds e h hw
    (inter_mem ht ((isOpen_setOfPred_isStable_reindex e).mem_nhds hw))

end SymplecticGeometry.StableCurve

end
