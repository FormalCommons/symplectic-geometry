/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Cochain
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.FlagSum
public import SymplecticGeometry.Order.Extension.Linear
public import SymplecticGeometry.Order.Interval.Basic
import SymplecticGeometry.Data.Finsupp.Basic

/-!
# Reindexing the homotopy colimit along an order embedding

Let `f : S →o S'` be a monotone map of finite partially ordered sets that reflects the order,
`f a ≤ f b → a ≤ b`, that is, an order embedding, and let `A` be an interval diagram of cochain
complexes on `S'`. Pulling `A` back along the pushforward of intervals `NonemptyInterval.map f`
gives an interval diagram on `S`, whose value on `[s, t]` is `A[f s, f t]`. A flag `s₀ < ⋯ < sₚ`
of `S` goes to the flag `f s₀ < ⋯ < f sₚ` of `S'`, which spans the image of the interval
`[s₀, sₚ]`. Flags are recorded in the linear extensions, whose orders need not be compatible with
`f`; but on a flag the order of the linear extension is that of the poset
(`TauCeti.IntervalDiagram.IsFlag.le_iff`), so the image flag lists its vertices in the same order.
The faces of the image flag are therefore the images of the faces, with the same signs, and the
identity of the values on the summands of a flag and of its image is a map of complexes
`TauCeti.IntervalDiagram.hocolimReindex` from the homotopy colimit of the pulled back diagram to
that of `A`, with no sign. For an order isomorphism `e` every flag of `S'` is an image, so the map
is an isomorphism, `TauCeti.IntervalDiagram.hocolimReindexIso`.

The map is stated for a monotone map with the order-reflecting hypothesis rather than for an
`OrderEmbedding`, so that for an order isomorphism `e` the pulled back diagram is the one along
`e.toOrderHom`, as in `TauCeti.IntervalDiagram.tensorAssocIso`.

## Main definitions

* `TauCeti.IntervalDiagram.flagEmbedding`: an order embedding, as a map of linear extensions; it
  carries flags to flags, and only flags (`TauCeti.IntervalDiagram.IsFlag.map`,
  `TauCeti.IntervalDiagram.isFlag_map_flagEmbedding_iff`), and spanned intervals to their images
  (`TauCeti.IntervalDiagram.flagInterval_map_flagEmbedding`). For an order isomorphism, the
  push-forward of functions on finite sets along it is the renaming along the induced equivalence
  of linear extensions
  (`TauCeti.IntervalDiagram.domCongr_finsetCongr_eq_mapDomain_map_flagEmbedding`).
* `TauCeti.IntervalDiagram.hocolimReindex`: the map of homotopy colimits along an order embedding,
  with its value on a summand, `TauCeti.IntervalDiagram.hocolimι_hocolimReindex_f`, on the
  inclusion of a vertex, `TauCeti.IntervalDiagram.vertexHocolimι_hocolimReindex`, its
  naturality, `TauCeti.IntervalDiagram.hocolimReindex_naturality`. After
  `TauCeti.IntervalDiagram.hocolimFlagSum` on an interval `I`, it is `hocolimFlagSum` on the image
  of `I`, of the function pushed forward along the map of flags
  (`TauCeti.IntervalDiagram.hocolimFlagSum_hocolimReindex_f`).
* `TauCeti.IntervalDiagram.hocolimReindexIso`: the isomorphism of homotopy colimits along an order
  isomorphism, with its inverse on a summand,
  `TauCeti.IntervalDiagram.hocolimι_hocolimReindexIso_inv_f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset

universe w v u

namespace TauCeti

namespace IntervalDiagram

variable {S S' : Type w} [PartialOrder S] [PartialOrder S'] (f : S →o S')
  (hf : ∀ ⦃a b⦄, f a ≤ f b → a ≤ b)

/-- An order embedding, given as a monotone map `f` that reflects the order, as a map of the linear
extensions: it carries `a` to `f a`. It is injective, but it need not be monotone for the orders of
the linear extensions; it is on each flag (`IntervalDiagram.IsFlag.flagEmbedding_le_iff`). It is
the order embedding `OrderEmbedding.ofMapLEIff f` read through `linearExtensionEquiv` on both
sides. -/
def flagEmbedding : LinearExtension S ↪ LinearExtension S' :=
  linearExtensionEquiv.symm.toEmbedding.trans <|
    (OrderEmbedding.ofMapLEIff f fun _ _ ↦ ⟨fun h ↦ hf h, fun h ↦ f.mono h⟩).toEmbedding.trans
      linearExtensionEquiv.toEmbedding

lemma flagEmbedding_apply (a : LinearExtension S) :
    flagEmbedding f hf a = toLinearExtension (f (ofLinearExtension a)) := by
  simp [flagEmbedding]

@[simp]
lemma ofLinearExtension_flagEmbedding (a : LinearExtension S) :
    ofLinearExtension (flagEmbedding f hf a) = f (ofLinearExtension a) := by
  rw [flagEmbedding_apply, ofLinearExtension_toLinearExtension]

/-- For an order isomorphism `e`, a finite set of the linear extension of `S'` carried to `S` by
`e.symm` and back by `e` is the set itself. -/
@[simp]
lemma map_flagEmbedding_map_flagEmbedding_symm (e : S ≃o S') (t : Finset (LinearExtension S')) :
    (t.map (flagEmbedding e.symm.toOrderHom fun _ _ h ↦ e.symm.le_iff_le.1 h)).map
      (flagEmbedding e.toOrderHom fun _ _ h ↦ e.le_iff_le.1 h) = t := by
  ext a
  simp [flagEmbedding_apply]

/-- For an order isomorphism `e`, renaming the finite sets of the linear extension of `S` along
the equivalence of linear extensions that `e` induces is the push-forward along the image under
`flagEmbedding`. -/
lemma domCongr_finsetCongr_eq_mapDomain_map_flagEmbedding {M : Type*} [AddCommMonoid M]
    (e : S ≃o S') (g : Finset (LinearExtension S) →₀ M) :
    Finsupp.domCongr (Equiv.finsetCongr e.toEquiv.linearExtensionCongr) g =
      Finsupp.mapDomain (Finset.map (flagEmbedding e.toOrderHom fun _ _ h ↦ e.le_iff_le.1 h))
        g := by
  rw [Finsupp.domCongr_finsetCongr]
  refine congrArg (Finsupp.mapDomain · g) (funext fun s ↦ ?_)
  refine congrArg (Finset.map · s) (Function.Embedding.ext fun x ↦ ?_)
  simp [flagEmbedding_apply, Equiv.linearExtensionCongr_apply]

variable {s : Finset (LinearExtension S)}

/-- The image of a flag under an order embedding is a flag. -/
lemma IsFlag.map (hs : IsFlag s) : IsFlag (s.map (flagEmbedding f hf)) := by
  refine ⟨hs.nonempty.map, ?_⟩
  simp only [mem_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  simpa using (hs.total a ha b hb).imp (fun h ↦ f.mono h) fun h ↦ f.mono h

variable {f hf}

/-- On a flag, the map of linear extensions of an order embedding preserves and reflects the
order. -/
lemma IsFlag.flagEmbedding_le_iff (hs : IsFlag s) {a b : LinearExtension S} (ha : a ∈ s)
    (hb : b ∈ s) : flagEmbedding f hf a ≤ flagEmbedding f hf b ↔ a ≤ b := by
  rw [(hs.map f hf).le_iff (mem_map_of_mem _ ha) (mem_map_of_mem _ hb), hs.le_iff ha hb,
    ofLinearExtension_flagEmbedding, ofLinearExtension_flagEmbedding]
  exact ⟨fun h ↦ hf h, fun h ↦ f.mono h⟩

/-- On a flag, the map of linear extensions of an order embedding preserves and reflects the
strict order. -/
lemma IsFlag.flagEmbedding_lt_iff (hs : IsFlag s) {a b : LinearExtension S} (ha : a ∈ s)
    (hb : b ∈ s) : flagEmbedding f hf a < flagEmbedding f hf b ↔ a < b :=
  lt_iff_lt_of_le_iff_le' (hs.flagEmbedding_le_iff hb ha) (hs.flagEmbedding_le_iff ha hb)

/-- A finite set of the linear extension of `S` is a flag if and only if its image under an order
embedding is a flag. -/
lemma isFlag_map_flagEmbedding_iff : IsFlag (s.map (flagEmbedding f hf)) ↔ IsFlag s := by
  refine ⟨fun hs ↦ ⟨map_nonempty.1 hs.nonempty, fun a ha b hb ↦ ?_⟩, fun hs ↦ hs.map f hf⟩
  have := hs.total _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb)
  simp only [ofLinearExtension_flagEmbedding] at this
  exact this.imp (fun h ↦ hf h) fun h ↦ hf h

/-- The least vertex of the image of a flag is the image of its least vertex. -/
lemma IsFlag.min'_map (hs : IsFlag s) (h : (s.map (flagEmbedding f hf)).Nonempty) :
    (s.map (flagEmbedding f hf)).min' h = flagEmbedding f hf (s.min' hs.nonempty) :=
  le_antisymm (Finset.min'_le _ _ (mem_map_of_mem _ (min'_mem _ _))) (le_min' _ _ _ fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact (hs.flagEmbedding_le_iff (min'_mem _ _) hx).2 (Finset.min'_le _ _ hx))

/-- The greatest vertex of the image of a flag is the image of its greatest vertex. -/
lemma IsFlag.max'_map (hs : IsFlag s) (h : (s.map (flagEmbedding f hf)).Nonempty) :
    (s.map (flagEmbedding f hf)).max' h = flagEmbedding f hf (s.max' hs.nonempty) :=
  le_antisymm (max'_le _ _ _ fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact (hs.flagEmbedding_le_iff hx (max'_mem _ _)).2 (Finset.le_max' _ _ hx))
    (Finset.le_max' _ _ (mem_map_of_mem _ (max'_mem _ _)))

/-- The image of a flag under an order embedding spans the image of its interval. -/
lemma flagInterval_map_flagEmbedding (hs : IsFlag s) :
    flagInterval (hs.map f hf) = (flagInterval hs).map f := by
  ext <;> simp [NonemptyInterval.map, hs.min'_map, hs.max'_map]

/-- If a flag `t` of `S'` is the image of a flag `s` of `S` under an order embedding `f`, the
interval spanned by `t` is the image of the interval spanned by `s`. -/
lemma map_flagInterval_eq_of_map_eq (hs : IsFlag s) {t : Finset (LinearExtension S')}
    (ht : IsFlag t) (hst : s.map (flagEmbedding f hf) = t) :
    (flagInterval hs).map f = flagInterval ht := by
  subst hst
  exact (flagInterval_map_flagEmbedding hs).symm

/-- The number of vertices of a flag below a vertex `a` does not change under an order embedding:
the faces of the image flag come with the same signs as those of the flag. -/
lemma IsFlag.card_filter_map_lt (hs : IsFlag s) {a : LinearExtension S} (ha : a ∈ s) :
    #{j ∈ s.map (flagEmbedding f hf) | j < flagEmbedding f hf a} = #{j ∈ s | j < a} := by
  rw [filter_map, card_map]
  exact congrArg card (filter_congr fun j hj ↦ hs.flagEmbedding_lt_iff hj ha)

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCoproducts.{w} D]

/-- Restricting from an interval `J` to the interval of a flag and including the summand of the
flag in the homotopy colimit does not depend on how the flag is written. -/
lemma map_f_hocolimι_congr [Finite S] (A : IntervalDiagram S (CochainComplex D ℤ))
    {J : NonemptyInterval S} {s t : Finset (LinearExtension S)} (hst : s = t) (hs : IsFlag s)
    (ht : IsFlag t) {p : ℕ} (hp : #s = p + 1) (ht' : #t = p + 1) (h₁ : flagInterval hs ≤ J)
    (h₂ : flagInterval ht ≤ J) (n q : ℤ) (h : n + p = q) :
    (A.map (homOfLE h₁).op).f q ≫ A.hocolimι hs hp n q h =
      (A.map (homOfLE h₂).op).f q ≫ A.hocolimι ht ht' n q h := by
  subst hst
  rfl

variable (f) in
/-- The arrows of an interval diagram pulled back along the pushforward of intervals by a monotone
map `f` are the arrows of the diagram between the image intervals. -/
lemma map_monotone_map_functor_op_comp_map {C : Type u} [Category.{v} C]
    (A : IntervalDiagram S' C) {I J : NonemptyInterval S} (h : I ≤ J) :
    ((NonemptyInterval.monotone_map f).functor.op ⋙ A).map (homOfLE h).op =
      A.map (homOfLE (NonemptyInterval.monotone_map f h)).op :=
  (rfl)

variable [Finite S] [Finite S']

variable (f hf) in
/-- **The reindexing of the homotopy colimit along an order embedding**, given as a monotone map
`f : S →o S'` that reflects the order: the map from the homotopy colimit of an interval diagram `A`
on `S'` pulled back to `S` to the homotopy colimit of `A` which takes the summand `A[f s₀, f sₚ]`
of a flag `s₀ < ⋯ < sₚ` of `S` identically to the summand of its image flag `f s₀ < ⋯ < f sₚ`
(`IntervalDiagram.hocolimι_hocolimReindex_f`). -/
def hocolimReindex (A : IntervalDiagram S' (CochainComplex D ℤ)) :
    hocolim ((NonemptyInterval.monotone_map f).functor.op ⋙ A) ⟶ hocolim A where
  f n := hocolimDesc _ fun s hs p hp q h ↦
    (A.map (homOfLE (flagInterval_map_flagEmbedding (hf := hf) hs).le).op).f q ≫
      A.hocolimι (hs.map f hf) (by rw [card_map, hp]) n q h
  comm' := by
    rintro n _ rfl
    refine hocolim_hom_ext fun s hs p hp q h ↦ ?_
    rw [hocolimι_hocolimDesc_assoc]
    obtain _ | p := p
    · rw [hocolimι_d_of_card_eq_one_assoc, hocolimι_hocolimDesc, Category.assoc,
        hocolimι_d_of_card_eq_one, HomologicalComplex.Hom.comm_assoc]
      simp only [Functor.comp_obj, Functor.op_obj, Monotone.functor_obj]
    · rw [hocolimι_d_assoc, Category.assoc, hocolimι_d]
      simp only [Preadditive.add_comp, Preadditive.sum_comp, Preadditive.zsmul_comp,
        Category.assoc, hocolimι_hocolimDesc, Preadditive.comp_add, Preadditive.comp_sum,
        Preadditive.comp_zsmul, HomologicalComplex.Hom.comm_assoc]
      congr 1
      refine (Fintype.sum_equiv (s.equivMap (flagEmbedding f hf)) _ _ fun i ↦ ?_).symm
      simp only [Finset.equivMap_apply_coe, hs.card_filter_map_lt i.property,
        map_monotone_map_functor_op_comp_map, ← HomologicalComplex.comp_f_assoc, ← Functor.map_comp,
        ← op_comp, homOfLE_comp]
      congr 1
      exact map_f_hocolimι_congr A (map_erase _ _ _) _ _ _ _ _ _ _ _ _

/-- The reindexing of the homotopy colimit along an order embedding `f` is, on the summand of a
flag `s` of `S`, the identity of `A[f s₀, f sₚ]` to the summand of the image flag, up to the
identification of the image of the interval of `s` with the interval of its image. -/
@[reassoc (attr := simp)]
lemma hocolimι_hocolimReindex_f (A : IntervalDiagram S' (CochainComplex D ℤ)) (hs : IsFlag s)
    {p : ℕ} (hp : #s = p + 1) (n q : ℤ) (h : n + p = q) :
    hocolimι ((NonemptyInterval.monotone_map f).functor.op ⋙ A) hs hp n q h ≫
        (hocolimReindex f hf A).f n =
      (A.map (homOfLE (flagInterval_map_flagEmbedding hs).le).op).f q ≫
        A.hocolimι (hs.map f hf) (by rw [card_map, hp]) n q h :=
  hocolimι_hocolimDesc _ _ hs hp q h

/-- The reindexing of the homotopy colimit along an order embedding `f` carries the inclusion of
the value at a vertex `m` of `S` to the inclusion of the value at the vertex `f m` of `S'`. -/
@[reassoc (attr := simp)]
lemma vertexHocolimι_hocolimReindex (A : IntervalDiagram S' (CochainComplex D ℤ)) (m : S) :
    vertexHocolimι ((NonemptyInterval.monotone_map f).functor.op ⋙ A) m ≫
      hocolimReindex f hf A = A.vertexHocolimι (f m) := by
  ext q : 1
  rw [HomologicalComplex.comp_f, vertexHocolimι_f, vertexHocolimι_f, Category.assoc,
    hocolimι_hocolimReindex_f, map_monotone_map_functor_op_comp_map,
    ← HomologicalComplex.comp_f_assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  exact map_f_hocolimι_congr A (by simp [flagEmbedding_apply]) _ _ _ _ _ _ _ _ _

/-- The reindexing of the homotopy colimit along an order embedding is natural in the interval
diagram. -/
@[reassoc]
lemma hocolimReindex_naturality {A A' : IntervalDiagram S' (CochainComplex D ℤ)} (α : A ⟶ A') :
    hocolimMap (Functor.whiskerLeft (NonemptyInterval.monotone_map f).functor.op α) ≫
        hocolimReindex f hf A' =
      hocolimReindex f hf A ≫ hocolimMap α := by
  ext n : 1
  refine hocolim_hom_ext fun s hs p hp q h ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hocolimι_hocolimMap_assoc,
    hocolimι_hocolimReindex_f, hocolimι_hocolimReindex_f_assoc, hocolimι_hocolimMap,
    Functor.whiskerLeft_app, ← HomologicalComplex.comp_f_assoc,
    ← HomologicalComplex.comp_f_assoc, α.naturality]
  simp only [Functor.op_obj, Monotone.functor_obj]

/-- The reindexing of the homotopy colimit along an order embedding `f`, after `hocolimFlagSum` of
the pulled back diagram on an interval `I` of `S`, is `hocolimFlagSum` of `A` on the image interval
`I.map f`, applied to the pushforward `Finsupp.mapDomain` of the function along the map
`s ↦ s.map (flagEmbedding f hf)` of finite sets of linear extensions. -/
@[reassoc]
lemma hocolimFlagSum_hocolimReindex_f (A : IntervalDiagram S' (CochainComplex D ℤ))
    (I : NonemptyInterval S) {p : ℕ} (n q : ℤ) (h : n + p = q)
    (g : Finset (LinearExtension S) →₀ ℤ) :
    hocolimFlagSum ((NonemptyInterval.monotone_map f).functor.op ⋙ A) I p n q h g ≫
        (hocolimReindex f hf A).f n =
      hocolimFlagSum A (I.map f) p n q h (g.mapDomain (Finset.map (flagEmbedding f hf))) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => rw [map_add, Preadditive.add_comp, hg, hg', Finsupp.mapDomain_add, map_add]
  | single s k =>
    rw [Finsupp.mapDomain_single]
    by_cases hflag : ∃ hs : IsFlag s, #s = p + 1 ∧ flagInterval hs ≤ I
    · obtain ⟨hs, hp, hsI⟩ := hflag
      rw [hocolimFlagSum_single _ I hs hp hsI,
        hocolimFlagSum_single A (I.map f) (hs.map f hf) (by rw [card_map, hp])
          ((flagInterval_map_flagEmbedding hs).trans_le (NonemptyInterval.monotone_map f hsI)),
        Preadditive.zsmul_comp, Category.assoc, hocolimι_hocolimReindex_f,
        map_monotone_map_functor_op_comp_map, ← HomologicalComplex.comp_f_assoc,
        ← Functor.map_comp, ← op_comp, homOfLE_comp]
    · rw [hocolimFlagSum_single_eq_zero _ I (fun hs hp hsI ↦ hflag ⟨hs, hp, hsI⟩), zero_comp,
        hocolimFlagSum_single_eq_zero]
      intro ht hp hle
      have hs := isFlag_map_flagEmbedding_iff.1 ht
      refine hflag ⟨hs, by rwa [card_map] at hp, ?_⟩
      rwa [flagInterval_map_flagEmbedding hs, NonemptyInterval.map_le_map_iff f hf] at hle

section Iso

variable (e : S ≃o S') (A : IntervalDiagram S' (CochainComplex D ℤ))

/-- The inverse of the reindexing along an order isomorphism `e`, in degree `n`: on the summand of
a flag `t` of `S'`, the identity of its value to the summand of the flag `e⁻¹ t` of `S`. -/
private def hocolimReindexInvF (n : ℤ) :
    (hocolim A).X n ⟶
      (hocolim ((NonemptyInterval.monotone_map e.toOrderHom).functor.op ⋙ A)).X n :=
  hocolimDesc _ fun t ht p hp q h ↦
    (A.map (homOfLE (map_flagInterval_eq_of_map_eq (ht.map _ fun _ _ h ↦ e.symm.le_iff_le.1 h) ht
      (map_flagEmbedding_map_flagEmbedding_symm e t)).le).op).f q ≫
      hocolimι ((NonemptyInterval.monotone_map e.toOrderHom).functor.op ⋙ A)
        (ht.map _ fun _ _ h ↦ e.symm.le_iff_le.1 h) (by rw [card_map, hp]) n q h

private lemma hocolimReindex_f_hocolimReindexInvF (n : ℤ) :
    (hocolimReindex e.toOrderHom (fun _ _ h ↦ e.le_iff_le.1 h) A).f n ≫ hocolimReindexInvF e A n =
      𝟙 _ := by
  refine hocolim_hom_ext fun s hs p hp q h ↦ ?_
  rw [hocolimι_hocolimReindex_f_assoc, hocolimReindexInvF, hocolimι_hocolimDesc,
    ← HomologicalComplex.comp_f_assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp,
    Category.comp_id]
  have hss := map_flagEmbedding_map_flagEmbedding_symm e.symm s
  rw [OrderIso.symm_symm] at hss
  have hle := flagInterval_mono hs ((hs.map _ _).map _ _) hss.le
  rw [← map_monotone_map_functor_op_comp_map _ _ hle]
  refine (map_f_hocolimι_congr _ hss _ hs _ hp hle le_rfl n q h).trans ?_
  simp

private lemma hocolimReindexInvF_hocolimReindex_f (n : ℤ) :
    hocolimReindexInvF e A n ≫ (hocolimReindex e.toOrderHom (fun _ _ h ↦ e.le_iff_le.1 h) A).f n =
      𝟙 _ := by
  refine hocolim_hom_ext fun t ht p hp q h ↦ ?_
  rw [hocolimReindexInvF, hocolimι_hocolimDesc_assoc, Category.assoc,
    hocolimι_hocolimReindex_f, ← HomologicalComplex.comp_f_assoc, ← Functor.map_comp, ← op_comp,
    homOfLE_comp, Category.comp_id]
  refine (map_f_hocolimι_congr _ (map_flagEmbedding_map_flagEmbedding_symm e t) _ ht _ hp _
    le_rfl n q h).trans ?_
  simp

instance isIso_hocolimReindex :
    IsIso (hocolimReindex e.toOrderHom (fun _ _ h ↦ e.le_iff_le.1 h) A) :=
  have (n : ℤ) : IsIso ((hocolimReindex e.toOrderHom (fun _ _ h ↦ e.le_iff_le.1 h) A).f n) :=
    ⟨hocolimReindexInvF e A n, hocolimReindex_f_hocolimReindexInvF e A n,
      hocolimReindexInvF_hocolimReindex_f e A n⟩
  HomologicalComplex.Hom.isIso_of_components _

/-- **The reindexing of the homotopy colimit along an order isomorphism** `e : S ≃o S'`: the
homotopy colimit of an interval diagram `A` on `S'` pulled back to `S` is isomorphic to that of
`A`, by the identity of the values on the summands of a flag of `S` and of its image flag
(`IntervalDiagram.hocolimι_hocolimReindex_f`,
`IntervalDiagram.hocolimι_hocolimReindexIso_inv_f`). -/
def hocolimReindexIso :
    hocolim ((NonemptyInterval.monotone_map e.toOrderHom).functor.op ⋙ A) ≅ hocolim A :=
  asIso (hocolimReindex e.toOrderHom (fun _ _ h ↦ e.le_iff_le.1 h) A)

@[simp]
lemma hocolimReindexIso_hom :
    (hocolimReindexIso e A).hom = hocolimReindex e.toOrderHom (fun _ _ h ↦ e.le_iff_le.1 h) A :=
  (rfl)

/-- The inverse of `hocolimReindexIso` on the summand of a flag `t` of `S'`: the identity of
`A[t₀, tₚ]` to the summand of the flag `e⁻¹ t₀ < ⋯ < e⁻¹ tₚ` of `S`. -/
@[reassoc (attr := simp)]
lemma hocolimι_hocolimReindexIso_inv_f {t : Finset (LinearExtension S')} (ht : IsFlag t) {p : ℕ}
    (hp : #t = p + 1) (n q : ℤ) (h : n + p = q) :
    A.hocolimι ht hp n q h ≫ (hocolimReindexIso e A).inv.f n =
      (A.map (homOfLE (map_flagInterval_eq_of_map_eq (ht.map _ fun _ _ h ↦ e.symm.le_iff_le.1 h) ht
        (map_flagEmbedding_map_flagEmbedding_symm e t)).le).op).f q ≫
        hocolimι ((NonemptyInterval.monotone_map e.toOrderHom).functor.op ⋙ A)
          (ht.map _ fun _ _ h ↦ e.symm.le_iff_le.1 h) (by rw [card_map, hp]) n q h := by
  rw [hocolimReindexIso, asIso_inv, HomologicalComplex.Hom.inv_f_apply,
    IsIso.inv_eq_of_hom_inv_id (hocolimReindex_f_hocolimReindexInvF e A n), hocolimReindexInvF,
    hocolimι_hocolimDesc]

end Iso

end IntervalDiagram

end TauCeti
