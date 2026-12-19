/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.FlowModule

/-!
# A merge and an added vertex of a stratum commute as maps of a flow module

For a flow module `W`, a stratum `s`, a merge of the factors `i - 1` and `i` of `s` and a vertex
`v` that `s` does not keep, `Stratum.addVertex_merge` says that merging and then adding `v`
gives the same stratum as adding `v` and then merging. This file shows that the one-step maps
of `W` along the two routes agree as well [Pardon2016, Definition 7.1.4].

## Main results

* `FlowModule.listProdMap_face_left` and `FlowModule.listProdMap_face_right`: the identities
  `FlowModule.prod_face_left` and `FlowModule.prod_face_right` of a flow module, on two adjacent
  entries of a list of triples.
* `FlowModule.mergeMap_comp_addVertexMap`: `W.mergeMap s i … ≫ W.addVertexMap _ _`, transported
  along `Stratum.addVertex_merge`, is `W.addVertexMap s hv ≫ W.mergeMap _ i …`.

## Implementation notes

The proof writes the four maps, by `FlowModule.mergeMap_eq_listProdMap` and
`FlowModule.addVertexMap_eq_listFaceMap`, as maps of lists on one split of the factors of `s`,
chosen by the place of the factor `c` of `s` that receives `v`. If `c + 1 < i` or `i < c`, the
two maps act on disjoint entries; if `c = i - 1` or `c = i`, the face map acts on one of the two
merged factors, and the square is `listProdMap_face_left` or `listProdMap_face_right`. The
triples of the two strata at the end are compared entry by entry, through the equality of their
lists of factors.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C]

namespace FlowModule

variable (W : FlowModule P C)

/-! ### A face of a factor of a product, on a list of triples -/

/-- `FlowModule.prod_face_left` on two adjacent entries of a list of triples: the face map on
the first of them followed by the product map is the product map followed by the face map. -/
@[reassoc]
lemma listProdMap_face_left (pre post : List (Triple P)) {t t₁ t₂ t' t₁' : Triple P} {j : ℕ}
    (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') :
    W.listFaceMap pre (t₂ :: post) h₁ ≫ W.listProdMap pre post h =
      W.listProdMap pre post h' ≫ W.listFaceMap pre post hf := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listFaceMap_nil, listProdMap_nil, listTensor_cons, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, W.prod_face_left h₁ h h' hf,
      comp_whiskerRight]
  | cons a pre ih =>
    simp only [List.cons_append, listFaceMap_cons, listProdMap_cons, ← whiskerLeft_comp, ih]

/-- `FlowModule.prod_face_right` on two adjacent entries of a list of triples: the face map on
the second of them followed by the product map is the product map followed by the face map, at
the position shifted by the dimension of the first entry. -/
@[reassoc]
lemma listProdMap_face_right (pre post : List (Triple P)) {t t₁ t₂ t' t₂' : Triple P} {j : ℕ}
    (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂')
    (hf : t.IsFace (t₁.n + j) t') :
    W.listFaceMap (pre ++ [t₁]) post h₂ ≫ eqToHom (by simp) ≫ W.listProdMap pre post h =
      eqToHom (by simp) ≫ W.listProdMap pre post h' ≫ W.listFaceMap pre post hf := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, listFaceMap_cons, listFaceMap_nil,
      listProdMap_nil, eqToHom_refl, Category.id_comp, listTensor_cons, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      W.prod_face_right h₂ h h' hf, comp_whiskerRight]
  | cons a pre ih =>
    simp only [List.cons_append, listFaceMap_cons, listProdMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-! ### A merge and an added vertex -/

section MergeAddVertex

open Stratum

variable {t : Triple P} (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) {v : Fin (t.n + 1)}
  (hv : v ∉ s.vertices)

/-- The factors of `s` split around the factor `c` and the factors `i - 1`, `i`, for
`c + 1 < i`. -/
private lemma exists_factors_eq_of_lt {c : Fin s.m} (hc : (c : ℕ) + 1 < i) :
    ∃ pre mid post, s.factors = pre ++ s.factor c :: (mid ++ s.factor ⟨i - 1, by omega⟩ ::
      s.factor ⟨i, h₁⟩ :: post) ∧ pre.length = c ∧ (pre ++ s.factor c :: mid).length = i - 1 := by
  refine ⟨s.factors.take c, (s.factors.take (i - 1)).drop (c + 1), s.factors.drop (i + 1), ?_,
    by simp, ?_⟩
  · conv_lhs => rw [← s.take_append_factor_cons_factor_cons_drop i h₀ h₁]
    have h := (s.factors.take (i - 1)).take_append_drop c
    rw [List.drop_eq_getElem_cons (by simp; omega)] at h
    simp only [List.take_take, List.getElem_take, getElem_factors,
      show min (c : ℕ) (i - 1) = c by omega] at h
    conv_lhs => rw [← h]
    simp
  · simp; omega

/-- `mergeMap_comp_addVertexMap` when `v` falls in a factor before the two merged ones: the face
map and the product map act on disjoint entries. -/
private lemma mergeMap_comp_addVertexMap_of_lt (hc : (s.addVertexIndex hv : ℕ) + 1 < i) :
    W.mergeMap s i h₀ h₁ ≫ W.addVertexMap (s.merge i h₀ h₁) (v := v) (by rwa [vertices_merge]) ≫
        eqToHom (congrArg W.totalObj (s.addVertex_merge i h₀ h₁ hv)) =
      W.addVertexMap s hv ≫ W.mergeMap (s.addVertex hv) i h₀ (by rwa [m_addVertex]) := by
  have hv' : v ∉ (s.merge i h₀ h₁).vertices := by rwa [vertices_merge]
  have h₁' : i < (s.addVertex hv).m := by rwa [m_addVertex]
  have e := congrArg Stratum.factors (s.addVertex_merge i h₀ h₁ hv)
  have hc' : ((s.merge i h₀ h₁).addVertexIndex hv' : ℕ) = s.addVertexIndex hv := by
    rw [s.val_addVertexIndex_merge i h₀ h₁ hv hv', ite_eq_left (by omega)]
  have hk : s.indexAbove hv - (s.a (s.addVertexIndex hv).castSucc : ℕ) =
      (s.merge i h₀ h₁).indexAbove hv' -
        ((s.merge i h₀ h₁).a ((s.merge i h₀ h₁).addVertexIndex hv').castSucc : ℕ) := by
    rw [s.val_indexAbove_merge i h₀ h₁ hv hv', val_a_merge]
    congr 3; ext; rw [Fin.val_omitOrderEmb_of_lt _ (by simp; omega)]; simp [hc']
  obtain ⟨pre, mid, post, hF, hpre, hlen⟩ := exists_factors_eq_of_lt s i h₀ h₁ hc
  have hA : (s.addVertex hv).factors = pre ++ (s.addVertex hv).factor (s.addVertexIndex hv) ::
      (mid ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ :: post) := by
    rw [factors_addVertex, hF, ← hpre]; simp
  have hF' : s.factors = (pre ++ s.factor (s.addVertexIndex hv) :: mid) ++
      s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ :: post := by simp [hF]
  have hM : (s.merge i h₀ h₁).factors = pre ++ s.factor (s.addVertexIndex hv) ::
      (mid ++ (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) :: post) := by
    rw [factors_merge, hF', List.take_left' hlen, show i + 1 = (pre ++ s.factor
      (s.addVertexIndex hv) :: mid).length + 2 by omega, List.drop_length_add_append]
    simp
  have hMA := (s.merge i h₀ h₁).factors_addVertex hv'
  rw [hM, hc', ← hpre, List.take_left' rfl, List.drop_length_add_append, List.drop_succ_cons,
    List.drop_zero] at hMA
  have hlenA : (pre ++ (s.addVertex hv).factor (s.addVertexIndex hv) :: mid).length = i - 1 := by
    simpa using hlen
  have hA' : (s.addVertex hv).factors = (pre ++ (s.addVertex hv).factor (s.addVertexIndex hv) ::
      mid) ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ :: post := by simp [hA]
  have hAM := (s.addVertex hv).factors_merge i h₀ h₁'
  rw [hA', List.take_left' hlenA, show i + 1 = (pre ++ (s.addVertex hv).factor
    (s.addVertexIndex hv) :: mid).length + 2 by omega, List.drop_length_add_append,
    List.drop_succ_cons, List.drop_succ_cons, List.drop_zero] at hAM
  have hid := hMA.symm.trans (e.trans hAM)
  simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
    List.cons.injEq] at hid
  obtain ⟨hx, hy, -⟩ := hid
  rw [hx] at hMA
  rw [← hy] at hAM
  rw [W.mergeMap_eq_listProdMap s i h₀ h₁ (s.isProd_factor_merge i h₀ h₁) hlen hF'
      (by rw [hM]; simp),
    W.addVertexMap_eq_listFaceMap _ hv' (s.isFace_factor_addVertex hv) (by rw [hc', hpre]) hk
      hM hMA,
    W.addVertexMap_eq_listFaceMap s hv (s.isFace_factor_addVertex hv) hpre rfl hF hA,
    W.mergeMap_eq_listProdMap _ i h₀ h₁' (s.isProd_factor_merge i h₀ h₁) hlenA hA' hAM]
  simp only [Category.assoc, eqToHom_trans_assoc]
  -- move the last `eqToHom` of the square of lists to its other side, to rewrite with it
  have key := W.listFaceMap_comp_listProdMap pre mid post (s.isFace_factor_addVertex hv)
    (s.isProd_factor_merge i h₀ h₁)
  rw [← Category.assoc, ← Category.assoc, comp_eqToHom_iff] at key
  simp only [Category.assoc] at key
  rw [reassoc_of% key]
  simp

/-- The factors of `s` split around the factors `i - 1`, `i` and the factor `c`, for
`i < c`. -/
private lemma exists_factors_eq_of_gt {c : Fin s.m} (hc : i < c) :
    ∃ pre mid post, s.factors = pre ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ ::
      (mid ++ s.factor c :: post) ∧ pre.length = i - 1 ∧
      (pre ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ :: mid).length = c := by
  refine ⟨s.factors.take (i - 1), (s.factors.drop (i + 1)).take (c - i - 1),
    s.factors.drop (c + 1), ?_, by simp; omega, ?_⟩
  · conv_lhs => rw [← s.take_append_factor_cons_factor_cons_drop i h₀ h₁]
    have h := (s.factors.drop (i + 1)).take_append_drop (c - i - 1)
    rw [List.drop_drop, show i + 1 + (c - i - 1) = (c : ℕ) by omega,
      List.drop_eq_getElem_cons (i := c) (by simp), getElem_factors] at h
    conv_lhs => rw [← h]
  · simp; omega

/-- `mergeMap_comp_addVertexMap` when `v` falls in a factor after the two merged ones: the face
map and the product map act on disjoint entries. -/
private lemma mergeMap_comp_addVertexMap_of_gt (hc : i < (s.addVertexIndex hv : ℕ)) :
    W.mergeMap s i h₀ h₁ ≫ W.addVertexMap (s.merge i h₀ h₁) (v := v) (by rwa [vertices_merge]) ≫
        eqToHom (congrArg W.totalObj (s.addVertex_merge i h₀ h₁ hv)) =
      W.addVertexMap s hv ≫ W.mergeMap (s.addVertex hv) i h₀ (by rwa [m_addVertex]) := by
  have hv' : v ∉ (s.merge i h₀ h₁).vertices := by rwa [vertices_merge]
  have h₁' : i < (s.addVertex hv).m := by rwa [m_addVertex]
  have e := congrArg Stratum.factors (s.addVertex_merge i h₀ h₁ hv)
  have hc' : ((s.merge i h₀ h₁).addVertexIndex hv' : ℕ) = s.addVertexIndex hv - 1 := by
    rw [s.val_addVertexIndex_merge i h₀ h₁ hv hv', ite_eq_right (by omega)]
  have hk : s.indexAbove hv - (s.a (s.addVertexIndex hv).castSucc : ℕ) =
      (s.merge i h₀ h₁).indexAbove hv' -
        ((s.merge i h₀ h₁).a ((s.merge i h₀ h₁).addVertexIndex hv').castSucc : ℕ) := by
    rw [s.val_indexAbove_merge i h₀ h₁ hv hv', val_a_merge]
    congr 3; ext; rw [Fin.val_omitOrderEmb_of_le _ (by simp; omega)]; simp [hc']; omega
  obtain ⟨pre, mid, post, hF, hpre, hlen⟩ := exists_factors_eq_of_gt s i h₀ h₁ hc
  have hF' : s.factors = (pre ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ :: mid) ++
      s.factor (s.addVertexIndex hv) :: post := by simp [hF]
  have hA : (s.addVertex hv).factors = (pre ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ ::
      mid) ++ (s.addVertex hv).factor (s.addVertexIndex hv) :: post := by
    rw [factors_addVertex, hF', ← hlen, List.take_left' rfl, List.drop_length_add_append,
      List.drop_succ_cons, List.drop_zero]
  have hA' : (s.addVertex hv).factors = pre ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ ::
      (mid ++ (s.addVertex hv).factor (s.addVertexIndex hv) :: post) := by simp [hA]
  have hM : (s.merge i h₀ h₁).factors = pre ++ (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) ::
      (mid ++ s.factor (s.addVertexIndex hv) :: post) := by
    rw [factors_merge, hF, List.take_left' hpre, show i + 1 = pre.length + 2 by omega,
      List.drop_length_add_append]
    simp
  have hM' : (s.merge i h₀ h₁).factors = (pre ++ (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) ::
      mid) ++ s.factor (s.addVertexIndex hv) :: post := by simp [hM]
  have hlenM : (pre ++ (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) :: mid).length =
      (s.merge i h₀ h₁).addVertexIndex hv' := by
    rw [hc']; simp at hlen ⊢; omega
  have hMA := (s.merge i h₀ h₁).factors_addVertex hv'
  rw [hM', ← hlenM] at hMA
  simp only [List.take_left', List.drop_length_add_append, List.drop_succ_cons,
    List.drop_zero] at hMA
  have hAM := (s.addVertex hv).factors_merge i h₀ h₁'
  rw [hA', List.take_left' hpre, show i + 1 = pre.length + 2 by omega,
    List.drop_length_add_append, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero] at hAM
  have hid := hMA.symm.trans (e.trans hAM)
  simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
    List.cons.injEq] at hid
  obtain ⟨hy, hx, -⟩ := hid
  rw [hx] at hMA
  rw [← hy] at hAM
  rw [W.mergeMap_eq_listProdMap s i h₀ h₁ (s.isProd_factor_merge i h₀ h₁) hpre hF hM,
    W.addVertexMap_eq_listFaceMap _ hv' (s.isFace_factor_addVertex hv) hlenM hk hM' hMA,
    W.addVertexMap_eq_listFaceMap s hv (s.isFace_factor_addVertex hv) hlen rfl hF' hA,
    W.mergeMap_eq_listProdMap _ i h₀ h₁' (s.isProd_factor_merge i h₀ h₁) hpre hA' hAM]
  simp only [Category.assoc, eqToHom_trans_assoc]
  -- move the last `eqToHom` of the square of lists to its other side, to rewrite with it
  have key := W.listProdMap_comp_listFaceMap pre mid post (s.isProd_factor_merge i h₀ h₁)
    (s.isFace_factor_addVertex hv)
  rw [← Category.assoc, ← Category.assoc, comp_eqToHom_iff] at key
  simp only [Category.assoc] at key
  rw [reassoc_of% key]
  simp

/-- `mergeMap_comp_addVertexMap` when `v` falls in the factor `i - 1`, the first of the two merged
ones: this is `listProdMap_face_left`. -/
private lemma mergeMap_comp_addVertexMap_of_eq_sub_one (hc : (s.addVertexIndex hv : ℕ) = i - 1) :
    W.mergeMap s i h₀ h₁ ≫ W.addVertexMap (s.merge i h₀ h₁) (v := v) (by rwa [vertices_merge]) ≫
        eqToHom (congrArg W.totalObj (s.addVertex_merge i h₀ h₁ hv)) =
      W.addVertexMap s hv ≫ W.mergeMap (s.addVertex hv) i h₀ (by rwa [m_addVertex]) := by
  have hv' : v ∉ (s.merge i h₀ h₁).vertices := by rwa [vertices_merge]
  have h₁' : i < (s.addVertex hv).m := by rwa [m_addVertex]
  have e := congrArg Stratum.factors (s.addVertex_merge i h₀ h₁ hv)
  have hceq : s.addVertexIndex hv = ⟨i - 1, by omega⟩ := Fin.ext hc
  have hc' : ((s.merge i h₀ h₁).addVertexIndex hv') = s.mergeIndex i h₀ h₁ := by
    ext; rw [s.val_addVertexIndex_merge i h₀ h₁ hv hv', ite_eq_left (by omega), hc]
  have hk : s.indexAbove hv - (s.a (s.addVertexIndex hv).castSucc : ℕ) =
      (s.merge i h₀ h₁).indexAbove hv' -
        ((s.merge i h₀ h₁).a ((s.merge i h₀ h₁).addVertexIndex hv').castSucc : ℕ) := by
    rw [s.val_indexAbove_merge i h₀ h₁ hv hv', val_a_merge]
    congr 3; ext; rw [Fin.val_omitOrderEmb_of_lt _ (by simp [hc']; omega)]; simp [hc', hc]
  obtain ⟨pre, post, hF, hpre⟩ : ∃ pre post, s.factors = pre ++ s.factor ⟨i - 1, by omega⟩ ::
      s.factor ⟨i, h₁⟩ :: post ∧ pre.length = i - 1 :=
    ⟨_, _, (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm, by simp; omega⟩
  have hA : (s.addVertex hv).factors = pre ++ (s.addVertex hv).factor (s.addVertexIndex hv) ::
      s.factor ⟨i, h₁⟩ :: post := by
    rw [factors_addVertex, hc, hF, List.take_left' hpre, show i - 1 + 1 = pre.length + 1 by omega,
      List.drop_length_add_append, List.drop_succ_cons, List.drop_zero]
  have hM : (s.merge i h₀ h₁).factors =
      pre ++ (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) :: post := by
    rw [factors_merge, hF, List.take_left' hpre, show i + 1 = pre.length + 2 by omega,
      List.drop_length_add_append, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
  have hMA := (s.merge i h₀ h₁).factors_addVertex hv'
  rw [hM, hc', show ((s.mergeIndex i h₀ h₁ : Fin _) : ℕ) = pre.length by simp [hpre],
    List.take_left' rfl, List.drop_length_add_append, List.drop_succ_cons, List.drop_zero] at hMA
  have hAM := (s.addVertex hv).factors_merge i h₀ h₁'
  rw [hA, List.take_left' hpre, show i + 1 = pre.length + 2 by omega,
    List.drop_length_add_append, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero] at hAM
  have hid := hMA.symm.trans (e.trans hAM)
  simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at hid
  -- the four triples and the maps between them
  have hy := s.isProd_factor_merge i h₀ h₁
  have hx := s.isFace_factor_addVertex hv
  rw [congrArg s.factor hceq] at hx
  have hz := (s.merge i h₀ h₁).isFace_factor_addVertex hv'
  rw [← hk, hc', hid] at hz
  rw [hid] at hMA
  have hz' := (s.addVertex hv).isProd_factor_merge i h₀ h₁'
  rw [show (s.addVertex hv).factor ⟨i, h₁'⟩ = s.factor ⟨i, h₁⟩ from
      s.factor_addVertex_of_gt hv (c := ⟨i, h₁⟩) (Fin.lt_def.2 (by dsimp only; omega)),
    show (⟨i - 1, by simp; omega⟩ : Fin (s.addVertex hv).m) = s.addVertexIndex hv from
      hceq.symm] at hz'
  rw [W.mergeMap_eq_listProdMap s i h₀ h₁ hy hpre hF hM,
    W.addVertexMap_eq_listFaceMap _ hv' hz (by simp [hc', hpre]) hk hM hMA,
    W.addVertexMap_eq_listFaceMap s hv hx (hpre.trans hc.symm) rfl hF hA,
    W.mergeMap_eq_listProdMap _ i h₀ h₁' hz' hpre hA hAM]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [W.listProdMap_face_left_assoc pre post hx hz' hy hz]
  simp

/-- `mergeMap_comp_addVertexMap` when `v` falls in the factor `i`, the second of the two merged
ones: this is `listProdMap_face_right`. -/
private lemma mergeMap_comp_addVertexMap_of_eq (hc : (s.addVertexIndex hv : ℕ) = i) :
    W.mergeMap s i h₀ h₁ ≫ W.addVertexMap (s.merge i h₀ h₁) (v := v) (by rwa [vertices_merge]) ≫
        eqToHom (congrArg W.totalObj (s.addVertex_merge i h₀ h₁ hv)) =
      W.addVertexMap s hv ≫ W.mergeMap (s.addVertex hv) i h₀ (by rwa [m_addVertex]) := by
  have hv' : v ∉ (s.merge i h₀ h₁).vertices := by rwa [vertices_merge]
  have h₁' : i < (s.addVertex hv).m := by rwa [m_addVertex]
  have e := congrArg Stratum.factors (s.addVertex_merge i h₀ h₁ hv)
  have hceq : s.addVertexIndex hv = ⟨i, h₁⟩ := Fin.ext hc
  have hc' : ((s.merge i h₀ h₁).addVertexIndex hv') = s.mergeIndex i h₀ h₁ := by
    ext; rw [s.val_addVertexIndex_merge i h₀ h₁ hv hv', ite_eq_right (by omega), hc]
  -- the position of `v` in the merged factor is shifted by the dimension of the factor `i - 1`
  have hk : (s.factor ⟨i - 1, by omega⟩).n +
      (s.indexAbove hv - (s.a (s.addVertexIndex hv).castSucc : ℕ)) =
      (s.merge i h₀ h₁).indexAbove hv' -
        ((s.merge i h₀ h₁).a ((s.merge i h₀ h₁).addVertexIndex hv').castSucc : ℕ) := by
    have hlt := Fin.lt_def.1 (s.a_addVertexIndex_lt_indexAbove hv)
    have hle : (s.a ⟨i - 1, by omega⟩ : ℕ) ≤ s.a ⟨i, by omega⟩ :=
      Fin.le_def.1 (s.a.monotone (Fin.le_def.2 (by dsimp only; omega)))
    rw [s.val_indexAbove_merge i h₀ h₁ hv hv', hc', val_a_merge_castSucc_mergeIndex, n_factor]
    simp only [hceq, Fin.castSucc_mk, Fin.succ_mk, show i - 1 + 1 = i by omega] at hlt ⊢
    omega
  obtain ⟨pre, post, hF, hpre⟩ : ∃ pre post, s.factors = pre ++ s.factor ⟨i - 1, by omega⟩ ::
      s.factor ⟨i, h₁⟩ :: post ∧ pre.length = i - 1 :=
    ⟨_, _, (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm, by simp; omega⟩
  have hlen : (pre ++ [s.factor ⟨i - 1, by omega⟩]).length = s.addVertexIndex hv := by
    simp [hpre, hc]; omega
  have hF' : s.factors = (pre ++ [s.factor ⟨i - 1, by omega⟩]) ++ s.factor ⟨i, h₁⟩ :: post := by
    simp [hF]
  have hA : (s.addVertex hv).factors = (pre ++ [s.factor ⟨i - 1, by omega⟩]) ++
      (s.addVertex hv).factor (s.addVertexIndex hv) :: post := by
    rw [factors_addVertex, hF', ← hlen, List.take_left' rfl, List.drop_length_add_append,
      List.drop_succ_cons, List.drop_zero]
  have hA' : (s.addVertex hv).factors = pre ++ s.factor ⟨i - 1, by omega⟩ ::
      (s.addVertex hv).factor (s.addVertexIndex hv) :: post := by simp [hA]
  have hM : (s.merge i h₀ h₁).factors =
      pre ++ (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) :: post := by
    rw [factors_merge, hF, List.take_left' hpre, show i + 1 = pre.length + 2 by omega,
      List.drop_length_add_append, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
  have hMA := (s.merge i h₀ h₁).factors_addVertex hv'
  rw [hM, hc', show ((s.mergeIndex i h₀ h₁ : Fin _) : ℕ) = pre.length by simp [hpre],
    List.take_left' rfl, List.drop_length_add_append, List.drop_succ_cons, List.drop_zero] at hMA
  have hAM := (s.addVertex hv).factors_merge i h₀ h₁'
  rw [hA', List.take_left' hpre, show i + 1 = pre.length + 2 by omega,
    List.drop_length_add_append, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero] at hAM
  have hid := hMA.symm.trans (e.trans hAM)
  simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at hid
  rw [hid] at hMA
  -- the four triples and the maps between them
  have hy := s.isProd_factor_merge i h₀ h₁
  have hx := s.isFace_factor_addVertex hv
  rw [congrArg s.factor hceq] at hx
  have hz := (s.merge i h₀ h₁).isFace_factor_addVertex hv'
  rw [← hk, hc', hid] at hz
  have hz' := (s.addVertex hv).isProd_factor_merge i h₀ h₁'
  rw [show (s.addVertex hv).factor ⟨i - 1, by simp; omega⟩ = s.factor ⟨i - 1, by omega⟩ from
      s.factor_addVertex_of_lt hv (c := ⟨i - 1, by omega⟩) (Fin.lt_def.2 (by dsimp only; omega)),
    show (⟨i, h₁'⟩ : Fin (s.addVertex hv).m) = s.addVertexIndex hv from
      hceq.symm] at hz'
  rw [W.mergeMap_eq_listProdMap s i h₀ h₁ hy hpre hF hM,
    W.addVertexMap_eq_listFaceMap _ hv' hz (by simp [hc', hpre]) hk hM hMA,
    W.addVertexMap_eq_listFaceMap s hv hx hlen rfl hF' hA,
    W.mergeMap_eq_listProdMap _ i h₀ h₁' hz' hpre hA' hAM]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [W.listProdMap_face_right_assoc pre post hx hz' hy hz]
  simp

/-- Merging the factors `i - 1` and `i` of a stratum `s` and then adding a vertex `v` gives the
same map of a flow module, up to the equality `Stratum.addVertex_merge` of the two strata at the
end, as adding `v` and then merging the same two factors. -/
theorem mergeMap_comp_addVertexMap :
    W.mergeMap s i h₀ h₁ ≫ W.addVertexMap (s.merge i h₀ h₁) (v := v) (by rwa [vertices_merge]) ≫
        eqToHom (congrArg W.totalObj (s.addVertex_merge i h₀ h₁ hv)) =
      W.addVertexMap s hv ≫ W.mergeMap (s.addVertex hv) i h₀ (by rwa [m_addVertex]) := by
  rcases lt_trichotomy ((s.addVertexIndex hv : ℕ) + 1) i with hc | hc | hc
  · exact W.mergeMap_comp_addVertexMap_of_lt s i h₀ h₁ hv hc
  · exact W.mergeMap_comp_addVertexMap_of_eq_sub_one s i h₀ h₁ hv (by omega)
  · rcases (show (s.addVertexIndex hv : ℕ) = i ∨ i < s.addVertexIndex hv by omega) with hc | hc
    · exact W.mergeMap_comp_addVertexMap_of_eq s i h₀ h₁ hv hc
    · exact W.mergeMap_comp_addVertexMap_of_gt s i h₀ h₁ hv hc

end MergeAddVertex

end FlowModule

end SymplecticGeometry

end
