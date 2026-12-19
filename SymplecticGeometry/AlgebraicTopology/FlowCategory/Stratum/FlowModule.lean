/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order
public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# Flow modules along a stratum

For a flow module `W` in a monoidal category and a stratum `s` of a triple `t`
[Pardon2016, §7.1], the object of `W` along `s` is the monoidal product, in order, of the
objects of the factors of `s`. Each one-step operation that generates the order on strata
(`Stratum.Step`) gives a map between these objects, which applies a product map or a face map
of `W` to one or two factors and the identity to the others [Pardon2016, Definition 7.1.4].
These are the maps that the coherence of a flow module composes.

## Main definitions and results

* `FlowModule.listProdMap` and `FlowModule.listFaceMap`: on the product
  `listTensor W.obj l = W.obj t₁ ⊗ (W.obj t₂ ⊗ ⋯ ⊗ (W.obj tₘ ⊗ 𝟙_ C))` of the objects of a list
  of triples, the product map on two adjacent entries and the face map on one entry, with the
  identity on the others. The `_nil` and `_cons` lemmas compute them by recursion on the prefix.
* `FlowModule.listProdMap_comp_listProdMap`, `FlowModule.listFaceMap_comp_listFaceMap`,
  `FlowModule.listProdMap_comp_listFaceMap` and `FlowModule.listFaceMap_comp_listProdMap`: two
  of these maps commute when they act on disjoint entries of a list.
* `FlowModule.totalObj W s`: the product of the objects of the factors of `s`, with
  `FlowModule.totalObjTopIso`, its identification with `W.obj t` for the top stratum.
* `FlowModule.mergeMap W s i h₀ h₁ : totalObj W s ⟶ totalObj W (s.merge i h₀ h₁)`, the product
  map on the factors `i - 1` and `i`, and
  `FlowModule.addVertexMap W s hv : totalObj W s ⟶ totalObj W (s.addVertex hv)`, the face map
  on the factor that receives the added vertex.
* `FlowModule.chainMap W c`: the composite of the one-step maps along a chain `c` of strata
  (`Stratum.Chain`, in `SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order`), and
  `FlowModule.chainMap_append`: it turns concatenation into composition.

## Implementation notes

The products are Tau Ceti's `TauCeti.listTensor`, right folds that end in the unit `𝟙_ C`;
a map on the entries after a prefix is whiskered by the product of the prefix, through Tau
Ceti's `TauCeti.listTensorAppendIso`. The factors of the strata of a step are equal to the lists
that `listProdMap` and `listFaceMap` take only as propositions (`Stratum.factors_merge`,
`Stratum.factors_addVertex`), so the one-step maps of strata are those of lists between
`eqToHom`s.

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

/-! ### One-step maps on products along a list of triples -/

/-- The product map `W.prod h` on two adjacent entries `t₁, t₂` of a list of triples, which it
replaces by `t`, with the identity on the other entries: the products along the lists are
Tau Ceti's `listTensor W.obj`, split after the prefix `pre` by `listTensorAppendIso`. -/
def listProdMap (pre post : List (Triple P)) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    listTensor W.obj (pre ++ t₁ :: t₂ :: post) ⟶ listTensor W.obj (pre ++ t :: post) :=
  (listTensorAppendIso W.obj pre (t₁ :: t₂ :: post)).hom ≫
    (listTensor W.obj pre ◁ ((α_ _ _ _).inv ≫ (W.prod h ▷ listTensor W.obj post))) ≫
    (listTensorAppendIso W.obj pre (t :: post)).inv

lemma listProdMap_def (pre post : List (Triple P)) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    W.listProdMap pre post h =
      (listTensorAppendIso W.obj pre (t₁ :: t₂ :: post)).hom ≫
        (listTensor W.obj pre ◁ ((α_ _ _ _).inv ≫ (W.prod h ▷ listTensor W.obj post))) ≫
        (listTensorAppendIso W.obj pre (t :: post)).inv :=
  (rfl)

@[simp]
lemma listProdMap_nil (post : List (Triple P)) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    W.listProdMap [] post h = (α_ _ _ _).inv ≫ (W.prod h ▷ listTensor W.obj post) := by
  simp [listProdMap_def]

@[simp]
lemma listProdMap_cons (a : Triple P) (pre post : List (Triple P)) {t t₁ t₂ : Triple P}
    (h : t.IsProd t₁ t₂) :
    W.listProdMap (a :: pre) post h = W.obj a ◁ W.listProdMap pre post h := by
  simp [listProdMap_def]

/-- The face map `W.face h` on one entry `t'` of a list of triples, which it replaces by `t`,
with the identity on the other entries. -/
def listFaceMap (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    listTensor W.obj (pre ++ t' :: post) ⟶ listTensor W.obj (pre ++ t :: post) :=
  (listTensorAppendIso W.obj pre (t' :: post)).hom ≫
    (listTensor W.obj pre ◁ (W.face h ▷ listTensor W.obj post)) ≫
    (listTensorAppendIso W.obj pre (t :: post)).inv

lemma listFaceMap_def (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ}
    (h : t.IsFace k t') :
    W.listFaceMap pre post h =
      (listTensorAppendIso W.obj pre (t' :: post)).hom ≫
        (listTensor W.obj pre ◁ (W.face h ▷ listTensor W.obj post)) ≫
        (listTensorAppendIso W.obj pre (t :: post)).inv :=
  (rfl)

@[simp]
lemma listFaceMap_nil (post : List (Triple P)) {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    W.listFaceMap [] post h = W.face h ▷ listTensor W.obj post := by
  simp [listFaceMap_def]

@[simp]
lemma listFaceMap_cons (a : Triple P) (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ}
    (h : t.IsFace k t') :
    W.listFaceMap (a :: pre) post h = W.obj a ◁ W.listFaceMap pre post h := by
  simp [listFaceMap_def]

/-! ### One-step maps on disjoint entries commute

On a list `pre ++ x ++ mid ++ y ++ post`, where `x` and `y` are each two adjacent entries (for a
product map) or one entry (for a face map), the map on `x` followed by the map on `y` is the map
on `y` followed by the map on `x`. The two composites go between the same products only up to
`List.append_assoc`, so they are compared through `eqToHom`s. By `listProdMap_cons` and
`listFaceMap_cons` the proofs reduce to an empty prefix, where this is the interchange law
`whisker_exchange`. -/

/-- Product maps on disjoint pairs of adjacent entries of a list of triples commute. -/
lemma listProdMap_comp_listProdMap (pre mid post : List (Triple P))
    {t t₁ t₂ u u₁ u₂ : Triple P} (h : t.IsProd t₁ t₂) (h' : u.IsProd u₁ u₂) :
    W.listProdMap pre (mid ++ u₁ :: u₂ :: post) h ≫ eqToHom (by simp) ≫
        W.listProdMap (pre ++ t :: mid) post h' ≫ eqToHom (by simp) =
      eqToHom (by simp) ≫ W.listProdMap (pre ++ t₁ :: t₂ :: mid) post h' ≫ eqToHom (by simp) ≫
        W.listProdMap pre (mid ++ u :: post) h := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listProdMap_nil, List.cons_append, listProdMap_cons,
      eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]
  | cons a pre ih =>
    simp only [List.cons_append, listProdMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-- Face maps on disjoint entries of a list of triples commute. -/
lemma listFaceMap_comp_listFaceMap (pre mid post : List (Triple P))
    {t t' u u' : Triple P} {k k' : ℕ} (h : t.IsFace k t') (h' : u.IsFace k' u') :
    W.listFaceMap pre (mid ++ u' :: post) h ≫ eqToHom (by simp) ≫
        W.listFaceMap (pre ++ t :: mid) post h' ≫ eqToHom (by simp) =
      eqToHom (by simp) ≫ W.listFaceMap (pre ++ t' :: mid) post h' ≫ eqToHom (by simp) ≫
        W.listFaceMap pre (mid ++ u :: post) h := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listFaceMap_nil, List.cons_append, listFaceMap_cons,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← whisker_exchange]
  | cons a pre ih =>
    simp only [List.cons_append, listFaceMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-- A product map on two adjacent entries of a list of triples commutes with a face map on a
later entry. -/
lemma listProdMap_comp_listFaceMap (pre mid post : List (Triple P))
    {t t₁ t₂ u u' : Triple P} {k : ℕ} (h : t.IsProd t₁ t₂) (h' : u.IsFace k u') :
    W.listProdMap pre (mid ++ u' :: post) h ≫ eqToHom (by simp) ≫
        W.listFaceMap (pre ++ t :: mid) post h' ≫ eqToHom (by simp) =
      eqToHom (by simp) ≫ W.listFaceMap (pre ++ t₁ :: t₂ :: mid) post h' ≫ eqToHom (by simp) ≫
        W.listProdMap pre (mid ++ u :: post) h := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listProdMap_nil, List.cons_append, listFaceMap_cons,
      eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]
  | cons a pre ih =>
    simp only [List.cons_append, listProdMap_cons, listFaceMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-- A face map on one entry of a list of triples commutes with a product map on two adjacent
later entries. -/
lemma listFaceMap_comp_listProdMap (pre mid post : List (Triple P))
    {t t' u u₁ u₂ : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : u.IsProd u₁ u₂) :
    W.listFaceMap pre (mid ++ u₁ :: u₂ :: post) h ≫ eqToHom (by simp) ≫
        W.listProdMap (pre ++ t :: mid) post h' ≫ eqToHom (by simp) =
      eqToHom (by simp) ≫ W.listProdMap (pre ++ t' :: mid) post h' ≫ eqToHom (by simp) ≫
        W.listFaceMap pre (mid ++ u :: post) h := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listFaceMap_nil, List.cons_append, listProdMap_cons,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← whisker_exchange]
  | cons a pre ih =>
    simp only [List.cons_append, listProdMap_cons, listFaceMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-- A face map on an entry of a list of triples, moved along equalities of the prefix, the
suffix, the two triples and the vertex by `eqToHom`s. -/
lemma listFaceMap_congr {pre pre' post post' : List (Triple P)} {t t' u u' : Triple P}
    {k l : ℕ} (h : t.IsFace k t') (h' : u.IsFace l u') (hpre : pre = pre') (hpost : post = post')
    (ht : t = u) (ht' : t' = u') (hk : k = l) :
    W.listFaceMap pre post h =
      eqToHom (by rw [hpre, hpost, ht']) ≫ W.listFaceMap pre' post' h' ≫
        eqToHom (by rw [hpre, hpost, ht]) := by
  subst hpre hpost ht ht' hk
  simp

/-- Two face maps on the same entry of a list of triples, at interior vertices `j < k`, compose
in either order to the same map: `FlowModule.face_face` on that entry. -/
@[reassoc]
lemma listFaceMap_face_face (pre post : List (Triple P)) {t t₁ t₂ t₃ : Triple P} {j k : ℕ}
    (hjk : j < k) (h₁ : t.IsFace k t₁) (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃)
    (h₄ : t₃.IsFace (k - 1) t₂) :
    W.listFaceMap pre post h₂ ≫ W.listFaceMap pre post h₁ =
      W.listFaceMap pre post h₄ ≫ W.listFaceMap pre post h₃ := by
  simp only [listFaceMap_def, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    ← comp_whiskerRight, W.face_face hjk h₁ h₂ h₃ h₄]

/-! ### Products along a stratum -/

/-- The object of a flow module along a stratum `s`: the monoidal product, in order, of the
objects of the factors of `s`. -/
def totalObj {t : Triple P} (s : Stratum t) : C := listTensor W.obj s.factors

lemma totalObj_def {t : Triple P} (s : Stratum t) :
    W.totalObj s = listTensor W.obj s.factors := (rfl)

/-- The object of a flow module along the top stratum of `t` is `W.obj t`, up to the right
unitor: the top stratum has the single factor `t`. -/
def totalObjTopIso (t : Triple P) : W.totalObj (Stratum.top t) ≅ W.obj t :=
  eqToIso ((W.totalObj_def _).trans (congrArg (listTensor W.obj) Stratum.factors_top)) ≪≫ ρ_ _

lemma totalObjTopIso_def (t : Triple P) :
    W.totalObjTopIso t =
      eqToIso ((W.totalObj_def _).trans (congrArg (listTensor W.obj) Stratum.factors_top)) ≪≫
        ρ_ _ :=
  (rfl)

variable {t : Triple P}

/-- The map along the merge of the factors `i - 1` and `i` of a stratum `s`: the product map
of `W` from these two factors to the merged factor (`Stratum.isProd_factor_merge`), with the
identity on the other factors. -/
def mergeMap (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.totalObj s ⟶ W.totalObj (s.merge i h₀ h₁) :=
  eqToHom ((W.totalObj_def s).trans
      (congrArg (listTensor W.obj) (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm)) ≫
    W.listProdMap _ _ (s.isProd_factor_merge i h₀ h₁) ≫
    eqToHom ((congrArg (listTensor W.obj) (s.factors_merge i h₀ h₁).symm).trans
      (W.totalObj_def _).symm)

lemma mergeMap_def (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.mergeMap s i h₀ h₁ =
      eqToHom ((W.totalObj_def s).trans
      (congrArg (listTensor W.obj) (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm)) ≫
        W.listProdMap _ _ (s.isProd_factor_merge i h₀ h₁) ≫
        eqToHom ((congrArg (listTensor W.obj) (s.factors_merge i h₀ h₁).symm).trans
      (W.totalObj_def _).symm) :=
  (rfl)

/-- The map along the addition of a vertex `v` to a stratum `s`: the face map of `W` from the
factor of `s` that receives `v` to the corresponding factor of `s.addVertex hv`
(`Stratum.isFace_factor_addVertex`), with the identity on the other factors. -/
def addVertexMap (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.totalObj s ⟶ W.totalObj (s.addVertex hv) :=
  eqToHom ((W.totalObj_def s).trans
      (congrArg (listTensor W.obj) (s.take_append_factor_cons_drop (s.addVertexIndex hv)).symm)) ≫
    W.listFaceMap _ _ (s.isFace_factor_addVertex hv) ≫
    eqToHom ((congrArg (listTensor W.obj) (s.factors_addVertex hv).symm).trans
      (W.totalObj_def _).symm)

lemma addVertexMap_def (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.addVertexMap s hv =
      eqToHom ((W.totalObj_def s).trans
      (congrArg (listTensor W.obj) (s.take_append_factor_cons_drop (s.addVertexIndex hv)).symm)) ≫
        W.listFaceMap _ _ (s.isFace_factor_addVertex hv) ≫
        eqToHom ((congrArg (listTensor W.obj) (s.factors_addVertex hv).symm).trans
      (W.totalObj_def _).symm) :=
  (rfl)

/-! ### Two added vertices commute -/

/-- The factors of the stratum `(s.addVertex hv).addVertex hw'`, read through the equal stratum
`(s.addVertex hw).addVertex hv'`. -/
private lemma factor_addVertex_addVertex_symm (s : Stratum t) {v w : Fin (t.n + 1)}
    (hv : v ∉ s.vertices) (hw : w ∉ s.vertices) (hw' : w ∉ (s.addVertex hv).vertices)
    (hv' : v ∉ (s.addVertex hw).vertices) (i : Fin s.m) :
    ((s.addVertex hw).addVertex hv').factor i = ((s.addVertex hv).addVertex hw').factor i := by
  have := congrArg Stratum.factors (s.addVertex_comm hv hw hw' hv')
  simp only [Stratum.factors_def] at this
  exact (congrFun (List.ofFn_inj.1 this) i).symm

/-- The square of two added vertices in the same factor, the first one below the second. -/
private lemma addVertexMap_comp_addVertexMap_of_eq (s : Stratum t) {v w : Fin (t.n + 1)}
    (hv : v ∉ s.vertices) (hw : w ∉ s.vertices) (hw' : w ∉ (s.addVertex hv).vertices)
    (hv' : v ∉ (s.addVertex hw).vertices) (hc : s.addVertexIndex hw = s.addVertexIndex hv)
    (hvw : v < w) :
    W.addVertexMap s hv ≫ W.addVertexMap (s.addVertex hv) hw' ≫
        eqToHom (congrArg W.totalObj (s.addVertex_comm hv hw hw' hv')) =
      W.addVertexMap s hw ≫ W.addVertexMap (s.addVertex hw) hv' := by
  have hc₁ : (s.addVertex hv).addVertexIndex hw' = s.addVertexIndex hv :=
    (s.addVertexIndex_addVertex hv hw hw').trans hc
  have hc₂ : (s.addVertex hw).addVertexIndex hv' = s.addVertexIndex hv :=
    s.addVertexIndex_addVertex hw hv hv'
  have hI₁ := s.val_indexAbove_addVertex hv hw hw'
  have hI₂ := s.val_indexAbove_addVertex hw hv hv'
  simp only [hvw, ↓reduceIte] at hI₁
  simp only [hvw.not_gt, ↓reduceIte, add_zero] at hI₂
  have ha₁ := s.val_a_addVertex_castSucc_addVertexIndex hv
  have ha₂ := s.val_a_addVertex_castSucc_addVertexIndex hw
  rw [hc] at ha₂
  have hlt₁ := Fin.lt_def.1 (s.a_addVertexIndex_lt_indexAbove hv)
  have hlt₂ := Fin.lt_def.1 (s.a_addVertexIndex_lt_indexAbove hw)
  rw [hc] at hlt₂
  have hle := Fin.le_def.1 (s.indexAbove_le_indexAbove hv hw hvw.le)
  have h₁ := (s.addVertex hv).isFace_factor_addVertex hw'
  rw [hc₁, hI₁, ha₁] at h₁
  have h₂ := s.isFace_factor_addVertex hv
  have h₃ := (s.addVertex hw).isFace_factor_addVertex hv'
  rw [hc₂, hI₂, ha₂, factor_addVertex_addVertex_symm s hv hw hw' hv'] at h₃
  have h₄ := s.isFace_factor_addVertex hw
  rw [hc, show (s.indexAbove hw : ℕ) - s.a (s.addVertexIndex hv).castSucc =
    s.indexAbove hw + 1 - s.a (s.addVertexIndex hv).castSucc - 1 by omega] at h₄
  simp only [addVertexMap_def]
  rw [W.listFaceMap_congr ((s.addVertex hv).isFace_factor_addVertex hw') h₁
      (pre' := s.factors.take (s.addVertexIndex hv))
      (post' := s.factors.drop (s.addVertexIndex hv + 1))
      (by rw [hc₁, Stratum.take_factors_addVertex]) (by rw [hc₁, Stratum.drop_factors_addVertex])
      (by rw [hc₁]) (by rw [hc₁]) (by rw [hc₁, hI₁, ha₁]),
    W.listFaceMap_congr (s.isFace_factor_addVertex hw) h₄
      (pre' := s.factors.take (s.addVertexIndex hv))
      (post' := s.factors.drop (s.addVertexIndex hv + 1)) (by rw [hc]) (by rw [hc]) (by rw [hc])
      (by rw [hc]) (by rw [hc]; omega),
    W.listFaceMap_congr ((s.addVertex hw).isFace_factor_addVertex hv') h₃
      (pre' := s.factors.take (s.addVertexIndex hv))
      (post' := s.factors.drop (s.addVertexIndex hv + 1))
      (by rw [hc₂, ← hc, Stratum.take_factors_addVertex])
      (by rw [hc₂, ← hc, Stratum.drop_factors_addVertex])
      (by rw [hc₂, factor_addVertex_addVertex_symm s hv hw hw' hv'])
      (by rw [hc₂, ← hc]) (by rw [hc₂, hI₂, ha₂])]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [W.listFaceMap_face_face_assoc _ _ (by omega) h₁ h₂ h₃ h₄]
  simp

/-- The square of two added vertices in different factors, the first one in the lower factor. -/
private lemma addVertexMap_comp_addVertexMap_of_lt (s : Stratum t) {v w : Fin (t.n + 1)}
    (hv : v ∉ s.vertices) (hw : w ∉ s.vertices) (hw' : w ∉ (s.addVertex hv).vertices)
    (hv' : v ∉ (s.addVertex hw).vertices) (hcd : s.addVertexIndex hv < s.addVertexIndex hw) :
    W.addVertexMap s hv ≫ W.addVertexMap (s.addVertex hv) hw' ≫
        eqToHom (congrArg W.totalObj (s.addVertex_comm hv hw hw' hv')) =
      W.addVertexMap s hw ≫ W.addVertexMap (s.addVertex hw) hv' := by
  set c := s.addVertexIndex hv with hc
  set d := s.addVertexIndex hw with hd
  set L := s.factors
  have hcd' : (c : ℕ) < d := hcd
  have hdL : (d : ℕ) < L.length := by simp [L]
  have hd₁ : (s.addVertex hv).addVertexIndex hw' = d := s.addVertexIndex_addVertex hv hw hw'
  have hc₂ : (s.addVertex hw).addVertexIndex hv' = c := s.addVertexIndex_addVertex hw hv hv'
  have hcd₁ : s.a c.succ ≤ s.a d.castSucc := s.a.monotone (Fin.succ_le_castSucc_iff.2 hcd)
  have hvw : v < w := ((s.lt_j_a_succ_addVertexIndex hv).trans_le (s.j.monotone hcd₁)).trans
    (s.j_a_castSucc_addVertexIndex_lt hw)
  have hI₁ := s.val_indexAbove_addVertex hv hw hw'
  have hI₂ := s.val_indexAbove_addVertex hw hv hv'
  simp only [hvw, ↓reduceIte] at hI₁
  simp only [hvw.not_gt, ↓reduceIte, add_zero] at hI₂
  have hle₁ : (s.indexAbove hv : ℕ) ≤ s.a c.succ :=
    Fin.le_def.1 (s.indexAbove_le_a_addVertexIndex hv)
  have hle₂ := Fin.le_def.1 (s.indexAbove_le_indexAbove hv hw hvw.le)
  have hlt₁ : (s.a c.castSucc : ℕ) < s.indexAbove hv :=
    Fin.lt_def.1 (s.a_addVertexIndex_lt_indexAbove hv)
  have ha₁ := s.val_a_addVertex_of_val_eq hv (x := d.castSucc)
    (y := Fin.castSucc (n := (s.addVertex hv).m) d) rfl
  have ha₂ := s.val_a_addVertex_of_val_eq hw (x := c.castSucc)
    (y := Fin.castSucc (n := (s.addVertex hw).m) c) rfl
  rw [Fin.le_def] at hcd₁
  simp only [show ¬ (s.a d.castSucc : ℕ) < s.indexAbove hv by omega, ↓reduceIte] at ha₁
  simp only [show (s.a c.castSucc : ℕ) < s.indexAbove hw by omega, ↓reduceIte] at ha₂
  -- the factors of the four strata, as lists
  have e₁ : L.drop (c + 1) =
      (L.drop (c + 1)).take (d - (c + 1)) ++ s.factor d :: L.drop (d + 1) := by
    conv_lhs => rw [← List.take_append_drop (d - (c + 1)) (L.drop (c + 1))]
    rw [List.drop_drop, show c + 1 + (d - (c + 1)) = (d : ℕ) by omega,
      List.drop_eq_getElem_cons hdL, Stratum.getElem_factors]
  have e₂ : L.take d = L.take c ++ s.factor c :: (L.drop (c + 1)).take (d - (c + 1)) := by
    conv_lhs => rw [← List.take_append_drop c (L.take d)]
    rw [List.take_take, min_eq_left hcd'.le, List.drop_take,
      List.drop_eq_getElem_cons (by omega), show (d : ℕ) - c = d - (c + 1) + 1 by omega,
      List.take_succ_cons, Stratum.getElem_factors]
  have e₃ : (s.addVertex hv).factors.take d =
      L.take c ++ (s.addVertex hv).factor c :: (L.drop (c + 1)).take (d - (c + 1)) := by
    rw [Stratum.factors_addVertex, List.take_append, List.take_of_length_le (by simp; omega),
      List.length_take, min_eq_left (by simp), show (d : ℕ) - c = d - (c + 1) + 1 by omega,
      List.take_succ_cons]
  have e₄ : (s.addVertex hv).factors.drop (d + 1) = L.drop (d + 1) := by
    rw [Stratum.factors_addVertex, List.drop_append, List.drop_of_length_le (by simp; omega),
      List.length_take, min_eq_left (by simp), show (d : ℕ) + 1 - c = d - c + 1 by omega,
      List.drop_succ_cons, List.drop_drop, List.nil_append]
    congr 1; omega
  have e₅ : (s.addVertex hw).factors.take c = L.take c := by
    rw [Stratum.factors_addVertex, List.take_append_of_le_length (by simp; omega),
      List.take_take, min_eq_left hcd'.le]
  have e₆ : (s.addVertex hw).factors.drop (c + 1) =
      (L.drop (c + 1)).take (d - (c + 1)) ++ (s.addVertex hw).factor d :: L.drop (d + 1) := by
    rw [Stratum.factors_addVertex, List.drop_append_of_le_length (by simp; omega), List.drop_take]
  -- the factors that the maps act on
  have f₁ : (s.addVertex hv).factor d = s.factor d := s.factor_addVertex_of_gt hv hcd
  have f₂ : (s.addVertex hw).factor c = s.factor c := s.factor_addVertex_of_lt hw hcd
  have f₃ : ((s.addVertex hv).addVertex hw').factor c = (s.addVertex hv).factor c :=
    (s.addVertex hv).factor_addVertex_of_lt hw' (hd₁ ▸ hcd)
  have f₄ : ((s.addVertex hw).addVertex hv').factor d = (s.addVertex hw).factor d :=
    (s.addVertex hw).factor_addVertex_of_gt hv' (hc₂ ▸ hcd)
  have hS := factor_addVertex_addVertex_symm s hv hw hw' hv'
  have key := W.listFaceMap_comp_listFaceMap (L.take c) ((L.drop (c + 1)).take (d - (c + 1)))
    (L.drop (d + 1)) (s.isFace_factor_addVertex hv) (s.isFace_factor_addVertex hw)
  rw [← Category.assoc, ← Category.assoc, comp_eqToHom_iff] at key
  simp only [Category.assoc] at key
  simp only [addVertexMap_def]
  rw [W.listFaceMap_congr (s.isFace_factor_addVertex hv) (s.isFace_factor_addVertex hv) rfl e₁
      rfl rfl rfl,
    W.listFaceMap_congr ((s.addVertex hv).isFace_factor_addVertex hw')
      (s.isFace_factor_addVertex hw) (by rw [hd₁, e₃]) (by rw [hd₁, e₄])
      (by rw [hd₁, ← hS, f₄]) (by rw [hd₁, f₁]) (by rw [hd₁]; rw [← hd]; omega),
    W.listFaceMap_congr (s.isFace_factor_addVertex hw) (s.isFace_factor_addVertex hw) e₂ rfl
      rfl rfl rfl,
    W.listFaceMap_congr ((s.addVertex hw).isFace_factor_addVertex hv')
      (s.isFace_factor_addVertex hv) (by rw [hc₂, e₅]) (by rw [hc₂, e₆])
      (by rw [hc₂, hS, f₃]) (by rw [hc₂, f₂]) (by rw [hc₂]; rw [← hc]; omega)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [reassoc_of% key]
  simp only [eqToHom_trans_assoc, eqToHom_trans]
  rfl

/-- Two vertices `v ≠ w` added to a stratum `s`, one after the other, give the same map in
either order, up to the equality of the two strata (`Stratum.addVertex_comm`): the face maps of
`W` on two factors of `s` commute, and two face maps on one factor commute by
`FlowModule.face_face` [Pardon2016, Definition 7.1.4]. -/
theorem addVertexMap_comp_addVertexMap (s : Stratum t) {v w : Fin (t.n + 1)}
    (hv : v ∉ s.vertices) (hw : w ∉ s.vertices) (hw' : w ∉ (s.addVertex hv).vertices)
    (hv' : v ∉ (s.addVertex hw).vertices) :
    W.addVertexMap s hv ≫ W.addVertexMap (s.addVertex hv) hw' ≫
        eqToHom (congrArg W.totalObj (s.addVertex_comm hv hw hw' hv')) =
      W.addVertexMap s hw ≫ W.addVertexMap (s.addVertex hw) hv' := by
  have hvw : v ≠ w := fun h ↦ hw' (by simp [h])
  rcases lt_trichotomy (s.addVertexIndex hv) (s.addVertexIndex hw) with h | h | h
  · exact W.addVertexMap_comp_addVertexMap_of_lt s hv hw hw' hv' h
  · rcases lt_or_gt_of_ne hvw with h' | h'
    · exact W.addVertexMap_comp_addVertexMap_of_eq s hv hw hw' hv' h.symm h'
    · rw [← reassoc_of% W.addVertexMap_comp_addVertexMap_of_eq s hw hv hv' hw' h h']
      simp
  · rw [← reassoc_of% W.addVertexMap_comp_addVertexMap_of_lt s hw hv hv' hw' h]
    simp

/-! ### Maps along chains of steps -/

open Stratum

/-- The composite of the one-step maps `mergeMap` and `addVertexMap` along a chain of strata. -/
def chainMap : {s s' : Stratum t} → Chain s s' → (W.totalObj s ⟶ W.totalObj s')
  | _, _, .nil _ => 𝟙 _
  | s, _, .merge i h₀ h₁ c => W.mergeMap s i h₀ h₁ ≫ chainMap c
  | s, _, .addVertex hv c => W.addVertexMap s hv ≫ chainMap c

@[simp]
lemma chainMap_nil (s : Stratum t) : W.chainMap (.nil s) = 𝟙 _ := (rfl)

@[simp]
lemma chainMap_merge {s s' : Stratum t} (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)
    (c : Chain (s.merge i h₀ h₁) s') :
    W.chainMap (.merge i h₀ h₁ c) = W.mergeMap s i h₀ h₁ ≫ W.chainMap c := (rfl)

@[simp]
lemma chainMap_addVertex {s s' : Stratum t} {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
    (c : Chain (s.addVertex hv) s') :
    W.chainMap (.addVertex hv c) = W.addVertexMap s hv ≫ W.chainMap c := (rfl)

/-- The map along a concatenation of chains is the composite of the maps along them. -/
@[simp, reassoc]
lemma chainMap_append {s s' s'' : Stratum t} (c : Chain s s') (c' : Chain s' s'') :
    W.chainMap (c.append c') = W.chainMap c ≫ W.chainMap c' := by
  induction c with
  | nil => simp
  | merge i h₀ h₁ c ih => simp [ih]
  | addVertex hv c ih => simp [ih]

end FlowModule

end SymplecticGeometry

end
