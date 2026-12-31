/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import TauCeti.Data.Finset.Sort

/-!
# Abstract simplicial complexes

Supplementary API for Mathlib's abstract simplicial complexes.

## Main definitions

* `PreAbstractSimplicialComplex.vertices`: the vertices of a precomplex, the `v` with `{v}` a
  face.
* `PreAbstractSimplicialComplex.IsFull`: a precomplex `P` is full in `K` when every face of `K`
  whose vertices are vertices of `P` is a face of `P`.

## Main results

* `AbstractSimplicialComplex.instNonemptyCoeSortFace`: a face of an abstract simplicial complex
  is nonempty as a type of vertices.
* `AbstractSimplicialComplex.fintypeCard_face_eq_card_sub_one_add_one`: a face `σ` of an
  abstract simplicial complex has `σ.card - 1 + 1` vertices.
* `PreAbstractSimplicialComplex.mem_sup`, `PreAbstractSimplicialComplex.mem_sSup`,
  `PreAbstractSimplicialComplex.mem_iSup`, `PreAbstractSimplicialComplex.mem_iSup₂`: a face of a
  supremum of precomplexes, in Mathlib's complete lattice, is a face of one of them.
* `PreAbstractSimplicialComplex.mem_sInf`, `PreAbstractSimplicialComplex.mem_iInf`: a face of an
  infimum of precomplexes is a nonempty finite set that is a face of each of them.
* `PreAbstractSimplicialComplex.isFull_sInf`, `PreAbstractSimplicialComplex.isFull_iInf`,
  `PreAbstractSimplicialComplex.IsFull.inf`: the precomplexes full in `K` are closed under
  infima.
* `PreAbstractSimplicialComplex.mem_top`: the faces of the full precomplex are the nonempty
  finite sets.
* `PreAbstractSimplicialComplex.vertices_bot`, `PreAbstractSimplicialComplex.vertices_top`: the
  void precomplex has no vertices, and every element of `ι` is a vertex of the full one.
* `AbstractSimplicialComplex.vertices_toPreAbstractSimplicialComplex`: every element of `ι` is a
  vertex of an abstract simplicial complex on `ι`.
* `PreAbstractSimplicialComplex.mem_vertices_map_iff`, `PreAbstractSimplicialComplex.vertices_map`:
  the vertices of the image `K.map f` are the images under `f` of the vertices of `K`; this is Tau
  Ceti's `PreAbstractSimplicialComplex.singleton_mem_map_iff` stated with `vertices`.
* `PreAbstractSimplicialComplex.mem_vertices_simplex_iff`,
  `PreAbstractSimplicialComplex.vertices_simplex`: the vertices of the simplex `simplex s` are the
  elements of `s`; this is Tau Ceti's `PreAbstractSimplicialComplex.singleton_mem_simplex` stated
  with `vertices`.
* `PreAbstractSimplicialComplex.coe_faceUnion`: for a precomplex with finitely many faces, Tau
  Ceti's finite vertex set `faceUnion` is `vertices`.
* `PreAbstractSimplicialComplex.vertices_restrict`: the vertices of the restriction `K.restrict S`
  are the elements of `S` that are vertices of `K`.
* `PreAbstractSimplicialComplex.map_val_restrict_of_vertices_subset`: Tau Ceti's
  `map_val_restrict`, for a set that contains the vertices.
* `PreAbstractSimplicialComplex.mem_addSingletons`: the faces of
  `PreAbstractSimplicialComplex.addSingletons ι K` are the faces of `K` and the singletons.
* `PreAbstractSimplicialComplex.mem_of_mem_addSingletons_of_one_lt_card`: a face of
  `addSingletons ι K` with at least two vertices is a face of `K`.
* `PreAbstractSimplicialComplex.addSingletonsCell`: a face of `K` with `k + 1` vertices, as a
  `k`-cell of `addSingletons ι K`.
* `PreAbstractSimplicialComplex.addSingletons_le_iff`: `addSingletons ι K` lies in an abstract
  simplicial complex exactly when `K` does.
* `PreAbstractSimplicialComplex.restrict_map_val`: relabeling a precomplex on a set `S` into the
  ambient type and restricting back to `S` gives it back; Tau Ceti's
  `PreAbstractSimplicialComplex.map_val_restrict` is the other composite.
* `PreAbstractSimplicialComplex.vertices_map_restrict`,
  `PreAbstractSimplicialComplex.isFull_map_restrict`: relabeling the restriction of `K` to a set
  `S` into the ambient type gives the full subcomplex of `K` on the vertices of `K` in `S`.
* `AbstractSimplicialComplex.RealizationCell.val_val_map`,
  `AbstractSimplicialComplex.RealizationCell.map_injective`: the vertices of the image of a cell
  under a simplicial map are the images of its vertices, and an injective simplicial map is
  injective on cells. The second is the argument that Tau Ceti gives inline, for the inclusion of
  a subcomplex, in `TauCeti.orderedSimplicialChainComplexMap_inclusion_f_injective`.
* `AbstractSimplicialComplex.RealizationCell.val_val_injective`: a cell is determined by its
  vertex set; this is Tau Ceti's `RealizationCell.ext` stated as injectivity.
* `AbstractSimplicialComplex.RealizationCell.coe_vertexEmbedding`,
  `AbstractSimplicialComplex.RealizationCell.card_filter_lt_vertexEmbedding`: the vertex
  enumeration of a cell is the increasing enumeration `Finset.orderEmbOfFin` of its vertex set,
  so its `j`-th vertex has exactly `j` smaller vertices in the cell.
* `AbstractSimplicialComplex.RealizationCell.vertexEmbedding_orderIsoOfFin_symm`,
  `AbstractSimplicialComplex.RealizationCell.face_val_orderIsoOfFin_symm`: the vertex of a cell at
  the position of a vertex `v` in increasing order is `v`, and the face there deletes `v`.
* `AbstractSimplicialComplex.RealizationCell.edge`: the `1`-cell of a face `{a, b}` with
  `a ≠ b`.
* `AbstractSimplicialComplex.RealizationCell.val_val_mem_of_subset`,
  `AbstractSimplicialComplex.RealizationCell.val_val_face_mem`: a cell whose vertices lie among
  those of a cell of a precomplex `M`, such as a face, is a cell of `M`.
* `PreAbstractSimplicialComplex.addSingletonsMap`: a vertex map `f` with `K.map f ≤ L` as a
  simplicial map from `addSingletons ι K` to `addSingletons κ L`; it sends the identity to the
  identity and composites to composites (`PreAbstractSimplicialComplex.addSingletonsMap_id`,
  `PreAbstractSimplicialComplex.addSingletonsMap_comp`).
* `PreAbstractSimplicialComplex.addSingletonsCellMap`: for injective `f`, its injective map on
  cells. A cell of `addSingletons κ L` with vertices in the range of `f` is an image cell when
  the faces of `L` with such vertices come from `K`
  (`PreAbstractSimplicialComplex.exists_addSingletonsCellMap_eq`); for `L = K.map f` the map is
  onto in positive degree.
* `PreAbstractSimplicialComplex.map_mono`: the image of a precomplex under a vertex map is
  monotone in the precomplex.
* `PreAbstractSimplicialComplex.SimplicialMap.map_id_le`,
  `PreAbstractSimplicialComplex.SimplicialMap.map_comp_le`: the bound `P.map f ≤ P'` for the
  identity, from `P ≤ P'`, and for a composite, from the bounds of its factors.
* `PreAbstractSimplicialComplex.mem_map_equiv_symm_iff`: relabelled along the inverse of an
  equivalence `e`, a precomplex has as faces the finite sets whose images under `e` are faces.
* `PreAbstractSimplicialComplex.mem_map_equiv_iff`: relabelled along an equivalence `e`, a
  precomplex has as faces the finite sets whose images under `e.symm` are faces.
* `PreAbstractSimplicialComplex.map_symm_of_map_eq`: if relabelling `K` along an equivalence
  `e` gives `L`, then relabelling `L` along `e.symm` gives back `K`.
* `PreAbstractSimplicialComplex.map_mem_iff_of_map_eq`: if relabelling `K` along an equivalence
  `e` gives `L`, then the image under `e` of a finite set is a face of `L` exactly when the set
  is a face of `K`.
* `PreAbstractSimplicialComplex.map_eq_iff_forall_map_mem_iff`: relabelling `K` along an
  equivalence `e` gives `L` exactly when `σ ↦ e '' σ` sends the faces of `K`, and only those, to
  faces of `L`.
-/

public section

namespace AbstractSimplicialComplex

/-- A face of an abstract simplicial complex, as a type of vertices, is nonempty. -/
instance instNonemptyCoeSortFace {ι : Type*} (K : AbstractSimplicialComplex ι)
    (s : TauCeti.SetLike.Face K) : Nonempty s.val :=
  (K.isRelLowerSet_faces.prop_of_mem s.property).coe_sort

/-- A face of an abstract simplicial complex, which is nonempty, has `σ.card - 1 + 1` vertices,
as a standard simplex of dimension `σ.card - 1` does. -/
theorem fintypeCard_face_eq_card_sub_one_add_one {ι : Type*} {K : AbstractSimplicialComplex ι}
    (σ : TauCeti.SetLike.Face K) : Fintype.card σ.val = σ.val.card - 1 + 1 := by
  rw [Fintype.card_coe, Nat.sub_one_add_one (Finset.card_ne_zero.mpr
    (K.isRelLowerSet_faces σ.property).1)]

end AbstractSimplicialComplex

namespace AbstractSimplicialComplex.RealizationCell

variable {α β : Type*} [DecidableEq β] {K : AbstractSimplicialComplex α}
  {L : AbstractSimplicialComplex β} {n : ℕ}

/-- The vertices of the image cell are the images of the vertices of the cell. This is not a
`simp` lemma: `simp` proves it from `map_face` and `coe_faceOrderHom_apply`. -/
theorem val_val_map (c : RealizationCell K n)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Set.InjOn f (↑c.val.val : Set α)) :
    (c.map f hf).val.val = c.val.val.image f := by
  rw [map_face, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]

/-- An injective simplicial map is injective on cells. -/
theorem map_injective
    {f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : Function.Injective f) :
    Function.Injective fun c : RealizationCell K n ↦ c.map f hf.injOn :=
  fun c d (h : c.map f hf.injOn = d.map f hf.injOn) ↦
  RealizationCell.ext (Finset.image_injective hf (by
    rw [← val_val_map c f hf.injOn, ← val_val_map d f hf.injOn, h]))

/-- A cell of an abstract simplicial complex is determined by its vertex set. -/
theorem val_val_injective : Function.Injective fun c : RealizationCell K n ↦ c.val.val :=
  fun _ _ ↦ RealizationCell.ext

variable [DecidableEq α] in
/-- The `1`-cell of `K` with the two vertices `a ≠ b`, for a face `{a, b}` of `K`. -/
def edge {a b : α} (h : ({a, b} : Finset α) ∈ K) (hab : a ≠ b) : RealizationCell K 1 :=
  ⟨⟨{a, b}, h⟩, Finset.card_pair hab⟩

variable [DecidableEq α] in
/-- The vertex set of the `1`-cell `RealizationCell.edge h hab` is `{a, b}`. -/
@[simp]
theorem edge_val_val {a b : α} (h : ({a, b} : Finset α) ∈ K) (hab : a ≠ b) :
    (edge h hab).val.val = {a, b} :=
  (rfl)

/-- A cell whose vertices lie among those of a cell of `M` is a cell of `M`. -/
theorem val_val_mem_of_subset {M : PreAbstractSimplicialComplex α} {k : ℕ}
    {c : RealizationCell K n} (hc : c.val.val ∈ M) (d : RealizationCell K k)
    (h : d.val.val ⊆ c.val.val) : d.val.val ∈ M :=
  (M.isRelLowerSet_faces hc).2 h (d.val.val.card_pos.mp (by rw [d.property]; omega))

section LinearOrder

variable [LinearOrder α]

/-- The vertex enumeration of a cell is the increasing enumeration of its vertex set. -/
theorem coe_vertexEmbedding (c : RealizationCell K n) :
    ⇑c.vertexEmbedding = c.val.val.orderEmbOfFin c.property :=
  Finset.orderEmbOfFin_unique _ c.vertexEmbedding_mem c.strictMono_vertexEmbedding

/-- The `j`-th vertex of a cell has exactly `j` smaller vertices in the cell. -/
theorem card_filter_lt_vertexEmbedding (c : RealizationCell K n) (j : Fin (n + 1)) :
    (c.val.val.filter (· < c.vertexEmbedding j)).card = j := by
  rw [coe_vertexEmbedding, Finset.card_filter_lt_orderEmbOfFin]

/-- The vertex of a cell at the position of `v` in increasing order is `v`. -/
@[simp]
theorem vertexEmbedding_orderIsoOfFin_symm (c : RealizationCell K n) (v : c.val.val) :
    c.vertexEmbedding ((c.val.val.orderIsoOfFin c.property).symm v) = v := by
  rw [coe_vertexEmbedding, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- The face of a cell that deletes the vertex at the position of `v` in increasing order is the
cell without `v`. -/
theorem face_val_orderIsoOfFin_symm (c : RealizationCell K (n + 1)) (v : c.val.val) :
    (c.face ((c.val.val.orderIsoOfFin c.property).symm v)).val.val = c.val.val.erase v := by
  simp

/-- Each face of a cell of `M` is a cell of `M`. -/
theorem val_val_face_mem {M : PreAbstractSimplicialComplex α} (c : RealizationCell K (n + 1))
    (hc : c.val.val ∈ M) (j : Fin (n + 2)) : (c.face j).val.val ∈ M :=
  val_val_mem_of_subset hc _ (c.face_val_subset j)

end LinearOrder

end AbstractSimplicialComplex.RealizationCell

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-! ### Suprema -/

section Suprema

variable {κ : Sort*} {σ : Finset ι}

/-- A face of the join `K ⊔ L` of two precomplexes is a face of `K` or of `L`. -/
@[simp]
theorem mem_sup {K L : PreAbstractSimplicialComplex ι} : σ ∈ K ⊔ L ↔ σ ∈ K ∨ σ ∈ L :=
  Iff.rfl

/-- A face of the supremum of a set of precomplexes is a face of one of them. -/
@[simp]
theorem mem_sSup {S : Set (PreAbstractSimplicialComplex ι)} : σ ∈ sSup S ↔ ∃ K ∈ S, σ ∈ K :=
  Set.mem_iUnion₂.trans (by simp only [exists_prop, mem_faces])

/-- A face of the supremum of a family of precomplexes is a face of one of them. -/
@[simp]
theorem mem_iSup {f : κ → PreAbstractSimplicialComplex ι} : σ ∈ ⨆ i, f i ↔ ∃ i, σ ∈ f i := by
  simp [iSup]

/-- A face of the supremum of a doubly indexed family of precomplexes is a face of one of them.
This is not a `simp` lemma: `simp` proves it from `mem_iSup`. -/
theorem mem_iSup₂ {κ' : κ → Sort*} {f : ∀ i, κ' i → PreAbstractSimplicialComplex ι} :
    σ ∈ ⨆ (i) (j), f i j ↔ ∃ i j, σ ∈ f i j := by
  simp

end Suprema

/-! ### Infima -/

section Infima

variable {κ : Sort*} {σ : Finset ι}

/-- A finite set is a face of the infimum of a set of precomplexes exactly when it is nonempty and
a face of each of them. The condition that it be nonempty matters only for the empty set of
precomplexes, whose infimum is the full precomplex `⊤`. -/
@[simp]
theorem mem_sInf {S : Set (PreAbstractSimplicialComplex ι)} :
    σ ∈ sInf S ↔ (∀ K ∈ S, σ ∈ K) ∧ σ.Nonempty :=
  (Set.mem_inter_iff _ _ _).trans (by simp only [Set.mem_iInter₂, mem_faces, Set.mem_ofPred_eq])

/-- A finite set is a face of the infimum of a family of precomplexes exactly when it is nonempty
and a face of each of them. -/
@[simp]
theorem mem_iInf {f : κ → PreAbstractSimplicialComplex ι} :
    σ ∈ ⨅ i, f i ↔ (∀ i, σ ∈ f i) ∧ σ.Nonempty := by
  simp [iInf]

end Infima

/-! ### Vertices -/

/-- The vertices of a precomplex: the `v` whose singleton is a face. -/
def vertices (P : PreAbstractSimplicialComplex ι) : Set ι :=
  {v | ({v} : Finset ι) ∈ P}

/-- A vertex of a precomplex is a `v` whose singleton is a face. -/
@[simp]
theorem mem_vertices {P : PreAbstractSimplicialComplex ι} {v : ι} :
    v ∈ P.vertices ↔ ({v} : Finset ι) ∈ P :=
  Iff.rfl

/-- The void precomplex has no vertices. -/
@[simp]
theorem vertices_bot : (⊥ : PreAbstractSimplicialComplex ι).vertices = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ↦ mem_vertices.not.mpr notMem_bot

/-- The faces of the full precomplex are the nonempty finite sets. -/
@[simp]
theorem mem_top {σ : Finset ι} : σ ∈ (⊤ : PreAbstractSimplicialComplex ι) ↔ σ.Nonempty :=
  Iff.rfl

/-- Every element of `ι` is a vertex of the full precomplex, whose faces are all nonempty finite
sets. -/
@[simp]
theorem vertices_top : (⊤ : PreAbstractSimplicialComplex ι).vertices = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ by simp

/-- A precomplex with fewer faces has fewer vertices. -/
theorem vertices_mono {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    P.vertices ⊆ Q.vertices :=
  fun _ hv ↦ h hv

/-- Every vertex of a face of `P` is a vertex of `P`. -/
theorem coe_subset_vertices {P : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ P) :
    (σ : Set ι) ⊆ P.vertices :=
  fun _ hv ↦ singleton_mem_of_mem hσ hv

/-! ### Full subcomplexes -/

/-- A precomplex `P` is full in a precomplex `K` when every face of `K` whose vertices are all
vertices of `P` is a face of `P`. This does not ask that `P ≤ K`; with it, `P` is a full
subcomplex of `K`: the faces of `K` spanned by vertices of `P`. -/
def IsFull (P K : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ τ ∈ K, (τ : Set ι) ⊆ P.vertices → τ ∈ P

theorem isFull_def {P K : PreAbstractSimplicialComplex ι} :
    P.IsFull K ↔ ∀ τ ∈ K, (τ : Set ι) ⊆ P.vertices → τ ∈ P :=
  Iff.rfl

/-- A face of `K` whose vertices are all vertices of a precomplex `P` full in `K` is a face
of `P`. -/
theorem IsFull.mem {P K : PreAbstractSimplicialComplex ι} (h : P.IsFull K) {τ : Finset ι}
    (hτ : τ ∈ K) (hτP : (τ : Set ι) ⊆ P.vertices) : τ ∈ P :=
  isFull_def.mp h τ hτ hτP

/-- A precomplex is full in itself. -/
theorem isFull_self (P : PreAbstractSimplicialComplex ι) : P.IsFull P :=
  isFull_def.mpr fun _ hτ _ ↦ hτ

/-- A precomplex full in `K` is full in every precomplex with fewer faces than `K`. -/
theorem IsFull.anti {P K L : PreAbstractSimplicialComplex ι} (h : P.IsFull K) (hLK : L ≤ K) :
    P.IsFull L :=
  isFull_def.mpr fun _ hτ hτP ↦ h.mem (hLK hτ) hτP

/-- The infimum of a set of precomplexes, each full in `K`, is full in `K`. -/
theorem isFull_sInf {S : Set (PreAbstractSimplicialComplex ι)}
    {K : PreAbstractSimplicialComplex ι} (h : ∀ P ∈ S, P.IsFull K) : (sInf S).IsFull K :=
  isFull_def.mpr fun _ hτ hτS ↦ mem_sInf.mpr ⟨fun P hP ↦
    (h P hP).mem hτ (hτS.trans (vertices_mono (sInf_le hP))), (K.isRelLowerSet_faces hτ).1⟩

/-- The infimum of a family of precomplexes, each full in `K`, is full in `K`. -/
theorem isFull_iInf {κ : Sort*} {f : κ → PreAbstractSimplicialComplex ι}
    {K : PreAbstractSimplicialComplex ι} (h : ∀ i, (f i).IsFull K) : (⨅ i, f i).IsFull K :=
  isFull_sInf (Set.forall_mem_range.mpr h)

/-- The infimum of two precomplexes full in `K` is full in `K`. -/
theorem IsFull.inf {P Q K : PreAbstractSimplicialComplex ι} (hP : P.IsFull K)
    (hQ : Q.IsFull K) : (P ⊓ Q).IsFull K :=
  isFull_def.mpr fun _ hτ hτPQ ↦ mem_inf.mpr ⟨hP.mem hτ (hτPQ.trans (vertices_mono inf_le_left)),
    hQ.mem hτ (hτPQ.trans (vertices_mono inf_le_right))⟩

/-- A vertex of the image `K.map f` is the image under `f` of a vertex of `K`, and conversely. -/
theorem mem_vertices_map_iff {κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {f : ι → κ} {y : κ} : y ∈ (K.map f).vertices ↔ ∃ x ∈ K.vertices, f x = y :=
  singleton_mem_map_iff

/-- The vertices of the image `K.map f` are the images under `f` of the vertices of `K`. -/
@[simp]
theorem vertices_map {κ : Type*} [DecidableEq κ] (K : PreAbstractSimplicialComplex ι)
    (f : ι → κ) : (K.map f).vertices = f '' K.vertices :=
  Set.ext fun _ ↦ mem_vertices_map_iff

/-- The vertices of the simplex on a finite set `s` are the elements of `s`. -/
theorem mem_vertices_simplex_iff {s : Finset ι} {v : ι} : v ∈ (simplex s).vertices ↔ v ∈ s :=
  singleton_mem_simplex

/-- The vertex set of the simplex on a finite set `s` is `s`. -/
@[simp]
theorem vertices_simplex (s : Finset ι) : (simplex s).vertices = s :=
  Set.ext fun _ ↦ mem_vertices_simplex_iff

/-- For a precomplex with finitely many faces, Tau Ceti's finite vertex set `faceUnion` is the
set of its vertices. -/
@[simp]
theorem coe_faceUnion [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) : (faceUnion hP : Set ι) = P.vertices :=
  Set.ext fun _ ↦ by simp

/-- The vertices of the restriction `K.restrict S` are the elements of `S` that are vertices of
`K`. -/
@[simp]
theorem vertices_restrict (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    (K.restrict S).vertices = Subtype.val ⁻¹' K.vertices :=
  Set.ext fun _ ↦ by classical simp [mem_vertices]

/-- If `s` contains every vertex of `K`, relabeling `K.restrict s` into the ambient type gives
back `K`. This is Tau Ceti's `map_val_restrict` with its hypothesis on the faces of `K` replaced
by one on its vertices. -/
theorem map_val_restrict_of_vertices_subset [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {s : Set ι} (hs : K.vertices ⊆ s) : (K.restrict s).map (Subtype.val : s → ι) = K :=
  map_val_restrict fun _ hτ ↦ (coe_subset_vertices hτ).trans hs

/-- A finite set is a face of `addSingletons ι K` exactly when it is a face of `K` or a
singleton. -/
@[simp]
theorem mem_addSingletons (K : PreAbstractSimplicialComplex ι) {t : Finset ι} :
    t ∈ addSingletons ι K ↔ t ∈ K ∨ ∃ v, t = {v} :=
  Iff.rfl

/-- A face of `addSingletons ι K` with at least two vertices is a face of `K`: the faces that
`addSingletons` adds are singletons. -/
theorem mem_of_mem_addSingletons_of_one_lt_card {K : PreAbstractSimplicialComplex ι}
    {t : Finset ι} (ht : t ∈ addSingletons ι K) (h : 1 < t.card) : t ∈ K := by
  rcases (mem_addSingletons K).mp ht with ht | ⟨v, rfl⟩
  · exact ht
  · rw [Finset.card_singleton] at h
    exact (lt_irrefl 1 h).elim

/-- The vertex set of a positive-dimensional cell of `addSingletons ι K` is a face of `K`. -/
theorem val_val_mem_of_realizationCell_addSingletons {K : PreAbstractSimplicialComplex ι}
    {n : ℕ} (c : AbstractSimplicialComplex.RealizationCell (addSingletons ι K) (n + 1)) :
    c.val.val ∈ K :=
  mem_of_mem_addSingletons_of_one_lt_card c.val.property (by rw [c.property]; omega)

/-- A face `σ` of `K` with `k + 1` vertices, as a `k`-cell of `addSingletons ι K`. -/
def addSingletonsCell {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {k : ℕ} (hσ : σ ∈ K)
    (hσc : σ.card = k + 1) : AbstractSimplicialComplex.RealizationCell (addSingletons ι K) k :=
  ⟨⟨σ, (mem_addSingletons K).mpr (Or.inl hσ)⟩, hσc⟩

@[simp]
theorem addSingletonsCell_val_val {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {k : ℕ}
    (hσ : σ ∈ K) (hσc : σ.card = k + 1) : (addSingletonsCell hσ hσc).val.val = σ :=
  (rfl)

/-- `addSingletons ι K` lies in an abstract simplicial complex `A` exactly when `K` does, since `A`
has every singleton. -/
theorem addSingletons_le_iff {K : PreAbstractSimplicialComplex ι}
    {A : AbstractSimplicialComplex ι} :
    (addSingletons ι K).toPreAbstractSimplicialComplex ≤ A.toPreAbstractSimplicialComplex ↔
      K ≤ A.toPreAbstractSimplicialComplex := by
  refine ⟨fun h σ hσ ↦ h ((mem_addSingletons K).mpr (Or.inl hσ)), fun h σ hσ ↦ ?_⟩
  rcases (mem_addSingletons K).mp hσ with hσ | ⟨v, rfl⟩
  · exact h hσ
  · exact A.singleton_mem v

/-- Relabeling a precomplex on `S` into `ι` and restricting back to `S` gives it back. -/
@[simp]
theorem restrict_map_val [DecidableEq ι] {S : Set ι} (L : PreAbstractSimplicialComplex S) :
    (L.map Subtype.val).restrict S = L :=
  SetLike.ext fun σ => by rw [mem_restrict_iff, image_mem_map_iff Subtype.val_injective]

/-- Relabeling the restriction `K.restrict S` along `Subtype.val` gives faces of `K`. -/
theorem map_val_restrict_le [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    (K.restrict S).map (Subtype.val : S → ι) ≤ K :=
  fun σ hσ ↦ ((mem_map_restrict_iff K S σ).mp hσ).1

/-- The vertices of the relabeled restriction `(K.restrict S).map Subtype.val` are the vertices
of `K` that lie in `S`. -/
theorem vertices_map_restrict [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    ((K.restrict S).map (Subtype.val : S → ι)).vertices = K.vertices ∩ S := by
  rw [vertices_map, vertices_restrict, Subtype.image_preimage_coe, Set.inter_comm]

/-- The relabeled restriction `(K.restrict S).map Subtype.val` is full in `K`: it is the full
subcomplex of `K` spanned by the vertices of `K` in `S`. -/
theorem isFull_map_restrict [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    ((K.restrict S).map (Subtype.val : S → ι)).IsFull K :=
  isFull_def.mpr fun _ hτ hτS ↦ (mem_map_restrict_iff K S _).mpr
    ⟨hτ, hτS.trans ((vertices_map_restrict K S).trans_subset Set.inter_subset_right)⟩

section AddSingletonsMap

variable {κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex κ} {f : ι → κ}

/-- If a vertex map `f` sends the faces of `K` to faces of `L`, the image of `addSingletons ι K`
under `f` lies in `addSingletons κ L`. -/
theorem map_addSingletons_le (h : K.map f ≤ L) :
    (addSingletons ι K).toPreAbstractSimplicialComplex.map f ≤
      (addSingletons κ L).toPreAbstractSimplicialComplex := by
  rintro _ ⟨σ, hσ, rfl⟩
  rcases (mem_addSingletons K).mp hσ with hσ | ⟨v, rfl⟩
  · exact (mem_addSingletons _).mpr (Or.inl (h ⟨σ, hσ, rfl⟩))
  · exact (mem_addSingletons _).mpr (Or.inr ⟨f v, Finset.image_singleton f v⟩)

variable (f) in
/-- A vertex map `f` that sends the faces of `K` to faces of `L`, as a simplicial map from
`addSingletons ι K` to `addSingletons κ L`. -/
def addSingletonsMap (h : K.map f ≤ L) :
    SimplicialMap (addSingletons ι K).toPreAbstractSimplicialComplex
      (addSingletons κ L).toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE f (map_addSingletons_le h)

variable (f) in
@[simp]
theorem coe_addSingletonsMap (h : K.map f ≤ L) : ⇑(addSingletonsMap f h) = f :=
  SimplicialMap.coe_ofMapLE f _

/-- `addSingletonsMap` of the identity vertex map is the identity simplicial map. -/
@[simp]
theorem addSingletonsMap_id [DecidableEq ι] (h : K.map id ≤ K) :
    addSingletonsMap id h = SimplicialMap.id _ :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- `addSingletonsMap` of a composite of vertex maps is the composite of the simplicial maps. -/
theorem addSingletonsMap_comp {τ : Type*} [DecidableEq τ] {P : PreAbstractSimplicialComplex τ}
    {f' : κ → τ} (h : K.map f ≤ L) (h' : L.map f' ≤ P) (h'' : K.map (f' ∘ f) ≤ P) :
    addSingletonsMap (f' ∘ f) h'' = (addSingletonsMap f' h').comp (addSingletonsMap f h) :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- For an injective vertex map `f`, the simplicial map `addSingletonsMap f h` is injective. -/
theorem addSingletonsMap_injective (hf : Function.Injective f) (h : K.map f ≤ L) :
    Function.Injective (addSingletonsMap f h) := by
  rwa [coe_addSingletonsMap]

/-- For a strictly increasing vertex map `f`, the simplicial map `addSingletonsMap f h` is strictly
increasing. -/
theorem strictMono_addSingletonsMap [Preorder ι] [Preorder κ] (hf : StrictMono f)
    (h : K.map f ≤ L) : StrictMono (addSingletonsMap f h) := by
  rwa [coe_addSingletonsMap]

open AbstractSimplicialComplex

/-- The image of an `m`-cell of `addSingletons ι K` under an injective vertex map `f` that sends
the faces of `K` to faces of `L`, as an `m`-cell of `addSingletons κ L`. -/
def addSingletonsCellMap (hf : Function.Injective f) (h : K.map f ≤ L) (m : ℕ) :
    RealizationCell (addSingletons ι K) m → RealizationCell (addSingletons κ L) m :=
  fun c => c.map (addSingletonsMap f h) (addSingletonsMap_injective hf h).injOn

theorem addSingletonsCellMap_apply (hf : Function.Injective f) (h : K.map f ≤ L) (m : ℕ)
    (c : RealizationCell (addSingletons ι K) m) :
    addSingletonsCellMap hf h m c =
      c.map (addSingletonsMap f h) (addSingletonsMap_injective hf h).injOn :=
  (rfl)

/-- The vertices of the image cell are the images of the vertices of the cell. -/
@[simp]
theorem val_val_addSingletonsCellMap (hf : Function.Injective f) (h : K.map f ≤ L) (m : ℕ)
    (c : RealizationCell (addSingletons ι K) m) :
    (addSingletonsCellMap hf h m c).val.val = c.val.val.image f := by
  rw [addSingletonsCellMap_apply, RealizationCell.val_val_map, coe_addSingletonsMap]

theorem addSingletonsCellMap_injective (hf : Function.Injective f) (h : K.map f ≤ L) (m : ℕ) :
    Function.Injective (addSingletonsCellMap hf h m) :=
  RealizationCell.map_injective (addSingletonsMap_injective hf h)

/-- Suppose that every face of `L` whose vertices lie in the range of `f` is the image of a face
of `K`. Then every cell of `addSingletons κ L` whose vertices lie in the range of `f` is the image
of a cell of `addSingletons ι K`. -/
theorem exists_addSingletonsCellMap_eq (hf : Function.Injective f) (h : K.map f ≤ L)
    (hL : ∀ σ ∈ L, (σ : Set κ) ⊆ Set.range f → σ ∈ K.map f) {m : ℕ}
    (d : RealizationCell (addSingletons κ L) m) (hd : (d.val.val : Set κ) ⊆ Set.range f) :
    ∃ c, addSingletonsCellMap hf h m c = d := by
  obtain ⟨σ, hσ, he⟩ : ∃ σ ∈ addSingletons ι K, σ.image f = d.val.val := by
    rcases (mem_addSingletons L).mp d.val.property with hd' | ⟨w, hw⟩
    · obtain ⟨σ, hσ, he⟩ := mem_map_iff.mp (hL _ hd' hd)
      exact ⟨σ, (mem_addSingletons K).mpr (Or.inl hσ), he⟩
    · obtain ⟨v, rfl⟩ : w ∈ Set.range f := hd (by simp [hw])
      exact ⟨{v}, (mem_addSingletons K).mpr (Or.inr ⟨v, rfl⟩), by rw [hw, Finset.image_singleton]⟩
  have hσc : σ.card = m + 1 := by rw [← Finset.card_image_of_injective σ hf, he, d.property]
  exact ⟨⟨⟨σ, hσ⟩, hσc⟩, RealizationCell.ext (by rw [val_val_addSingletonsCellMap, he])⟩

/-- In positive degree, every cell of `addSingletons κ (K.map f)` is the image of a cell of
`addSingletons ι K`: the singletons that `addSingletons` adds are `0`-cells. -/
theorem addSingletonsCellMap_surjective (hf : Function.Injective f) (n : ℕ) :
    Function.Surjective (addSingletonsCellMap hf (le_refl (K.map f)) (n + 1)) := fun d ↦
  exists_addSingletonsCellMap_eq hf le_rfl (fun _ hσ _ ↦ hσ) d fun _ hv ↦ by
    obtain ⟨σ, -, he⟩ := mem_map_iff.mp (val_val_mem_of_realizationCell_addSingletons d)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (he ▸ hv)
    exact ⟨v, rfl⟩

end AddSingletonsMap

section MapLE

variable {κ τ : Type*} [DecidableEq κ] [DecidableEq τ]

/-- The image of a precomplex under a vertex map is monotone in the precomplex. -/
theorem map_mono {K L : PreAbstractSimplicialComplex ι} (f : ι → κ) (h : K ≤ L) :
    K.map f ≤ L.map f :=
  Set.image_mono h

namespace SimplicialMap

/-- For `P ≤ Q`, the image of `P` under the identity simplicial map lies in `Q`. -/
theorem map_id_le [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) : P.map (id K) ≤ Q := by
  rwa [coe_id, map_id]

/-- For simplicial maps `f : K → K'` and `g : K' → K''`, if `f` sends `P` into `P'` and `g` sends
`P'` into `P''`, then `g ∘ f` sends `P` into `P''`. -/
theorem map_comp_le {K : PreAbstractSimplicialComplex ι} {K' : PreAbstractSimplicialComplex κ}
    {K'' : PreAbstractSimplicialComplex τ} {f : SimplicialMap K K'} {g : SimplicialMap K' K''}
    {P : PreAbstractSimplicialComplex ι} {P' : PreAbstractSimplicialComplex κ}
    {P'' : PreAbstractSimplicialComplex τ} (hf : P.map f ≤ P') (hg : P'.map g ≤ P'') :
    P.map (g.comp f) ≤ P'' := by
  rw [coe_comp, ← map_map]
  exact (map_mono g hf).trans hg

end SimplicialMap

end MapLE

section MapEquiv

variable {κ : Type*}

/-- Relabelled along the inverse of an equivalence `e`, a precomplex has as faces the finite sets
whose images under `e` are faces. -/
theorem mem_map_equiv_symm_iff [DecidableEq ι] (e : ι ≃ κ) {K : PreAbstractSimplicialComplex κ}
    {σ : Finset ι} : σ ∈ K.map e.symm ↔ σ.map e.toEmbedding ∈ K := by
  have h : (σ.map e.toEmbedding).image e.symm = σ := by
    classical
    rw [Finset.map_eq_image, Finset.image_image, Equiv.coe_toEmbedding, Equiv.symm_comp_self,
      Finset.image_id]
  rw [← image_mem_map_iff e.symm.injective, h]

/-- Relabelled along an equivalence `e`, a precomplex has as faces the finite sets whose images
under the inverse `e.symm` are faces. -/
theorem mem_map_equiv_iff [DecidableEq κ] (e : ι ≃ κ) {K : PreAbstractSimplicialComplex ι}
    {σ : Finset κ} : σ ∈ K.map e ↔ σ.map e.symm.toEmbedding ∈ K := by
  simpa only [Equiv.symm_symm] using mem_map_equiv_symm_iff e.symm (K := K) (σ := σ)

/-- If relabelling `K` along an equivalence `e` gives `L`, then relabelling `L` along `e.symm`
gives back `K`. -/
theorem map_symm_of_map_eq [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ)
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (h : K.map e.toEmbedding = L) :
    L.map e.symm.toEmbedding = K := by
  rw [← h, Equiv.coe_toEmbedding, Equiv.coe_toEmbedding, map_map, Equiv.symm_comp_self, map_id]

/-- If relabelling `K` along an equivalence `e` gives `L`, the image under `e` of a finite set is a
face of `L` exactly when the set is a face of `K`. -/
theorem map_mem_iff_of_map_eq [DecidableEq κ] {e : ι ≃ κ} {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (h : K.map e.toEmbedding = L) {σ : Finset ι} :
    σ.map e.toEmbedding ∈ L ↔ σ ∈ K := by
  rw [← h, Finset.map_eq_image]
  exact image_mem_map_iff e.injective

/-- Relabelling `K` along an equivalence `e` gives `L` exactly when, for every finite set `σ`, the
image of `σ` under `e` is a face of `L` if and only if `σ` is a face of `K`. -/
theorem map_eq_iff_forall_map_mem_iff [DecidableEq κ] {e : ι ≃ κ}
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ} :
    K.map e.toEmbedding = L ↔ ∀ σ : Finset ι, σ.map e.toEmbedding ∈ L ↔ σ ∈ K := by
  refine ⟨fun h _ => map_mem_iff_of_map_eq h, fun h => SetLike.ext fun σ => ?_⟩
  rw [Equiv.coe_toEmbedding, mem_map_equiv_iff, ← h, Finset.map_map,
    Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding, Finset.map_refl]

end MapEquiv

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Every element of `ι` is a vertex of an abstract simplicial complex on `ι`, since every
singleton is a face. -/
@[simp]
theorem vertices_toPreAbstractSimplicialComplex {ι : Type*} (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.vertices = Set.univ :=
  Set.eq_univ_of_forall K.singleton_mem

end AbstractSimplicialComplex

end
