/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalMap
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Map
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.FlowModule
public import SymplecticGeometry.Order.Hom.Set
public import TauCeti.Order.Hom.Set
import SymplecticGeometry.CategoryTheory.Monoidal.ListTensor

/-!
# Strata of a pulled-back flow module

For a map `f : Y ⟶ Z` of semisimplicial sets, a flow module `W` over generators `P` on `Z`, and a
triple `t` over the pulled-back generators `P.pullback f`, the strata of `t` correspond to those
of `t.map f` under `Stratum.map f`, and the factors of `s.map f` are the images under
`Triple.map f` of those of `s`. Since the object of `W.pullback f` at a triple is that of `W` at
its image, the strata of `W.pullback f` [Pardon2016, §7.1] and their objects are those of `W`,
and so are its product and face maps along strata, its maps between strata and its total maps.

## Main definitions and results

* `FlowModule.mem_strata_pullback_iff`: a stratum `s` of `t` is a stratum of `W.pullback f`
  exactly when `s.map f` is a stratum of `W`.
* `FlowModule.strataPullbackOrderIso`: the restriction of `Stratum.mapOrderIso f t` to an order
  isomorphism from the strata of `W.pullback f` at `t` to those of `W` at `t.map f`, and
  `FlowModule.iicPullbackOrderIso`, its restriction to the strata below a stratum and those below
  its image.
* `FlowModule.totalObj_pullback`: the object of `W.pullback f` along a stratum `s` is that of
  `W` along `s.map f`.
* `FlowModule.mergeMap_pullback`, `FlowModule.addVertexMap_pullback`,
  `FlowModule.chainMap_pullback`, `FlowModule.stratumMap_pullback`: the maps of `W.pullback f`
  along one step, along a chain of strata and between two strata are those of `W` along the
  images under `Stratum.map f`, up to `FlowModule.totalObj_pullback`; the lemmas ending in
  `_heq` state the same as heterogeneous equalities.
* `FlowModule.totalMap_pullback`: the total map of `W.pullback f` along `s` is that of `W`
  along `s.map f`, up to `FlowModule.totalObj_pullback`.

## Implementation notes

The sources and targets of the maps of `W.pullback f` and of `W` agree only up to
`FlowModule.totalObj_pullback`, `Stratum.map_addVertex` and `Stratum.map_top`, so the maps are
first compared as heterogeneous equalities, by induction on lists of triples and on chains, and
the statements with `eqToHom` follow by `CategoryTheory.conj_eqToHom_iff_heq'` and
`CategoryTheory.conj_eqToHom_iff_heq`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory TauCeti

universe v u

namespace SymplecticGeometry

namespace FlowModule

variable {Y Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (f : Y ⟶ Z) (W : FlowModule P C) (empty : C → Prop)
  {t : Triple (P.pullback f)}

variable {f W empty} in
/-- A stratum `s` of a triple `t` over the pulled-back generators is a stratum of the pulled-back
flow module `W.pullback f` exactly when its image `s.map f` is a stratum of `W`. -/
@[simp]
theorem mem_strata_pullback_iff {s : Stratum t} :
    s ∈ (W.pullback f).strata empty t ↔ s.map f ∈ W.strata empty (t.map f) := by
  simp only [mem_strata_iff, Stratum.factors_map, List.forall_mem_map,
    W.mem_support_pullback_iff empty]

variable (t) in
/-- The order isomorphism `Stratum.mapOrderIso f t` between the strata of `t` and those of
`t.map f`, restricted to the strata of `W.pullback f` at `t` and those of `W` at `t.map f`. -/
@[expose]
def strataPullbackOrderIso : (W.pullback f).strata empty t ≃o W.strata empty (t.map f) where
  toFun s := ⟨s.val.map f, mem_strata_pullback_iff.1 s.prop⟩
  invFun s := ⟨s.val.comap f, mem_strata_pullback_iff.2 (by rw [Stratum.map_comap]; exact s.prop)⟩
  left_inv s := Subtype.ext (Stratum.comap_map s.val)
  right_inv s := Subtype.ext (Stratum.map_comap s.val)
  map_rel_iff' := Stratum.map_le_map_iff

/-- The order isomorphism `strataPullbackOrderIso` sends a stratum `s` to `s.map f`. -/
@[simp]
lemma coe_strataPullbackOrderIso_apply (s : (W.pullback f).strata empty t) :
    (W.strataPullbackOrderIso f empty t s : Stratum (t.map f)) = s.val.map f :=
  (rfl)

/-- The inverse of `strataPullbackOrderIso` sends a stratum `s` to `s.comap f`. -/
@[simp]
lemma coe_strataPullbackOrderIso_symm_apply (s : W.strata empty (t.map f)) :
    ((W.strataPullbackOrderIso f empty t).symm s : Stratum t) = s.val.comap f :=
  (rfl)

variable {f W empty} in
/-- The order isomorphism `strataPullbackOrderIso` restricted to the strata below a stratum `s`
of `W.pullback f` and those below its image. -/
def iicPullbackOrderIso (s : (W.pullback f).strata empty t) :
    Set.Iic s ≃o Set.Iic (W.strataPullbackOrderIso f empty t s) :=
  (W.strataPullbackOrderIso f empty t).restrictIic s

/-- The order isomorphism `iicPullbackOrderIso s` sends a stratum `r` to `r.map f`. -/
@[simp]
lemma coe_coe_iicPullbackOrderIso_apply (s : (W.pullback f).strata empty t) (r : Set.Iic s) :
    ((iicPullbackOrderIso s r : W.strata empty (t.map f)) : Stratum (t.map f)) =
      r.val.val.map f :=
  (congrArg Subtype.val (OrderIso.restrictIic_apply_coe _ _ r)).trans
    (coe_strataPullbackOrderIso_apply ..)

/-- The inverse of `iicPullbackOrderIso s` sends a stratum `r` to `r.comap f`. -/
@[simp]
lemma coe_coe_iicPullbackOrderIso_symm_apply (s : (W.pullback f).strata empty t)
    (r : Set.Iic (W.strataPullbackOrderIso f empty t s)) :
    (((iicPullbackOrderIso s).symm r : (W.pullback f).strata empty t) : Stratum t) =
      r.val.val.comap f :=
  (congrArg Subtype.val (OrderIso.restrictIic_symm_apply_coe _ _ r)).trans
    (coe_strataPullbackOrderIso_symm_apply ..)

section faceProd

variable {f W empty} {t' t₁ t₂ : Triple (P.pullback f)} {k : ℕ}

/-- `strataPullbackOrderIso` sends the face of a stratum `s` along a face map `h` to the face of
its image along `h.map f` (`Stratum.map_face`). -/
theorem strataPullbackOrderIso_face (h : t.IsFace k t') (s : (W.pullback f).strata empty t') :
    W.strataPullbackOrderIso f empty t ⟨s.val.face h, face_mem_strata h s.prop⟩ =
      ⟨(W.strataPullbackOrderIso f empty t' s).val.face (h.map f),
        face_mem_strata (h.map f) (W.strataPullbackOrderIso f empty t' s).prop⟩ :=
  Subtype.ext <| by simp [Stratum.map_face]

/-- `strataPullbackOrderIso` sends the product of strata `s₁`, `s₂` along a product map `h` to
the product of their images along `h.map f` (`Stratum.map_prod`). -/
theorem strataPullbackOrderIso_strataProdMk (h : t.IsProd t₁ t₂)
    (s₁ : (W.pullback f).strata empty t₁) (s₂ : (W.pullback f).strata empty t₂) :
    W.strataPullbackOrderIso f empty t (strataProdMk h s₁ s₂) =
      strataProdMk (h.map f) (W.strataPullbackOrderIso f empty t₁ s₁)
        (W.strataPullbackOrderIso f empty t₂ s₂) :=
  Subtype.ext <| by simp [Stratum.map_prod]

/-- `iicPullbackOrderIso` commutes with `iicFaceOrderIso`, along a face map `h` and its image
`h.map f`, on the underlying strata of `t.map f`. -/
theorem coe_coe_iicPullbackOrderIso_iicFaceOrderIso_apply (h : t.IsFace k t')
    (s : (W.pullback f).strata empty t') (r : Set.Iic s) :
    ((iicPullbackOrderIso _ (iicFaceOrderIso h s r) : W.strata empty (t.map f)) :
        Stratum (t.map f)) =
      ((iicFaceOrderIso (h.map f) _ (iicPullbackOrderIso s r) : W.strata empty (t.map f)) :
        Stratum (t.map f)) := by
  simp [Stratum.map_face]

/-- `iicPullbackOrderIso` commutes with `iicProdOrderIso`, along a product map `h` and its image
`h.map f`, on the underlying strata of `t.map f`. -/
theorem coe_coe_iicPullbackOrderIso_iicProdOrderIso_apply (h : t.IsProd t₁ t₂)
    (s₁ : (W.pullback f).strata empty t₁) (s₂ : (W.pullback f).strata empty t₂)
    (r : Set.Iic s₁ × Set.Iic s₂) :
    ((iicPullbackOrderIso _ (iicProdOrderIso h s₁ s₂ r) : W.strata empty (t.map f)) :
        Stratum (t.map f)) =
      ((iicProdOrderIso (h.map f) _ _
          (Prod.map (iicPullbackOrderIso s₁) (iicPullbackOrderIso s₂) r) :
          W.strata empty (t.map f)) : Stratum (t.map f)) := by
  simp [Stratum.map_prod]

end faceProd

/-- The product of the objects of `W.pullback f` over a list of triples is the product of the
objects of `W` over the image of the list under `Triple.map f`. -/
theorem listTensor_obj_pullback (l : List (Triple (P.pullback f))) :
    listTensor (W.pullback f).obj l = listTensor W.obj (l.map (Triple.map f)) :=
  (listTensor_map W.obj (Triple.map f) l).symm

/-- The object of the pulled-back flow module `W.pullback f` along a stratum `s` is the object of
`W` along its image `s.map f`. -/
theorem totalObj_pullback (s : Stratum t) : (W.pullback f).totalObj s = W.totalObj (s.map f) := by
  rw [totalObj_def, totalObj_def, Stratum.factors_map, listTensor_obj_pullback]

/-! ### The maps along strata -/

open Stratum

/-- The one-step product map of `W.pullback f` on a list of triples is that of `W` on the image
of the list, along the image `h.map f` of the product map. -/
private lemma listProdMap_pullback_heq (pre post : List (Triple (P.pullback f)))
    {u u₁ u₂ : Triple (P.pullback f)} (h : u.IsProd u₁ u₂) :
    (W.pullback f).listProdMap pre post h ≍
      W.listProdMap (pre.map (Triple.map f)) (post.map (Triple.map f)) (h.map f) := by
  induction pre with
  | nil =>
    rw [listProdMap_nil, List.map_nil, listProdMap_nil, pullback_prod]
    congr 1 <;> try simp [listTensor_obj_pullback]
    all_goals rw [listTensor_obj_pullback]
    exact .rfl
  | cons a pre ih =>
    rw [listProdMap_cons, List.map_cons, listProdMap_cons]
    congr 1 <;> simp [listTensor_obj_pullback]

/-- The one-step face map of `W.pullback f` on a list of triples is that of `W` on the image of
the list, along the image `h.map f` of the face map. -/
private lemma listFaceMap_pullback_heq (pre post : List (Triple (P.pullback f)))
    {u u' : Triple (P.pullback f)} {k : ℕ} (h : u.IsFace k u') :
    (W.pullback f).listFaceMap pre post h ≍
      W.listFaceMap (pre.map (Triple.map f)) (post.map (Triple.map f)) (h.map f) := by
  induction pre with
  | nil =>
    rw [listFaceMap_nil, List.map_nil, listFaceMap_nil, pullback_face]
    congr 1
    simp [listTensor_obj_pullback]
  | cons a pre ih =>
    rw [listFaceMap_cons, List.map_cons, listFaceMap_cons]
    congr 1 <;> simp [listTensor_obj_pullback]

/-- The product map of `W.pullback f` that merges the factors `i - 1` and `i` of `s` is that of
`W` on `s.map f`, as a heterogeneous equality. -/
theorem mergeMap_pullback_heq (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    (W.pullback f).mergeMap s i h₀ h₁ ≍ W.mergeMap (s.map f) i h₀ h₁ := by
  rw [(W.pullback f).mergeMap_def s i h₀ h₁, W.mergeMap_eq_listProdMap (s.map f) i h₀ h₁
    ((s.isProd_factor_merge i h₀ h₁).map f) (pre := (s.factors.take (i - 1)).map (Triple.map f))
    (post := (s.factors.drop (i + 1)).map (Triple.map f)) (by simp; omega)
    (by rw [factors_map, ← List.map_cons, ← List.map_cons, ← List.map_append,
      s.take_append_factor_cons_factor_cons_drop i h₀ h₁])
    (by rw [← map_merge, factors_map, s.factors_merge, List.map_append, List.map_cons])]
  simpa only [eqToHom_comp_heq_iff, heq_eqToHom_comp_iff, comp_eqToHom_heq_iff,
    heq_comp_eqToHom_iff] using W.listProdMap_pullback_heq f _ _ _

/-- The product map of `W.pullback f` that merges the factors `i - 1` and `i` of `s` is that of
`W` on `s.map f`, up to the identifications `FlowModule.totalObj_pullback`. -/
theorem mergeMap_pullback (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    (W.pullback f).mergeMap s i h₀ h₁ = eqToHom (W.totalObj_pullback f s) ≫
      W.mergeMap (s.map f) i h₀ h₁ ≫ eqToHom (W.totalObj_pullback f (s.merge i h₀ h₁)).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (W.mergeMap_pullback_heq f s i h₀ h₁)

/-- The face map of `W.pullback f` that adds the vertex `v` to `s` is that of `W` on `s.map f`,
as a heterogeneous equality. -/
theorem addVertexMap_pullback_heq (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    (W.pullback f).addVertexMap s hv ≍
      W.addVertexMap (s.map f) (s.mapVertexOrderIso_mem_vertices_map_iff.not.2 hv) := by
  -- not `rw`: the right side of `addVertexMap_def` takes the factor of `s.addVertex hv` at an
  -- index of `s`, which the motive of `rw` does not accept as well typed
  refine (heq_of_eq ((W.pullback f).addVertexMap_def s hv)).trans (HEq.trans ?_
    (heq_of_eq (W.addVertexMap_eq_listFaceMap (s.map f) _ ((s.isFace_factor_addVertex hv).map f)
      (pre := (s.factors.take (s.addVertexIndex hv)).map (Triple.map f))
      (post := (s.factors.drop (s.addVertexIndex hv + 1)).map (Triple.map f))
      (by simp [addVertexIndex_map s hv])
      (by rw [indexAbove_map s hv, addVertexIndex_map s hv, a_map, Fin.val_cast, Fin.val_cast,
        Fin.cast_castSucc, Fin.cast_cast, Fin.cast_eq_self])
      (by rw [factors_map, ← List.map_cons, ← List.map_append, s.take_append_factor_cons_drop])
      (by rw [← map_addVertex, factors_map, s.factors_addVertex, List.map_append,
        List.map_cons]))).symm)
  simpa only [eqToHom_comp_heq_iff, heq_eqToHom_comp_iff, comp_eqToHom_heq_iff,
    heq_comp_eqToHom_iff] using W.listFaceMap_pullback_heq f _ _ _

/-- The face map of `W.pullback f` that adds the vertex `v` to `s` is that of `W` on `s.map f`,
up to the identifications `FlowModule.totalObj_pullback` and `Stratum.map_addVertex`. -/
theorem addVertexMap_pullback (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    (W.pullback f).addVertexMap s hv = eqToHom (W.totalObj_pullback f s) ≫
      W.addVertexMap (s.map f) (s.mapVertexOrderIso_mem_vertices_map_iff.not.2 hv) ≫
      eqToHom ((W.totalObj_pullback f _).trans (congrArg W.totalObj (s.map_addVertex hv))).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (W.addVertexMap_pullback_heq f s hv)

/-- The map of `W.pullback f` along a chain `c` of strata is that of `W` along its image
`c.map f`, as a heterogeneous equality. -/
theorem chainMap_pullback_heq {s s' : Stratum t} (c : Chain s s') :
    (W.pullback f).chainMap c ≍ W.chainMap (c.map f) := by
  induction c with
  | nil s =>
    rw [chainMap_nil, Chain.map_nil, chainMap_nil, totalObj_pullback]
  | merge i h₀ h₁ c ih =>
    rw [chainMap_merge, Chain.map_merge]
    refine (heq_comp (W.totalObj_pullback f _) (W.totalObj_pullback f _)
      (W.totalObj_pullback f _) (W.mergeMap_pullback_heq f _ i h₀ h₁) ih).trans
      (heq_of_eq (W.chainMap_merge (s := Stratum.map f _) i h₀ h₁ _).symm)
  | @addVertex s s' v hv c ih =>
    rw [chainMap_addVertex, Chain.map_addVertex]
    have key : ∀ {r : Stratum (t.map f)} (e : (s.addVertex hv).map f = r),
        W.chainMap (cast (congrArg (Chain · (s'.map f)) e) (c.map f)) ≍ W.chainMap (c.map f) := by
      rintro _ rfl
      rfl
    exact heq_comp (W.totalObj_pullback f _)
      ((W.totalObj_pullback f _).trans (congrArg W.totalObj (s.map_addVertex hv)))
      (W.totalObj_pullback f _) (W.addVertexMap_pullback_heq f _ hv)
      (ih.trans (key (s.map_addVertex hv)).symm) |>.trans
      (heq_of_eq (W.chainMap_addVertex _ _).symm)

/-- The map of `W.pullback f` along a chain `c` of strata is that of `W` along its image
`c.map f`, up to the identifications `FlowModule.totalObj_pullback`. -/
theorem chainMap_pullback {s s' : Stratum t} (c : Chain s s') :
    (W.pullback f).chainMap c = eqToHom (W.totalObj_pullback f s) ≫ W.chainMap (c.map f) ≫
      eqToHom (W.totalObj_pullback f s').symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (W.chainMap_pullback_heq f c)

/-- The map of `W.pullback f` between strata `s ≤ s'` is that of `W` between any strata `r ≤ r'`
of `t.map f` with `s.map f = r` and `s'.map f = r'`, as a heterogeneous equality. -/
theorem stratumMap_pullback_heq {s s' : Stratum t} (h : s ≤ s') {r r' : Stratum (t.map f)}
    (h' : r ≤ r') (hr : s.map f = r) (hr' : s'.map f = r') :
    (W.pullback f).stratumMap h ≍ W.stratumMap h' := by
  subst hr hr'
  obtain ⟨c⟩ := nonempty_chain_iff_le.2 h
  rw [← chainMap_eq_stratumMap _ c, ← chainMap_eq_stratumMap _ (c.map f)]
  exact W.chainMap_pullback_heq f c

/-- The map of `W.pullback f` between strata `s ≤ s'` is that of `W` between `s.map f` and
`s'.map f`, up to the identifications `FlowModule.totalObj_pullback`. -/
theorem stratumMap_pullback {s s' : Stratum t} (h : s ≤ s') :
    (W.pullback f).stratumMap h = eqToHom (W.totalObj_pullback f s) ≫
      W.stratumMap (map_monotone h) ≫ eqToHom (W.totalObj_pullback f s').symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (W.stratumMap_pullback_heq f h _ rfl rfl)

/-- The identification of the object of `W.pullback f` along the top stratum of `t` with its
object at `t` is that of `W` at `t.map f`. -/
private lemma totalObjTopIso_hom_pullback_heq :
    ((W.pullback f).totalObjTopIso t).hom ≍ (W.totalObjTopIso (t.map f)).hom := by
  rw [totalObjTopIso_def, totalObjTopIso_def]
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_comp_heq_iff, heq_eqToHom_comp_iff]
  exact .rfl

/-- The total map of the pulled-back flow module `W.pullback f` along a stratum `s` is the total
map of `W` along `s.map f`, after the identification `FlowModule.totalObj_pullback` of their
sources; their targets `(W.pullback f).obj t` and `W.obj (t.map f)` agree by
`FlowModule.pullback_obj`. -/
theorem totalMap_pullback (s : Stratum t) :
    (W.pullback f).totalMap s = eqToHom (W.totalObj_pullback f s) ≫ W.totalMap (s.map f) := by
  refine ((conj_eqToHom_iff_heq _ (W.totalMap (s.map f)) (W.totalObj_pullback f s) rfl).2
    ?_).trans (by simp)
  rw [totalMap_def, totalMap_def]
  exact heq_comp (W.totalObj_pullback f s)
    ((W.totalObj_pullback f _).trans (congrArg W.totalObj (map_top f t))) rfl
    (W.stratumMap_pullback_heq f _ _ rfl (map_top f t)) (W.totalObjTopIso_hom_pullback_heq f)

end FlowModule

end SymplecticGeometry

end
