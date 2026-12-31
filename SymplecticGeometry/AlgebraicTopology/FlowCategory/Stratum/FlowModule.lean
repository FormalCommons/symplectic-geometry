/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Support
public import SymplecticGeometry.CategoryTheory.Monoidal.Cartesian.PartOrd
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.Order.UpperLower.Prod
public import TauCeti.CategoryTheory.Monoidal.ListTensor
import TauCeti.Order.Interval.Set.Prod

/-!
# Flow modules along a stratum

For a flow module `W` in a monoidal category and a stratum `s` of a triple `t`
[Pardon2016, §7.1], the object of `W` along `s` is the monoidal product, in order, of the
objects of the factors of `s`. Each one-step operation that generates the order on strata
(`Stratum.Step`) gives a map between these objects, which applies a product map or a face map
of `W` to one or two factors and the identity to the others [Pardon2016, Definition 7.1.4].
These are the maps that the coherence of a flow module composes.

## Main definitions and results

* `FlowModule.Iic_prod_inter_strata`: the strata of `W` (`FlowModule.strata`) below a product
  `Stratum.prod h s₁ s₂` are the products of strata of `W` below `s₁` and below `s₂`, and
  `FlowModule.Iic_face_inter_strata`: those below a face `s.face h` are the faces of strata of
  `W` below `s`.
* `FlowModule.strataProdMk h s₁ s₂`: the product of two strata of `W`, as a stratum of `W`.
* `FlowModule.strataProdHom` and `FlowModule.strataFaceHom`: the products and faces of strata
  of `W`, as monotone maps; `FlowModule.strataProdHom_apply` gives the first by
  `FlowModule.strataProdMk`.
* `FlowModule.strataProd` and `FlowModule.strataFace`: the same maps as morphisms of `PartOrd`
  with its cartesian monoidal structure, evaluated by `simp` through
  `FlowModule.hom_strataProd` and `FlowModule.hom_strataFace`; they satisfy the
  identities of a flow module (`FlowModule.strataProd_assoc`, `FlowModule.strataFace_face`,
  `FlowModule.strataProd_face_left`, `FlowModule.strataProd_face_right`), by the identities of
  strata `Stratum.prod_assoc`, `Stratum.face_face`, `Stratum.prod_face_left` and
  `Stratum.prod_face_right`.
* `FlowModule.strataFlowModule W empty`: the strata of `W` as a flow module in `PartOrd`, with
  `strataProd` and `strataFace` as its product and face maps [Pardon2016, Definition 7.1.7];
  `FlowModule.strataFlowModule_obj`, `FlowModule.strataFlowModule_prod` and
  `FlowModule.strataFlowModule_face` give its objects and maps.
* `FlowModule.iicFaceOrderIso h s` and `FlowModule.iicProdOrderIso h s₁ s₂`: the face and the
  product of strata as order isomorphisms, from the strata of `W` below `s` onto those below its
  face, and from pairs of strata below `s₁` and `s₂`, with the product order, onto the strata
  below `Stratum.prod h s₁ s₂`. The first raises the codimension by one
  (`FlowModule.codim_iicFaceOrderIso_apply`), the second sends `(s₁', s₂')` to codimension
  `codim s₁' + codim s₂' + 1` (`FlowModule.codim_iicProdOrderIso_apply`), and each sends the
  elements below the top to those below the top (`FlowModule.preimage_iicFaceOrderIso_Iio`,
  `FlowModule.preimage_iicProdOrderIso_Iio`); for the product, these are the pairs with an entry
  strictly below `s₁` or `s₂`.
* `FlowModule.listProdMap` and `FlowModule.listFaceMap`: on the product
  `listTensor W.obj l = W.obj t₁ ⊗ (W.obj t₂ ⊗ ⋯ ⊗ (W.obj tₘ ⊗ 𝟙_ C))` of the objects of a list
  of triples, the product map on two adjacent entries and the face map on one entry, with the
  identity on the others. The `_nil` and `_cons` lemmas compute them by recursion on the prefix.
* `FlowModule.listProdMap_comp_listProdMap`, `FlowModule.listFaceMap_comp_listFaceMap`,
  `FlowModule.listProdMap_comp_listFaceMap` and `FlowModule.listFaceMap_comp_listProdMap`: two
  of these maps commute when they act on disjoint entries of a list, and
  `FlowModule.listFaceMap_face_face` is `FlowModule.face_face` on one entry.
* `FlowModule.listProdMap_assoc`: two product maps on three adjacent entries compose, in either
  order, to the same map (`FlowModule.prod_assoc`).
* `FlowModule.listProdMap_face_left` and `FlowModule.listProdMap_face_right`: the identities
  `FlowModule.prod_face_left` and `FlowModule.prod_face_right` of a flow module, on two adjacent
  entries of a list of triples.
* `FlowModule.listTensorAppendIso_hom_listProdMap_whiskerRight`,
  `FlowModule.listTensorAppendIso_hom_listFaceMap_whiskerRight` and their `whiskerLeft`
  versions: on a concatenation of two lists, a one-step map on entries of one of them is that
  map tensored with the identity of the other, through `TauCeti.listTensorAppendIso`.
* `FlowModule.totalObj W s`: the product of the objects of the factors of `s`, with
  `FlowModule.totalObjTopIso`, its identification with `W.obj t` for the top stratum;
  `FlowModule.totalObj_face` and `FlowModule.totalObj_prod_top` give it on the face of a stratum
  and on the product of two top strata; `FlowModule.totalObj_eq_of_factors_eq` identifies the
  objects along strata with the same factors, and `FlowModule.totalObjIsoOfFactorsEqSingleton`
  the object along a stratum with a single factor `u` with `W.obj u`.
* `FlowModule.mergeMap W s i h₀ h₁ : totalObj W s ⟶ totalObj W (s.merge i h₀ h₁)`, the product
  map on the factors `i - 1` and `i`, and
  `FlowModule.addVertexMap W s hv : totalObj W s ⟶ totalObj W (s.addVertex hv)`, the face map
  on the factor that receives the added vertex. `FlowModule.mergeMap_eq_listProdMap` and
  `FlowModule.addVertexMap_eq_listFaceMap` give them through any split of the factors.
* `FlowModule.mergeMap_face`, `FlowModule.addVertexMap_face`: for a face map `h`, the merge and
  add-vertex maps of `W` on the face `s.face h` of a stratum are those on `s`, up to the
  identifications `FlowModule.totalObj_face` of the objects.
* `FlowModule.addVertexMap_comp_addVertexMap`: the maps along two added vertices commute, up to
  the equality of strata `Stratum.addVertex_comm`.
* `FlowModule.mergeMap_comp_mergeMap`: two merges of a stratum commute as maps, along the
  equality `Stratum.merge_merge` of the strata they lead to.
* `FlowModule.chainMap W c`: the composite of the one-step maps along a chain `c` of strata
  (`Stratum.Chain`, in `SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order`), and
  `FlowModule.chainMap_append`: it turns concatenation into composition;
  `FlowModule.chainMap_self`: along a chain from a stratum to itself, it is the identity.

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

/-! ### The strata of a flow module below a product stratum -/

/-- The strata of a flow module `W` at `t` below the product `Stratum.prod h s₁ s₂` of strata
along a product map `h : t.IsProd t₁ t₂` are the products `Stratum.prod h s₁' s₂'` of strata
`s₁' ≤ s₁` and `s₂' ≤ s₂` of `W` [Pardon2016, §7.1]. Here `s₁` and `s₂` need not be strata of
`W` themselves. -/
theorem Iic_prod_inter_strata (empty : C → Prop) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂)
    (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    Set.Iic (Stratum.prod h s₁ s₂) ∩ W.strata empty t =
      Set.image2 (Stratum.prod h) (Set.Iic s₁ ∩ W.strata empty t₁)
        (Set.Iic s₂ ∩ W.strata empty t₂) := by
  ext s
  rw [Stratum.Iic_prod, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨s₁', h₁, s₂', h₂, rfl⟩, hs⟩
    obtain ⟨hs₁, hs₂⟩ := (prod_mem_strata_iff h).1 hs
    exact ⟨s₁', ⟨h₁, hs₁⟩, s₂', ⟨h₂, hs₂⟩, rfl⟩
  · rintro ⟨s₁', ⟨h₁, hs₁⟩, s₂', ⟨h₂, hs₂⟩, rfl⟩
    exact ⟨⟨s₁', h₁, s₂', h₂, rfl⟩, prod_mem_strata h hs₁ hs₂⟩

/-- The strata of a flow module `W` at `t` below the stratum `s.face h` given by a face map
`h : t.IsFace k t'` are the strata `s'.face h` given by strata `s' ≤ s` of `W` at `t'`
[Pardon2016, §7.1]. Here `s` need not be a stratum of `W` itself. -/
theorem Iic_face_inter_strata (empty : C → Prop) {t t' : Triple P} {k : ℕ} (h : t.IsFace k t')
    (s : Stratum t') :
    Set.Iic (s.face h) ∩ W.strata empty t =
      Stratum.face h '' (Set.Iic s ∩ W.strata empty t') := by
  ext r
  rw [Stratum.Iic_face, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨r₀, hr₀, rfl⟩, hr⟩
    exact ⟨r₀, ⟨hr₀, (face_mem_strata_iff h).1 hr⟩, rfl⟩
  · rintro ⟨r₀, ⟨hr₀, hr⟩, rfl⟩
    exact ⟨⟨r₀, hr₀, rfl⟩, face_mem_strata h hr⟩

/-! ### The flow module of strata -/

section strataFlowModule

variable (empty : C → Prop) {t t₁ t₂ t₃ t₁₂ t₂₃ t' t₁' t₂' : Triple P} {j k : ℕ}

variable {W empty} in
/-- The product `Stratum.prod h s₁ s₂` of strata of `W` along a product map `h : t.IsProd t₁ t₂`,
as a stratum of `W`. It is the curried form of `strataProdHom` (`strataProdHom_apply`). Unlike
`strataProdHom`, whose body is not exposed, it unfolds to the element of the subtype, so that the
elements of types such as `Set.Iic (strataProdMk h s₁ s₂)` are seen to be strata of `W` at `t`. -/
abbrev strataProdMk (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁) (s₂ : W.strata empty t₂) :
    W.strata empty t :=
  ⟨Stratum.prod h s₁.val s₂.val, prod_mem_strata h s₁.prop s₂.prop⟩

/-- The product of strata along a product map `h : t.IsProd t₁ t₂`, as a monotone map from pairs
of strata of `W` at `t₁` and `t₂` to the strata of `W` at `t`. Its domain is written as the
underlying type of the product in `PartOrd`, which is `W.strata empty t₁ × W.strata empty t₂`
up to definitional unfolding: that is the type `simp` sees in the coercion of `strataProd`, so
`coe_strataProdHom_apply` applies after `hom_strataProd`. -/
def strataProdHom (h : t.IsProd t₁ t₂) :
    ↑(PartOrd.of (W.strata empty t₁) ⊗ PartOrd.of (W.strata empty t₂)) →o W.strata empty t where
  toFun x := strataProdMk h x.fst x.snd
  monotone' _ _ hx := Stratum.prod_le_prod h hx.1 hx.2

/-- The product of strata of `W` is `strataProdMk` on the two factors. -/
lemma strataProdHom_apply (h : t.IsProd t₁ t₂)
    (x : ↑(PartOrd.of (W.strata empty t₁) ⊗ PartOrd.of (W.strata empty t₂))) :
    W.strataProdHom empty h x = strataProdMk h x.fst x.snd :=
  (rfl)

/-- The product of strata of `W` sends a pair of strata to their product. -/
@[simp]
lemma coe_strataProdHom_apply (h : t.IsProd t₁ t₂)
    (x : ↑(PartOrd.of (W.strata empty t₁) ⊗ PartOrd.of (W.strata empty t₂))) :
    (W.strataProdHom empty h x).val = Stratum.prod h x.fst.val x.snd.val :=
  (rfl)

/-- The product of strata `strataProdHom`, as a morphism of `PartOrd` with its cartesian monoidal
structure. -/
def strataProd (h : t.IsProd t₁ t₂) :
    PartOrd.of (W.strata empty t₁) ⊗ PartOrd.of (W.strata empty t₂) ⟶
      PartOrd.of (W.strata empty t) :=
  PartOrd.ofHom (W.strataProdHom empty h)

/-- The monotone map underlying `strataProd` is `strataProdHom`. This is how `simp` evaluates
`strataProd`, as `Cartesian/PartOrd.lean` explains. -/
@[simp]
lemma hom_strataProd (h : t.IsProd t₁ t₂) :
    (W.strataProd empty h).hom = W.strataProdHom empty h :=
  (rfl)

/-- The product of strata of `W` sends a pair of strata to their product. Not `@[simp]`: `simp`
evaluates `strataProd` by `hom_strataProd` and `coe_strataProdHom_apply`. -/
lemma coe_strataProd_apply (h : t.IsProd t₁ t₂)
    (x : ↑(PartOrd.of (W.strata empty t₁) ⊗ PartOrd.of (W.strata empty t₂))) :
    (W.strataProd empty h x).val = Stratum.prod h x.fst.val x.snd.val :=
  (rfl)

/-- The face of strata along a face map `h : t.IsFace k t'`, as a monotone map from the strata
of `W` at `t'` to those at `t`. -/
def strataFaceHom (h : t.IsFace k t') : W.strata empty t' →o W.strata empty t where
  toFun s := ⟨s.val.face h, face_mem_strata h s.prop⟩
  monotone' _ _ hs := Stratum.face_le_face h hs

/-- The face of strata of `W` along `h` sends a stratum `s` to `s.face h`. -/
@[simp]
lemma coe_strataFaceHom_apply (h : t.IsFace k t') (s : W.strata empty t') :
    (W.strataFaceHom empty h s).val = s.val.face h :=
  (rfl)

/-- The face of strata `strataFaceHom`, as a morphism of `PartOrd`. -/
def strataFace (h : t.IsFace k t') :
    PartOrd.of (W.strata empty t') ⟶ PartOrd.of (W.strata empty t) :=
  PartOrd.ofHom (W.strataFaceHom empty h)

/-- The monotone map underlying `strataFace` is `strataFaceHom`. This is how `simp` evaluates
`strataFace`, as `Cartesian/PartOrd.lean` explains. -/
@[simp]
lemma hom_strataFace (h : t.IsFace k t') :
    (W.strataFace empty h).hom = W.strataFaceHom empty h :=
  (rfl)

/-- The face of strata of `W` along `h` sends a stratum `s` to `s.face h`. Not `@[simp]`: `simp`
evaluates `strataFace` by `hom_strataFace` and `coe_strataFaceHom_apply`. -/
lemma coe_strataFace_apply (h : t.IsFace k t') (s : ↑(PartOrd.of (W.strata empty t'))) :
    (W.strataFace empty h s).val = s.val.face h :=
  (rfl)

/-- The products of strata of `W` satisfy the associativity of a flow module, by
`Stratum.prod_assoc`. -/
lemma strataProd_assoc (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃)
    (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) :
    (W.strataProd empty h₁₂ ▷ _) ≫ W.strataProd empty h =
      (α_ _ _ _).hom ≫ (_ ◁ W.strataProd empty h₂₃) ≫ W.strataProd empty h' := by
  refine PartOrd.ext fun x ↦ Subtype.ext ?_
  simp [Stratum.prod_assoc h₁₂ h h₂₃ h']

/-- The faces of strata of `W` along two face maps commute, by `Stratum.face_face`. -/
lemma strataFace_face (hjk : j < k) (h₁ : t.IsFace k t₁) (h₂ : t₁.IsFace j t₂)
    (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂) :
    W.strataFace empty h₂ ≫ W.strataFace empty h₁ =
      W.strataFace empty h₄ ≫ W.strataFace empty h₃ := by
  refine PartOrd.ext fun s ↦ Subtype.ext ?_
  simp [Stratum.face_face hjk h₁ h₂ h₃ h₄]

/-- A face of the first factor of a product of strata of `W` is a face of the product, by
`Stratum.prod_face_left`. -/
lemma strataProd_face_left (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂)
    (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') :
    (W.strataFace empty h₁ ▷ _) ≫ W.strataProd empty h =
      W.strataProd empty h' ≫ W.strataFace empty hf := by
  refine PartOrd.ext fun x ↦ Subtype.ext ?_
  simp [Stratum.prod_face_left h₁ h h' hf]

/-- A face of the second factor of a product of strata of `W` is a face of the product, by
`Stratum.prod_face_right`. -/
lemma strataProd_face_right (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂)
    (h' : t'.IsProd t₁ t₂') (hf : t.IsFace (t₁.n + j) t') :
    (_ ◁ W.strataFace empty h₂) ≫ W.strataProd empty h =
      W.strataProd empty h' ≫ W.strataFace empty hf := by
  refine PartOrd.ext fun x ↦ Subtype.ext ?_
  simp [Stratum.prod_face_right h₂ h h' hf]

/-- The flow module of strata of a flow module `W` [Pardon2016, Definition 7.1.7]: a flow module
in the category `PartOrd` of partial orders, with its cartesian monoidal structure, whose object
at a triple `t` is the partial order `W.strata empty t` of strata of `W` at `t`. Its product map
along `h : t.IsProd t₁ t₂` is `strataProd`, which sends a pair of strata to `Stratum.prod h`, and
its face map along `h : t.IsFace k t'` is `strataFace`, which sends a stratum `s` to
`s.face h`.

It is reducible, so that `simp` sees its objects and maps as `PartOrd.of (W.strata empty t)`,
`strataProd` and `strataFace`, and evaluates them by `hom_strataProd` and `hom_strataFace`,
whatever the type of the element. The cost is that `simp` unfolds its maps before it matches
them, so the generic simp lemmas of `FlowModule` stated for `V.prod h` or `V.face h` do not
apply to it; use them with `rw`. -/
@[reducible, expose]
def strataFlowModule : FlowModule P PartOrd.{v} where
  obj t := PartOrd.of (W.strata empty t)
  prod h := W.strataProd empty h
  face h := W.strataFace empty h
  prod_assoc := W.strataProd_assoc empty
  face_face := W.strataFace_face empty
  prod_face_left := W.strataProd_face_left empty
  prod_face_right := W.strataProd_face_right empty

/-- The object of the flow module of strata at a triple `t` is the partial order of the strata
of `W` at `t`. -/
lemma strataFlowModule_obj (t : Triple P) :
    (W.strataFlowModule empty).obj t = PartOrd.of (W.strata empty t) :=
  (rfl)

/-- The product map of the flow module of strata along `h` is the product of strata
`strataProd`. -/
lemma strataFlowModule_prod (h : t.IsProd t₁ t₂) :
    (W.strataFlowModule empty).prod h = W.strataProd empty h :=
  (rfl)

/-- The face map of the flow module of strata along `h` is the face of strata `strataFace`. -/
lemma strataFlowModule_face (h : t.IsFace k t') :
    (W.strataFlowModule empty).face h = W.strataFace empty h :=
  (rfl)

end strataFlowModule

/-! ### The strata of a flow module below a face and below a product, as posets -/

section iicOrderIso

variable {W} {empty : C → Prop} {t t₁ t₂ t' : Triple P} {k : ℕ}

/-- The face of strata along a face map `h : t.IsFace k t'`, from the strata of `W` below a
stratum `s` of `W` at `t'` to the strata of `W` below its face, as an order isomorphism: the face
of strata reflects the order (`Stratum.face_le_face_iff`), and every stratum of `W` below the face
of `s` is the face of one below `s` (`FlowModule.Iic_face_inter_strata`). -/
noncomputable def iicFaceOrderIso (h : t.IsFace k t') (s : W.strata empty t') :
    Set.Iic s ≃o Set.Iic (⟨s.val.face h, face_mem_strata h s.prop⟩ : W.strata empty t) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun x ↦ ⟨⟨x.val.val.face h, face_mem_strata h x.val.prop⟩, Stratum.face_le_face h x.prop⟩)
      fun _ _ ↦ Stratum.face_le_face_iff h)
    fun r ↦ by
      obtain ⟨r₀, ⟨hr₀, hr₀'⟩, e⟩ :=
        (W.Iic_face_inter_strata empty h s.val).subset ⟨r.prop, r.val.prop⟩
      exact ⟨⟨⟨r₀, hr₀'⟩, hr₀⟩, Subtype.ext (Subtype.ext e)⟩

/-- `FlowModule.iicFaceOrderIso h s` sends a stratum `s'` to `s'.face h`. -/
@[simp]
lemma coe_coe_iicFaceOrderIso_apply (h : t.IsFace k t') (s : W.strata empty t')
    (x : Set.Iic s) :
    ((iicFaceOrderIso h s x : W.strata empty t) : Stratum t) = x.val.val.face h :=
  (rfl)

/-- The inverse of `FlowModule.iicFaceOrderIso h s` sends a stratum to the stratum whose face it
is. -/
@[simp]
lemma face_coe_coe_iicFaceOrderIso_symm_apply (h : t.IsFace k t') (s : W.strata empty t')
    (x : Set.Iic (⟨s.val.face h, face_mem_strata h s.prop⟩ : W.strata empty t)) :
    (((iicFaceOrderIso h s).symm x : W.strata empty t') : Stratum t').face h = x.val.val := by
  rw [← coe_coe_iicFaceOrderIso_apply, OrderIso.apply_symm_apply]

/-- `FlowModule.iicFaceOrderIso` raises the codimension by one (`Stratum.codim_face`). -/
lemma codim_iicFaceOrderIso_apply (h : t.IsFace k t') (s : W.strata empty t') (x : Set.Iic s) :
    ((iicFaceOrderIso h s x : W.strata empty t) : Stratum t).codim = x.val.val.codim + 1 := by
  rw [coe_coe_iicFaceOrderIso_apply, Stratum.codim_face]

/-- `FlowModule.iicFaceOrderIso h s` sends the top `s` of `Set.Iic s` to the top of the strata
below the face of `s`, which is that face. -/
lemma iicFaceOrderIso_top (h : t.IsFace k t') (s : W.strata empty t') :
    iicFaceOrderIso h s ⊤ = ⊤ :=
  map_top _

/-- `FlowModule.iicFaceOrderIso h s` sends the strata below `s` other than `s` to the strata below
the face of `s` other than that face. -/
theorem preimage_iicFaceOrderIso_Iio (h : t.IsFace k t') (s : W.strata empty t') :
    iicFaceOrderIso h s ⁻¹' Set.Iio ⟨⟨s.val.face h, face_mem_strata h s.prop⟩, Set.self_mem_Iic⟩ =
      Set.Iio ⟨s, Set.self_mem_Iic⟩ := by
  rw [OrderIso.preimage_Iio]
  refine congrArg Set.Iio ((OrderIso.symm_apply_eq _).2 ?_)
  rw [(Set.Iic.eq_top_iff (x := ⟨s, Set.self_mem_Iic⟩)).2 rfl, iicFaceOrderIso_top]
  exact Set.Iic.eq_top_iff.2 rfl

/-- The product of strata along a product map `h : t.IsProd t₁ t₂`, from pairs of strata of `W`
below `s₁` and below `s₂`, with Mathlib's product order, to the strata of `W` below
`Stratum.prod h s₁ s₂`, as an order isomorphism: the product of strata reflects the order
(`Stratum.prod_le_prod_iff`), and every stratum of `W` below the product is the product of strata
below `s₁` and `s₂` (`FlowModule.Iic_prod_inter_strata`). It has the same underlying map as
`FlowModule.iicProdEmbedding`, whose domain is the type synonym `PosetProd`. -/
noncomputable def iicProdOrderIso (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) :
    Set.Iic s₁ × Set.Iic s₂ ≃o Set.Iic (strataProdMk h s₁ s₂) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun x ↦ ⟨strataProdMk h x.1.val x.2.val, Stratum.prod_le_prod h x.1.prop x.2.prop⟩)
      fun _ _ ↦ Stratum.prod_le_prod_iff h)
    fun r ↦ by
      obtain ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, e⟩ :=
        (W.Iic_prod_inter_strata empty h s₁.val s₂.val).subset ⟨r.prop, r.val.prop⟩
      exact ⟨(⟨⟨a, ha'⟩, ha⟩, ⟨⟨b, hb'⟩, hb⟩), Subtype.ext (Subtype.ext e)⟩

/-- `FlowModule.iicProdOrderIso h s₁ s₂` sends a pair of strata `(s₁', s₂')` to
`Stratum.prod h s₁' s₂'`. -/
@[simp]
lemma coe_coe_iicProdOrderIso_apply (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) (x : Set.Iic s₁ × Set.Iic s₂) :
    ((iicProdOrderIso h s₁ s₂ x : W.strata empty t) : Stratum t) =
      Stratum.prod h x.1.val.val x.2.val.val :=
  (rfl)

/-- The inverse of `FlowModule.iicProdOrderIso h s₁ s₂` sends a stratum to the pair of strata
whose product it is. -/
@[simp]
lemma prod_coe_coe_iicProdOrderIso_symm_apply (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) (x : Set.Iic (strataProdMk h s₁ s₂)) :
    Stratum.prod h ((iicProdOrderIso h s₁ s₂).symm x).1.val.val
      ((iicProdOrderIso h s₁ s₂).symm x).2.val.val = x.val.val := by
  rw [← coe_coe_iicProdOrderIso_apply, OrderIso.apply_symm_apply]

/-- `FlowModule.iicProdOrderIso` sends a pair of strata to a stratum whose codimension is the sum
of theirs plus one (`Stratum.codim_prod`). -/
lemma codim_iicProdOrderIso_apply (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) (x : Set.Iic s₁ × Set.Iic s₂) :
    ((iicProdOrderIso h s₁ s₂ x : W.strata empty t) : Stratum t).codim =
      x.1.val.val.codim + x.2.val.val.codim + 1 := by
  rw [coe_coe_iicProdOrderIso_apply, Stratum.codim_prod]

/-- `FlowModule.iicProdOrderIso h s₁ s₂` sends the pair `(s₁, s₂)` of tops to the top
`Stratum.prod h s₁ s₂` of the strata below the product. -/
lemma iicProdOrderIso_top (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) : iicProdOrderIso h s₁ s₂ ⊤ = ⊤ :=
  map_top _

/-- `FlowModule.iicProdOrderIso h s₁ s₂` sends the pairs other than `(s₁, s₂)` to the strata
below `Stratum.prod h s₁ s₂` other than the product itself. Those pairs are the lower set
`∂S₁ × S₂ ∪ S₁ × ∂S₂` of pairs whose first or second entry lies strictly below `s₁` or `s₂`. -/
theorem preimage_iicProdOrderIso_Iio (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) :
    iicProdOrderIso h s₁ s₂ ⁻¹' Set.Iio ⟨strataProdMk h s₁ s₂, Set.self_mem_Iic⟩ =
      ↑(LowerSet.Iio (⟨s₁, Set.self_mem_Iic⟩ : Set.Iic s₁) ×ˢ (⊤ : LowerSet (Set.Iic s₂)) ⊔
        (⊤ : LowerSet (Set.Iic s₁)) ×ˢ LowerSet.Iio (⟨s₂, Set.self_mem_Iic⟩ : Set.Iic s₂)) := by
  rw [(Set.Iic.eq_top_iff (x := ⟨s₁, Set.self_mem_Iic⟩)).2 rfl,
    (Set.Iic.eq_top_iff (x := ⟨s₂, Set.self_mem_Iic⟩)).2 rfl,
    (Set.Iic.eq_top_iff (x := ⟨strataProdMk h s₁ s₂, Set.self_mem_Iic⟩)).2 rfl,
    OrderIso.preimage_Iio, ← iicProdOrderIso_top h s₁ s₂, OrderIso.symm_apply_apply,
    Set.Iio_prod_eq]
  simp only [LowerSet.coe_sup, LowerSet.coe_prod, LowerSet.coe_Iio, LowerSet.coe_top,
    Prod.fst_top, Prod.snd_top, Set.Iic_top]

end iicOrderIso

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

/-! ### Two products on three adjacent entries

On a list `pre ++ t₁ :: t₂ :: t₃ :: post`, the product map on `t₁, t₂` followed by the one on the
result and `t₃` is the product map on `t₂, t₃` followed by the one on `t₁` and the result, up to
`eqToHom`s. By `listProdMap_cons` the proof reduces to an empty prefix, where this is the field
`FlowModule.prod_assoc` together with the coherence of the associator (`monoidal`). -/

/-- Two product maps on three adjacent entries `t₁, t₂, t₃` of a list of triples, first on
`t₁, t₂` and then on the result and `t₃`, compose to the same map as first on `t₂, t₃` and then
on `t₁` and the result: the identity `FlowModule.prod_assoc` along a list. -/
lemma listProdMap_assoc (pre post : List (Triple P))
    {t t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃)
    (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) :
    W.listProdMap pre (t₃ :: post) h₁₂ ≫ W.listProdMap pre post h =
      eqToHom (by simp) ≫ W.listProdMap (pre ++ [t₁]) post h₂₃ ≫ eqToHom (by simp) ≫
        W.listProdMap pre post h' := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listProdMap_nil, List.cons_append, listProdMap_cons,
      eqToHom_refl, Category.id_comp]
    calc _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
          ((W.prod h₁₂ ▷ W.obj t₃) ≫ W.prod h) ▷ listTensor W.obj post := by monoidal
      _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).hom ≫ (W.obj t₁ ◁ W.prod h₂₃) ≫ W.prod h') ▷ listTensor W.obj post := by
        rw [W.prod_assoc]
      _ = _ := by monoidal
  | cons a pre ih =>
    simp only [List.cons_append, listProdMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-! ### A face map on a factor of a product map -/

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

/-! ### One-step maps on a concatenation of lists

On a concatenation of two lists of triples, a product map or a face map on entries of the first
list is that map on the first list tensored with the identity of the second, and one on entries of
the second list is the identity of the first tensored with that map, through Tau Ceti's
`listTensorAppendIso`. -/

/-- A product map on two adjacent entries of a list of triples `l₁`, tensored on the right with
the identity of the product along a list `l`, is the product map on those entries of `l₁ ++ l`,
through `listTensorAppendIso`. -/
@[reassoc]
lemma listTensorAppendIso_hom_listProdMap_whiskerRight (pre post l : List (Triple P))
    {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    (listTensorAppendIso W.obj (pre ++ t₁ :: t₂ :: post) l).hom ≫
        (W.listProdMap pre post h ▷ listTensor W.obj l) =
      eqToHom (by simp) ≫ W.listProdMap pre (post ++ l) h ≫ eqToHom (by simp) ≫
        (listTensorAppendIso W.obj (pre ++ t :: post) l).hom := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listTensorAppendIso_cons, listProdMap_nil, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [← whisker_exchange_assoc]
    monoidal
  | cons a pre ih =>
    simp only [List.cons_append, listProdMap_cons, listTensorAppendIso_cons, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc, ih]
    simp [whiskerLeft_eqToHom]

/-- A face map on one entry of a list of triples `l₁`, tensored on the right with the identity of
the product along a list `l`, is the face map on that entry of `l₁ ++ l`, through
`listTensorAppendIso`. -/
@[reassoc]
lemma listTensorAppendIso_hom_listFaceMap_whiskerRight (pre post l : List (Triple P))
    {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    (listTensorAppendIso W.obj (pre ++ t' :: post) l).hom ≫
        (W.listFaceMap pre post h ▷ listTensor W.obj l) =
      eqToHom (by simp) ≫ W.listFaceMap pre (post ++ l) h ≫ eqToHom (by simp) ≫
        (listTensorAppendIso W.obj (pre ++ t :: post) l).hom := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listTensorAppendIso_cons, listFaceMap_nil, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left]
  | cons a pre ih =>
    simp only [List.cons_append, listFaceMap_cons, listTensorAppendIso_cons, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc, ih]
    simp [whiskerLeft_eqToHom]

/-- A product map on two adjacent entries of a list of triples `l₂`, tensored on the left with
the identity of the product along a list `l`, is the product map on those entries of `l ++ l₂`,
through `listTensorAppendIso`. -/
@[reassoc]
lemma listTensorAppendIso_hom_whiskerLeft_listProdMap (l pre post : List (Triple P))
    {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    (listTensorAppendIso W.obj l (pre ++ t₁ :: t₂ :: post)).hom ≫
        (listTensor W.obj l ◁ W.listProdMap pre post h) =
      eqToHom (by simp) ≫ W.listProdMap (l ++ pre) post h ≫ eqToHom (by simp) ≫
        (listTensorAppendIso W.obj l (pre ++ t :: post)).hom := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, listProdMap_cons, listTensorAppendIso_cons, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, listTensor_cons]
    rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, ih]
    simp [whiskerLeft_eqToHom]

/-- A face map on one entry of a list of triples `l₂`, tensored on the left with the identity of
the product along a list `l`, is the face map on that entry of `l ++ l₂`, through
`listTensorAppendIso`. -/
@[reassoc]
lemma listTensorAppendIso_hom_whiskerLeft_listFaceMap (l pre post : List (Triple P))
    {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    (listTensorAppendIso W.obj l (pre ++ t' :: post)).hom ≫
        (listTensor W.obj l ◁ W.listFaceMap pre post h) =
      eqToHom (by simp) ≫ W.listFaceMap (l ++ pre) post h ≫ eqToHom (by simp) ≫
        (listTensorAppendIso W.obj l (pre ++ t :: post)).hom := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, listFaceMap_cons, listTensorAppendIso_cons, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, listTensor_cons]
    rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, ih]
    simp [whiskerLeft_eqToHom]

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

/-- The objects of a flow module along two strata, possibly of different triples, with the same
factors are equal. -/
lemma totalObj_eq_of_factors_eq {t t' : Triple P} {s : Stratum t} {s' : Stratum t'}
    (h : s.factors = s'.factors) : W.totalObj s = W.totalObj s' := by
  rw [totalObj_def, totalObj_def, h]

/-- The object of a flow module along the face `s.face h` of a stratum `s` is the object along
`s`: the two strata have the same factors. -/
lemma totalObj_face {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (s : Stratum t') :
    W.totalObj (s.face h) = W.totalObj s :=
  W.totalObj_eq_of_factors_eq (Stratum.factors_face h s)

/-- The object of a flow module along a stratum `s` with the single factor `u` is `W.obj u`: the
identification of the objects along `s` and along the top stratum of `u`, which have the same
factors, followed by `FlowModule.totalObjTopIso`. -/
def totalObjIsoOfFactorsEqSingleton {t u : Triple P} {s : Stratum t} (e : s.factors = [u]) :
    W.totalObj s ≅ W.obj u :=
  eqToIso (W.totalObj_eq_of_factors_eq (e.trans Stratum.factors_top.symm)) ≪≫ W.totalObjTopIso u

lemma totalObjIsoOfFactorsEqSingleton_def {t u : Triple P} {s : Stratum t}
    (e : s.factors = [u]) :
    W.totalObjIsoOfFactorsEqSingleton e =
      eqToIso (W.totalObj_eq_of_factors_eq (e.trans Stratum.factors_top.symm)) ≪≫
        W.totalObjTopIso u :=
  (rfl)

@[simp]
lemma totalObjIsoOfFactorsEqSingleton_hom {t u : Triple P} {s : Stratum t}
    (e : s.factors = [u]) :
    (W.totalObjIsoOfFactorsEqSingleton e).hom =
      eqToHom (W.totalObj_eq_of_factors_eq (e.trans Stratum.factors_top.symm)) ≫
        (W.totalObjTopIso u).hom :=
  (rfl)

@[simp]
lemma totalObjIsoOfFactorsEqSingleton_inv {t u : Triple P} {s : Stratum t}
    (e : s.factors = [u]) :
    (W.totalObjIsoOfFactorsEqSingleton e).inv =
      (W.totalObjTopIso u).inv ≫
        eqToHom (W.totalObj_eq_of_factors_eq (e.trans Stratum.factors_top.symm)).symm :=
  (rfl)

/-- The object of a flow module along the product of the top strata of the sources of a product
map `h : t.IsProd t₁ t₂` is `W.obj t₁ ⊗ (W.obj t₂ ⊗ 𝟙_ C)`: that stratum has the factors `t₁`
and `t₂`. -/
lemma totalObj_prod_top {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    W.totalObj (Stratum.prod h (Stratum.top t₁) (Stratum.top t₂)) =
      W.obj t₁ ⊗ (W.obj t₂ ⊗ 𝟙_ C) := by
  rw [totalObj_def, Stratum.factors_prod, Stratum.factors_top, Stratum.factors_top]
  rfl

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

/-- The map along the merge of the factors `i - 1` and `i` of `s` is the product map of lists
`listProdMap pre post h` through any split `pre ++ u₁ :: u₂ :: post` of the factors of `s` with
`i - 1` entries before the two merged ones, where the merged stratum has the factors
`pre ++ u :: post`. -/
lemma mergeMap_eq_listProdMap (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)
    {pre post : List (Triple P)} {u u₁ u₂ : Triple P} (h : u.IsProd u₁ u₂)
    (hpre : pre.length = i - 1) (hs : s.factors = pre ++ u₁ :: u₂ :: post)
    (hs' : (s.merge i h₀ h₁).factors = pre ++ u :: post) :
    W.mergeMap s i h₀ h₁ =
      eqToHom ((W.totalObj_def s).trans (congrArg (listTensor W.obj) hs)) ≫
        W.listProdMap pre post h ≫
        eqToHom ((congrArg (listTensor W.obj) hs'.symm).trans (W.totalObj_def _).symm) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := s.eq_take_factors_of_factors_eq_append i h₀ h₁ hs hpre
  obtain rfl : u = (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) := by
    simpa using hs'.symm.trans (s.factors_merge i h₀ h₁)
  rw [mergeMap_def]

/-- The map along the addition of a vertex `v` to `s` is the face map of lists
`listFaceMap pre post h` through any split `pre ++ u' :: post` of the factors of `s` with
`s.addVertexIndex hv` entries before the factor that receives `v`, where `s.addVertex hv` has
the factors `pre ++ u :: post` and `k` is the position of `v` in that factor. -/
lemma addVertexMap_eq_listFaceMap (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
    {pre post : List (Triple P)} {u u' : Triple P} {k : ℕ} (h : u.IsFace k u')
    (hpre : pre.length = s.addVertexIndex hv)
    (hk : k = s.indexAbove hv - s.a (s.addVertexIndex hv).castSucc)
    (hs : s.factors = pre ++ u' :: post) (hs' : (s.addVertex hv).factors = pre ++ u :: post) :
    W.addVertexMap s hv =
      eqToHom ((W.totalObj_def s).trans (congrArg (listTensor W.obj) hs)) ≫
        W.listFaceMap pre post h ≫
        eqToHom ((congrArg (listTensor W.obj) hs'.symm).trans (W.totalObj_def _).symm) := by
  subst hk
  obtain ⟨rfl, rfl, rfl⟩ := s.eq_take_factors_of_factors_eq_append_cons hs hpre
  obtain ⟨-, rfl, -⟩ := (s.addVertex hv).eq_take_factors_of_factors_eq_append_cons
    (c := s.addVertexIndex hv) hs' hpre
  rw [addVertexMap_def]

open Stratum in
/-- For a face map `h : t.IsFace k t'`, the product map of `W` that merges the factors `i - 1`
and `i` of the face `s.face h` is the one that merges them in `s`, after the identifications of
the objects along `s.face h` and its merge with those along `s` and `s.merge i h₀ h₁`. -/
theorem mergeMap_face {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (s : Stratum t') (i : ℕ)
    (h₀ : 0 < i) (h₁ : i < s.m) :
    W.mergeMap (s.face h) i h₀ (by rwa [m_face]) =
      eqToHom (W.totalObj_face h s) ≫ W.mergeMap s i h₀ h₁ ≫
        eqToHom ((congrArg W.totalObj (merge_face h s i h₀ h₁)).trans
          (W.totalObj_face h _)).symm := by
  rw [W.mergeMap_eq_listProdMap _ i h₀ _ (s.isProd_factor_merge i h₀ h₁)
      (by simp only [List.length_take, length_factors]; omega)
      ((factors_face h s).trans (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm)
      (by rw [merge_face h s i h₀ h₁, factors_face, s.factors_merge]),
    mergeMap_def]
  simp

open Stratum in
/-- For a face map `h : t.IsFace k t'` and a vertex `w` that a stratum `s` of `t'` does not keep,
the face map of `W` that adds `h.emb w` to `s.face h` is the one that adds `w` to `s`, after the
identifications of the objects along `s.face h` and `(s.face h).addVertex _` with those along `s`
and `s.addVertex hw`. -/
theorem addVertexMap_face {t' : Triple P} {k : ℕ} (h : t.IsFace k t') {s : Stratum t'}
    {w : Fin (t'.n + 1)} (hw : w ∉ s.vertices) :
    W.addVertexMap (s.face h) (emb_notMem_vertices_face hw) =
      eqToHom (W.totalObj_face h s) ≫ W.addVertexMap s hw ≫
        eqToHom ((congrArg W.totalObj (addVertex_face hw)).trans
          (W.totalObj_face h _)).symm := by
  rw [W.addVertexMap_eq_listFaceMap _ _ (s.isFace_factor_addVertex hw)
      (by simp [addVertexIndex_face hw])
      (by simp [val_indexAbove_face hw, val_a_face, addVertexIndex_face hw])
      ((factors_face h s).trans (s.take_append_factor_cons_drop _).symm)
      (by rw [addVertex_face, factors_face, s.factors_addVertex]),
    addVertexMap_def]
  simp

/-! ### Two added vertices commute -/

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
  rw [hc₂, hI₂, ha₂, ← s.factor_addVertex_comm hv hw hw' hv'] at h₃
  have h₄ := s.isFace_factor_addVertex hw
  rw [hc, show (s.indexAbove hw : ℕ) - s.a (s.addVertexIndex hv).castSucc =
    s.indexAbove hw + 1 - s.a (s.addVertexIndex hv).castSucc - 1 by omega] at h₄
  have hs := (s.take_append_factor_cons_drop (s.addVertexIndex hv)).symm
  set pre := s.factors.take (s.addVertexIndex hv)
  set post := s.factors.drop (s.addVertexIndex hv + 1)
  rw [W.addVertexMap_eq_listFaceMap s hv h₂ (by simp [pre]) rfl hs (s.factors_addVertex hv),
    W.addVertexMap_eq_listFaceMap (s.addVertex hv) hw' h₁ (pre := pre) (post := post)
      (by simp [pre, hc₁]) (by rw [hc₁, hI₁, ha₁]) (s.factors_addVertex hv)
      (by rw [Stratum.factors_addVertex, hc₁, Stratum.take_factors_addVertex,
        Stratum.drop_factors_addVertex]),
    W.addVertexMap_eq_listFaceMap s hw h₄ (pre := pre) (post := post) (by simp [pre, hc])
      (by rw [hc]; omega) hs (by simp only [Stratum.factors_addVertex, pre, post, hc]),
    W.addVertexMap_eq_listFaceMap (s.addVertex hw) hv' h₃ (pre := pre) (post := post)
      (by simp [pre, hc₂]) (by rw [hc₂, hI₂, ha₂]) (by rw [Stratum.factors_addVertex, hc])
      (by rw [Stratum.factors_addVertex, hc₂, ← s.factor_addVertex_comm hv hw hw' hv',
        s.take_factors_addVertex_of_le hw (by rw [hc]),
        s.drop_factors_addVertex_of_lt hw (by rw [hc]; omega)])]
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
  have hcd' : (c : ℕ) < d := hcd
  have hd₁ : (s.addVertex hv).addVertexIndex hw' = d := s.addVertexIndex_addVertex hv hw hw'
  have hc₂ : (s.addVertex hw).addVertexIndex hv' = c := s.addVertexIndex_addVertex hw hv hv'
  -- the face positions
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
  -- the factors that the maps act on
  have f₁ : (s.addVertex hv).factor d = s.factor d := s.factor_addVertex_of_gt hv hcd
  have f₂ : (s.addVertex hw).factor c = s.factor c := s.factor_addVertex_of_lt hw hcd
  -- the factors of the four strata, split at `c` and `d`
  set mid := (s.factors.drop (c + 1)).take (d - (c + 1))
  have hL := (s.take_append_factor_cons_append_factor_cons_drop hcd).symm
  have H₁ := ((s.addVertex hv).take_append_factor_cons_append_factor_cons_drop hcd).symm
  rw [s.take_factors_addVertex_of_le hv le_rfl, s.drop_factors_addVertex_of_lt hv (by omega),
    s.drop_factors_addVertex_of_lt hv (by omega), f₁] at H₁
  have H₂ := ((s.addVertex hw).take_append_factor_cons_append_factor_cons_drop hcd).symm
  rw [s.take_factors_addVertex_of_le hw hcd'.le, List.take_drop,
    s.take_factors_addVertex_of_le hw (by omega), ← List.take_drop,
    s.drop_factors_addVertex_of_lt hw (by omega), f₂] at H₂
  have H₁₂ := s.factors_addVertex_addVertex_of_lt hv hw hw' hv' hcd
  have H₂₁ := (congrArg Stratum.factors (s.addVertex_comm hv hw hw' hv')).symm.trans H₁₂
  -- the four maps as face maps of lists
  have h := s.isFace_factor_addVertex hv
  have h' := s.isFace_factor_addVertex hw
  rw [W.addVertexMap_eq_listFaceMap s hv h (by simp [hc]) rfl hL H₁,
    W.addVertexMap_eq_listFaceMap (s.addVertex hv) hw' h'
      (pre := s.factors.take c ++ (s.addVertex hv).factor c :: mid)
      (post := s.factors.drop (d + 1)) (by simp [mid, hd₁]; omega)
      (by rw [hd₁, ← hd]; omega) (H₁.trans (by simp [c, d, mid]))
      (H₁₂.trans (by simp [c, d, mid])),
    W.addVertexMap_eq_listFaceMap s hw h' (pre := s.factors.take c ++ s.factor c :: mid)
      (post := s.factors.drop (d + 1))
      (by simp [mid]; omega) rfl (hL.trans (by simp [c, d, mid]))
      (H₂.trans (by simp [c, d, mid])),
    W.addVertexMap_eq_listFaceMap (s.addVertex hw) hv' h (by simp [hc₂])
      (by rw [hc₂, ← hc]; omega) H₂ H₂₁]
  have key := W.listFaceMap_comp_listFaceMap (s.factors.take c) mid (s.factors.drop (d + 1)) h h'
  rw [← Category.assoc, ← Category.assoc, comp_eqToHom_iff] at key
  simp only [Category.assoc] at key
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [reassoc_of% key]
  simp [c, d, mid]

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

/-! ### Two merges commute

For `0 < i < i' < s.m`, the merges at `i` and at `i'` commute as maps, along the equality
`Stratum.merge_merge` of the strata they lead to. Each proof below writes the factors of `s`
around the merged factors, takes from `Stratum.exists_isProd_factors_merge_eq_append` the factors
of the strata on the way, rewrites the four maps by `mergeMap_eq_listProdMap`, and concludes by
a lemma on lists: `listProdMap_comp_listProdMap` when the two merged pairs are disjoint, and
`listProdMap_assoc` when they share a factor. -/

/-- The square of `mergeMap_comp_mergeMap` where the two merges join disjoint pairs of factors:
the interchange law `listProdMap_comp_listProdMap`. -/
private lemma mergeMap_comp_mergeMap_of_add_one_lt (s : Stratum t) {i i' : ℕ} (h₀ : 0 < i)
    (hii' : i < i') (h₁ : i' < s.m) (hlt : i + 1 < i') :
    W.mergeMap s i h₀ (hii'.trans h₁) ≫
        W.mergeMap (s.merge i h₀ (hii'.trans h₁)) (i' - 1) (by omega) (by simp; omega) ≫
        eqToHom (congrArg W.totalObj (s.merge_merge h₀ hii' h₁)) =
      W.mergeMap s i' (by omega) h₁ ≫
        W.mergeMap (s.merge i' (by omega) h₁) i h₀ (by simp; omega) := by
  have hi : i < s.m := hii'.trans h₁
  -- The factors of `s` are `A`, the pair merged at `i`, `Mid`, the pair merged at `i'`, and `B`.
  set A := s.factors.take (i - 1)
  have hA : A.length = i - 1 := by simp [A]; omega
  set B := s.factors.drop (i' + 1)
  set Mid := (s.factors.take (i' - 1)).drop (i + 1)
  have hMid : Mid.length = i' - 1 - (i + 1) := by simp [Mid]; omega
  have hd : s.factors.drop (i + 1) =
      Mid ++ s.factor ⟨i' - 1, by omega⟩ :: s.factor ⟨i', h₁⟩ :: B := by
    conv_lhs => rw [(s.take_append_factor_cons_factor_cons_drop i' (by omega) h₁).symm]
    rw [List.drop_append_of_le_length (by simp; omega)]
  have hs : s.factors = A ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, hi⟩ ::
      (Mid ++ s.factor ⟨i' - 1, by omega⟩ :: s.factor ⟨i', h₁⟩ :: B) :=
    (s.take_append_factor_cons_factor_cons_drop i h₀ hi).symm.trans (by rw [hd])
  have hs' : s.factors = (A ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, hi⟩ :: Mid) ++
      s.factor ⟨i' - 1, by omega⟩ :: s.factor ⟨i', h₁⟩ :: B := by
    simpa using hs
  have hl' : (A ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, hi⟩ :: Mid).length = i' - 1 := by
    simp [hA, hMid]; omega
  -- The factors of the strata on the way: the first merge replaces a pair by `T`, the second
  -- the other pair by `U`, in either order.
  obtain ⟨T, h, hM⟩ := s.exists_isProd_factors_merge_eq_append i h₀ hi hs hA
  have hM' : (s.merge i h₀ hi).factors =
      (A ++ T :: Mid) ++ s.factor ⟨i' - 1, by omega⟩ :: s.factor ⟨i', h₁⟩ :: B := hM.trans (by simp)
  have hl : (A ++ T :: Mid).length = i' - 1 - 1 := by simp [hA, hMid]; omega
  obtain ⟨U, h', hX⟩ := (s.merge i h₀ hi).exists_isProd_factors_merge_eq_append (i' - 1)
    (by omega) (by simp; omega) hM' hl
  obtain ⟨U', -, hN⟩ := s.exists_isProd_factors_merge_eq_append i' (by omega) h₁ hs' hl'
  have hN' : (s.merge i' (by omega) h₁).factors =
      A ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, hi⟩ :: (Mid ++ U' :: B) := hN.trans (by simp)
  obtain ⟨T', -, hY₀⟩ := (s.merge i' (by omega) h₁).exists_isProd_factors_merge_eq_append i h₀
    (by simp; omega) hN' hA
  have hY : ((s.merge i' (by omega) h₁).merge i h₀ (by simp; omega)).factors =
      A ++ T :: (Mid ++ U :: B) := by
    rw [← congrArg Stratum.factors (s.merge_merge h₀ hii' h₁), hX]; simp
  obtain ⟨-, rfl⟩ : T' = T ∧ U' = U := by simpa using hY₀.symm.trans hY
  -- Both composites are product maps on the two disjoint pairs, which commute.
  rw [W.mergeMap_eq_listProdMap s i h₀ hi h hA hs hM,
    W.mergeMap_eq_listProdMap _ (i' - 1) _ _ h' hl hM' hX,
    W.mergeMap_eq_listProdMap s i' (by omega) h₁ h' hl' hs' hN,
    W.mergeMap_eq_listProdMap _ i h₀ _ h hA hN' hY]
  have key := W.listProdMap_comp_listProdMap A Mid B h h' =≫
    eqToHom ((congrArg (listTensor W.obj) hY.symm).trans (W.totalObj_def _).symm)
  simp only [Category.assoc, eqToHom_trans] at key
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [key]
  simp

/-- The square of `mergeMap_comp_mergeMap` where `i' = i + 1`, so that the two merges join the
three factors `i - 1`, `i` and `i + 1`: the identity `FlowModule.prod_assoc`, through
`listProdMap_assoc`. -/
private lemma mergeMap_comp_mergeMap_of_eq_add_one (s : Stratum t) {i i' : ℕ} (h₀ : 0 < i)
    (hii' : i < i') (h₁ : i' < s.m) (hi' : i' = i + 1) :
    W.mergeMap s i h₀ (hii'.trans h₁) ≫
        W.mergeMap (s.merge i h₀ (hii'.trans h₁)) (i' - 1) (by omega) (by simp; omega) ≫
        eqToHom (congrArg W.totalObj (s.merge_merge h₀ hii' h₁)) =
      W.mergeMap s i' (by omega) h₁ ≫
        W.mergeMap (s.merge i' (by omega) h₁) i h₀ (by simp; omega) := by
  subst hi'
  have hi : i < s.m := hii'.trans h₁
  -- The factors of `s` are `A`, the three factors `i - 1`, `i`, `i + 1`, and `B`.
  set A := s.factors.take (i - 1)
  have hA : A.length = i - 1 := by simp [A]; omega
  set B := s.factors.drop (i + 2)
  have hd : s.factors.drop (i + 1) = s.factor ⟨i + 1, h₁⟩ :: B := by
    rw [List.drop_eq_getElem_cons (by simp; omega), Stratum.getElem_factors]
  have hs : s.factors = A ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, hi⟩ ::
      s.factor ⟨i + 1, h₁⟩ :: B :=
    (s.take_append_factor_cons_factor_cons_drop i h₀ hi).symm.trans (by rw [hd])
  have hs' : s.factors = (A ++ [s.factor ⟨i - 1, by omega⟩]) ++
      s.factor ⟨i, hi⟩ :: s.factor ⟨i + 1, h₁⟩ :: B := by simpa using hs
  have hl : A.length = i + 1 - 1 - 1 := by omega
  have hl' : (A ++ [s.factor ⟨i - 1, by omega⟩]).length = i + 1 - 1 := by simp [hA]; omega
  -- The factors of the strata on the way: merging at `i` gives `T₁₂`, then `T`; merging at
  -- `i + 1` gives `T₂₃`, then `T'`.
  obtain ⟨T₁₂, h₁₂, hM⟩ := s.exists_isProd_factors_merge_eq_append i h₀ hi hs hA
  obtain ⟨T, h, hX⟩ := (s.merge i h₀ hi).exists_isProd_factors_merge_eq_append (i + 1 - 1)
    (by omega) (by simp; omega) hM hl
  obtain ⟨T₂₃, h₂₃, hN⟩ := s.exists_isProd_factors_merge_eq_append (i + 1) (by omega) h₁ hs' hl'
  have hN' : (s.merge (i + 1) (by omega) h₁).factors =
      A ++ s.factor ⟨i - 1, by omega⟩ :: T₂₃ :: B := hN.trans (by simp)
  obtain ⟨T', h', hY₀⟩ := (s.merge (i + 1) (by omega) h₁).exists_isProd_factors_merge_eq_append
    i h₀ (by simp; omega) hN' hA
  have hY : ((s.merge (i + 1) (by omega) h₁).merge i h₀ (by simp; omega)).factors =
      A ++ T :: B := (congrArg Stratum.factors (s.merge_merge h₀ hii' h₁)).symm.trans hX
  obtain rfl : T' = T := by simpa using hY₀.symm.trans hY
  -- Both composites are product maps on the three factors, which agree by `prod_assoc`.
  rw [W.mergeMap_eq_listProdMap s i h₀ hi h₁₂ hA hs hM,
    W.mergeMap_eq_listProdMap _ (i + 1 - 1) _ _ h hl hM hX,
    W.mergeMap_eq_listProdMap s (i + 1) (by omega) h₁ h₂₃ hl' hs' hN,
    W.mergeMap_eq_listProdMap _ i h₀ _ h' hA hN' hY]
  have key := W.listProdMap_assoc A B h₁₂ h h₂₃ h' =≫
    eqToHom ((congrArg (listTensor W.obj) hY.symm).trans (W.totalObj_def _).symm)
  simp only [Category.assoc] at key
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [key]
  simp

/-- Two merges of a stratum commute as maps: for `0 < i < i' < s.m`, the map along the merge at
`i` followed by the one along the merge at `i' - 1` is the map along the merge at `i'` followed
by the one along the merge at `i`, up to the equality `Stratum.merge_merge` of the two merged
strata. -/
theorem mergeMap_comp_mergeMap (s : Stratum t) {i i' : ℕ} (h₀ : 0 < i) (hii' : i < i')
    (h₁ : i' < s.m) :
    W.mergeMap s i h₀ (hii'.trans h₁) ≫
        W.mergeMap (s.merge i h₀ (hii'.trans h₁)) (i' - 1) (by omega) (by simp; omega) ≫
        eqToHom (congrArg W.totalObj (s.merge_merge h₀ hii' h₁)) =
      W.mergeMap s i' (by omega) h₁ ≫
        W.mergeMap (s.merge i' (by omega) h₁) i h₀ (by simp; omega) := by
  rcases Nat.lt_or_ge (i + 1) i' with hlt | hle
  exacts [W.mergeMap_comp_mergeMap_of_add_one_lt s h₀ hii' h₁ hlt,
    W.mergeMap_comp_mergeMap_of_eq_add_one s h₀ hii' h₁ (by omega)]

/-! ### Maps along chains of steps -/

open Stratum

/-- The composite of the one-step maps `mergeMap` and `addVertexMap` along a chain of strata. -/
def chainMap : {s s' : Stratum t} → Chain s s' → (W.totalObj s ⟶ W.totalObj s')
  | _, _, .nil _ => 𝟙 _
  | s, _, .merge i h₀ h₁ c => W.mergeMap s i h₀ h₁ ≫ chainMap c
  | s, _, .addVertex hv c => W.addVertexMap s hv ≫ chainMap c

lemma chainMap_nil (s : Stratum t) : W.chainMap (.nil s) = 𝟙 _ := (rfl)

@[simp]
lemma chainMap_merge {s s' : Stratum t} (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)
    (c : Chain (s.merge i h₀ h₁) s') :
    W.chainMap (.merge i h₀ h₁ c) = W.mergeMap s i h₀ h₁ ≫ W.chainMap c := (rfl)

@[simp]
lemma chainMap_addVertex {s s' : Stratum t} {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
    (c : Chain (s.addVertex hv) s') :
    W.chainMap (.addVertex hv c) = W.addVertexMap s hv ≫ W.chainMap c := (rfl)

/-- The map along a chain from a stratum to itself is the identity, since the chain is empty. -/
@[simp]
lemma chainMap_self {s : Stratum t} (c : Chain s s) : W.chainMap c = 𝟙 _ := by
  rw [c.eq_nil, chainMap_nil]

/-- The map along a concatenation of chains is the composite of the maps along them. -/
@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
lemma chainMap_append {s s' s'' : Stratum t} (c : Chain s s') (c' : Chain s' s'') :
    W.chainMap (c.append c') = W.chainMap c ≫ W.chainMap c' := by
  induction c with
  | nil => simp
  | merge i h₀ h₁ c ih => simp [ih]
  | addVertex hv c ih => simp [ih]

end FlowModule

end SymplecticGeometry

end
