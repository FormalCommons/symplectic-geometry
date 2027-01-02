/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Pullback
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Support
public import SymplecticGeometry.CategoryTheory.Monoidal.Cartesian.CompHaus
public import SymplecticGeometry.CategoryTheory.Monoidal.Cartesian.CompHausLike
public import SymplecticGeometry.Logic.Basic
public import TauCeti.Topology.Stratification.CellLike
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Boundary
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.FlowModule
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalObjProd
import SymplecticGeometry.Topology.Category.CompHausLike.Basic
import SymplecticGeometry.Topology.Stratification.CellLike

/-!
# Flow category diagrams

A flow category diagram over a semisimplicial set `Z` [Pardon2016, §7.1] is a set of generators
over the vertices of `Z` together with a flow module of compact Hausdorff spaces, the flow
spaces, which is stratified by its strata: each flow space `X t` maps to the strata of `X` at `t`,
compatibly with the product and face maps, so that the product of the flow spaces of the factors
of a stratum `s` is identified with the closed subspace `X t ^≤ s`; and two finiteness conditions
hold for the action of the generators.

## Main definitions

* `FlowCategoryDiagram Z`: a flow category diagram over `Z`, with the flow module `X` in
  `CompHaus` (with the cartesian product), its stratification `stratum`, the identification
  of the products of factors with the closed strata (`isClosedEmbedding_totalMap`,
  `range_totalMap`), and the two finiteness conditions `finite_lt_action` and
  `bddBelow_action`.
* `FlowCategoryDiagram.strata D t`: the strata of the flow module of `D` at `t`, ordered as
  strata are.
* `FlowCategoryDiagram.factorLT`, `FlowCategoryDiagram.wellFounded_factorLT`: the order of factors
  `FlowModule.factorLT` of the flow module of `D`, in which `t'` precedes `t` when it is a factor
  of a stratum of `D` at `t` other than the top one, and its well-foundedness, as every triple
  has finitely many strata (`finite_strata`).
* `FlowCategoryDiagram.totalHomeomorph`: the product of the flow spaces of the factors of a
  stratum `s` is homeomorphic to the closed stratum `X t ^≤ s`.
* `FlowCategoryDiagram.faceHomeomorph`, `FlowCategoryDiagram.prodHomeomorph`: a face map restricts
  to a homeomorphism from the closed stratum of `s` onto the closed stratum of `s.face h`, and a
  product map to one from the product of the closed strata of `s₁` and `s₂` onto the closed
  stratum of `Stratum.prod h s₁ s₂`. They carry the stratum of a point through the order
  isomorphisms `FlowModule.iicFaceOrderIso` and `FlowModule.iicProdOrderIso`
  (`restrictPreimage_faceHomeomorph_apply`, `restrictPreimage_prodHomeomorph_apply`). The
  points whose stratum is not the top form the boundary `closedStratumBoundary s` of the closed
  stratum (`mem_closedStratumBoundary`), and the two homeomorphisms carry boundaries onto
  boundaries (`boundary_eq_preimage_faceHomeomorph`, `boundary_prod_eq_preimage_prodHomeomorph`,
  the latter through `preimage_prodHomeomorph_Iio`). For
  strata `s ≤ s'`, the identification of the closed stratum of `s` inside that of `s'` with that
  of `s` is not in this file: it is the general `Homeomorph.Set.restrictPreimageIic` of
  `SymplecticGeometry/Topology/Homeomorph/Subtype/RestrictPreimage.lean`.
* `Triple.translate`, `Stratum.translate`: the triple `(σ, h +ᵥ p, h +ᵥ q)`, and the stratum with
  translated generators, for maps `h +ᵥ ·` of the generators that add `a h` to their action.
  Translating strata is monotone (`Stratum.translate_mono`) and commutes with the strata of
  face and product maps (`Stratum.translate_face`, `Stratum.translate_prod`).
  For an action, translating by `0` and by a sum obeys the laws of an action
  (`Triple.translate_zero`, `Triple.translate_translate`, `Stratum.translate_zero`,
  `Stratum.translate_translate`).
* `FlowCategoryDiagram.EquivariantStructure D H`: the data that make `D` equivariant under a
  free action of an additive group `H` on the generators (`AddAction`, `IsCancelVAdd`): its
  compatibility with the grading and the action through homomorphisms `gr : H →+ ℤ` and
  `a : H →+ ℝ`, together with isomorphisms of flow spaces `X t ≅ X (h +ᵥ t)` that obey the laws
  of an action and commute with the product and face maps and with the stratification.
* `FlowCategoryDiagram.pullback D f`: the pullback of a diagram along a map `f : Y ⟶ Z` of
  semisimplicial sets, with the generators `P.pullback f` and the flow module `X.pullback f`,
  whose flow space at a triple `t` is that of `t.map f` (`FlowCategoryDiagram.pullback_obj`);
  its strata are those of `D` at `t.map f`, through `FlowModule.strataPullbackOrderIso`.
* `FlowCategoryDiagram.pullbackHomeomorph`: the closed stratum of a stratum `s` of the pullback
  is homeomorphic to the closed stratum in `D` of its image, by the map that keeps each point of
  the flow space. It carries boundaries onto boundaries
  (`boundary_eq_preimage_pullbackHomeomorph`) and strata through
  `FlowModule.iicPullbackOrderIso` (`restrictPreimage_pullbackHomeomorph_apply`), and it
  intertwines the face and product homeomorphisms of the pullback with those of `D` along
  `h.map f` (`faceHomeomorph_trans_pullbackHomeomorph`,
  `pullbackHomeomorph_symm_trans_faceHomeomorph`,
  `prodHomeomorph_trans_pullbackHomeomorph`,
  `pullbackHomeomorph_symm_prodCongr_trans_prodHomeomorph`), up to the equalities of strata
  `FlowModule.strataPullbackOrderIso_face` and `FlowModule.strataPullbackOrderIso_strataProdMk`.
* `FlowCategoryDiagram.EquivariantStructure.pullback E f`: an equivariant structure on `D` gives
  one on `D.pullback f`, for the same action on the generators over each vertex.
* `FlowCategoryDiagram.empty Z`: the diagram with no generators, an example of a flow category
  diagram, with an equivariant structure for every group
  (`FlowCategoryDiagram.equivariantStructureEmpty`).

## Implementation notes

The group `H` is written additively and acts on the left, as in
`design/flow-category-diagrams.md`. The flow spaces live in `CompHaus`, so their isomorphisms are
homeomorphisms. The laws of the action on the flow spaces compare spaces of triples that are
equal but not syntactically so (`0 +ᵥ t` and `t`); they are stated with `eqToHom` along any proof
of that equality. The translates of the sources of a product or face map are the sources of the
translated map (`Triple.IsProd.translate`, `Triple.IsFace.translate`), and a stratum translates
to a stratum (`Stratum.translate`), so that the compatibility of the action with the product and
face maps and with the stratification needs no further transport.

For the pullback, the translate of a triple over the pulled-back generators and the image under
`f` commute only up to an equality of triples (`EquivariantStructure.map_translate`); the
isomorphisms of the pulled-back equivariant structure are those of `E` followed by `eqToHom`
along it, and the laws are checked through versions of those of `E` along arbitrary equalities
of triples (`EquivariantStructure.prod_comp_iso_hom_comp_eqToHom` and its neighbours).

The stratification is Tau Ceti's `TauCeti.IsStratification`, whose closed strata `X t ^≤ s` are
closed; as the strata are finite, the sets `X t ^≥ s` are then open
(`FlowCategoryDiagram.isOpen_stratum_preimage_Ici`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

universe w v u

namespace SymplecticGeometry

open SemiSSet

/-! ### Flow category diagrams -/

/-- A flow category diagram over a semisimplicial set `Z` [Pardon2016, Definition 7.2.1]:
generators `P` and a flow module `X` of compact Hausdorff spaces such that

* every triple has finitely many strata of `X` (`finite_strata`);
* every flow space `X t` is stratified by the strata of `X` at `t` (`stratum`,
  `isStratification_stratum`), compatibly with the product and face maps (`stratum_prod`,
  `stratum_face`), and for every stratum `s` the product of the flow spaces of the factors of `s`
  maps homeomorphically onto the closed stratum `X t ^≤ s` (`isClosedEmbedding_totalMap`,
  `range_totalMap`);
* for every simplex `σ`, generator `p` and bound `M`, there are finitely many `q` with `X (σ, p, q)`
  nonempty and `a q < a p + M` (`finite_lt_action`);
* for every simplex `σ`, the differences `a q - a p` over the nonempty `X (σ, p, q)` are bounded
  below (`bddBelow_action`).

Milestone: *Flow category diagram* (`21FF4`, `C7JTZ@1`), the diagrams without symmetries. -/
structure FlowCategoryDiagram (Z : SemiSSet.{u}) where
  /-- The generators. -/
  P : Generators.{v, u} Z
  /-- The flow module of compact Hausdorff spaces, the flow spaces. -/
  X : FlowModule P CompHaus.{w}
  /-- Every triple has finitely many strata. -/
  finite_strata (t : Triple P) : (X.strata (fun K ↦ IsEmpty K) t).Finite
  /-- The stratification of the flow space of a triple by its strata. -/
  stratum (t : Triple P) : X.obj t → X.strata (fun K ↦ IsEmpty K) t
  /-- `stratum t` is a stratification: its closed strata are closed. -/
  isStratification_stratum (t : Triple P) : TauCeti.IsStratification (stratum t)
  /-- The stratum of the image of a product map is the product of the strata. -/
  stratum_prod {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (x : ↑(X.obj t₁ ⊗ X.obj t₂)) :
    (stratum t (X.prod h x)).val =
      Stratum.prod h (stratum t₁ (CartesianMonoidalCategory.fst (X.obj t₁) (X.obj t₂) x)).val
        (stratum t₂ (CartesianMonoidalCategory.snd (X.obj t₁) (X.obj t₂) x)).val
  /-- The stratum of the image of a face map is the face of the stratum. -/
  stratum_face {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (x : X.obj t') :
    (stratum t (X.face h x)).val = (stratum t' x).val.face h
  /-- The product of the flow spaces of the factors of a stratum embeds as a closed subspace. -/
  isClosedEmbedding_totalMap {t : Triple P} (s : X.strata (fun K ↦ IsEmpty K) t) :
    IsClosedEmbedding (X.totalMap s.val)
  /-- The image of the product of the flow spaces of the factors of `s` is the closed stratum
  `X t ^≤ s`. -/
  range_totalMap {t : Triple P} (s : X.strata (fun K ↦ IsEmpty K) t) :
    Set.range (X.totalMap s.val) = stratum t ⁻¹' Set.Iic s
  /-- For a simplex `σ`, a generator `p` and a bound `M`, finitely many `q` have `X (σ, p, q)`
  nonempty and `a q < a p + M`. -/
  finite_lt_action {n : ℕ} (σ : Z.obj (op ⦋n⦌ₛ)) (p : P.P (vertex σ 0)) (M : ℝ) :
    {q : P.P (vertex σ (Fin.last n)) | ∃ lt : n = 0 → P.a p < P.a q,
      Nonempty (X.obj ⟨n, σ, p, q, lt⟩) ∧ P.a q < P.a p + M}.Finite
  /-- For a simplex `σ`, the differences `a q - a p` over the nonempty flow spaces `X (σ, p, q)`
  are bounded below. -/
  bddBelow_action {n : ℕ} (σ : Z.obj (op ⦋n⦌ₛ)) :
    BddBelow {r : ℝ | ∃ (p : P.P (vertex σ 0)) (q : P.P (vertex σ (Fin.last n)))
      (lt : n = 0 → P.a p < P.a q), Nonempty (X.obj ⟨n, σ, p, q, lt⟩) ∧ P.a q - P.a p = r}

namespace FlowCategoryDiagram

variable {Z : SemiSSet.{u}} (D : FlowCategoryDiagram.{w, v, u} Z)

/-- The strata of a flow category diagram at a triple `t`: the strata of `t` whose factors lie
in the support of the flow module, the triples with a nonempty flow space and those built from
them by product and face maps. They are ordered as strata of `t`. -/
noncomputable abbrev strata (t : Triple D.P) : Set (Stratum t) :=
  D.X.strata (fun K ↦ IsEmpty K) t

lemma strata_def (t : Triple D.P) : D.strata t = D.X.strata (fun K ↦ IsEmpty K) t := (rfl)

instance (t : Triple D.P) : Finite (D.strata t) := (D.finite_strata t).to_subtype

/-- The closed strata `X t ^≤ s` are closed. -/
lemma isClosed_stratum_preimage_Iic {t : Triple D.P} (s : D.strata t) :
    IsClosed (D.stratum t ⁻¹' Set.Iic s) :=
  TauCeti.isStratification_iff.1 (D.isStratification_stratum t) s

/-- The open strata `X t ^≥ s` are open. -/
lemma isOpen_stratum_preimage_Ici {t : Triple D.P} (s : D.strata t) :
    IsOpen (D.stratum t ⁻¹' Set.Ici s) :=
  (D.isStratification_stratum t).isOpen_preimage (IsUpperSet.Ici s)

/-- The product of the flow spaces of the factors of a stratum `s` of `t` is homeomorphic,
through the total map of the flow module, to the closed stratum `X t ^≤ s`. -/
noncomputable def totalHomeomorph {t : Triple D.P} (s : D.strata t) :
    D.X.totalObj s.val ≃ₜ (D.stratum t ⁻¹' Set.Iic s) :=
  (D.isClosedEmbedding_totalMap s).toHomeomorph.trans (Homeomorph.setCongr (D.range_totalMap s))

@[simp]
lemma coe_totalHomeomorph_apply {t : Triple D.P} (s : D.strata t) (x : D.X.totalObj s.val) :
    (D.totalHomeomorph s x : D.X.obj t) = D.X.totalMap s.val x := (rfl)

/-! ### Homeomorphisms of closed strata -/

section closedStrata

variable {t t' t₁ t₂ : Triple D.P} {k : ℕ}

variable {D} in
/-- The boundary of the closed stratum `X t ^≤ s`: the points whose stratum is below `s`, that
is, not `s`. -/
def closedStratumBoundary (s : D.strata t) : Set (D.stratum t ⁻¹' Set.Iic s) :=
  (Set.Iic s).restrictPreimage (D.stratum t) ⁻¹' Set.Iio ⟨s, Set.self_mem_Iic⟩

variable {D} in
lemma closedStratumBoundary_def (s : D.strata t) :
    closedStratumBoundary s =
      (Set.Iic s).restrictPreimage (D.stratum t) ⁻¹' Set.Iio ⟨s, Set.self_mem_Iic⟩ :=
  (rfl)

variable {D} in
@[simp]
lemma mem_closedStratumBoundary {s : D.strata t} {x : D.stratum t ⁻¹' Set.Iic s} :
    x ∈ closedStratumBoundary s ↔ D.stratum t x < s := by
  simp [closedStratumBoundary_def, ← Subtype.coe_lt_coe]

/-- For a face map `h : t.IsFace k t'` and a stratum `s` of `D` at `t'`, the face map `D.X.face h`
restricts to a homeomorphism from the closed stratum `X t' ^≤ s` onto the closed stratum
`X t ^≤ s.face h` (`coe_faceHomeomorph_apply`). It is built from the homeomorphisms
`totalHomeomorph` of the two closed strata with the product of the flow spaces of the factors,
which are the same for `s` and its face (`FlowModule.totalObj_face`, `FlowModule.totalMap_face`).
-/
noncomputable def faceHomeomorph (h : t.IsFace k t') (s : D.strata t') :
    (D.stratum t' ⁻¹' Set.Iic s) ≃ₜ
      (D.stratum t ⁻¹' Set.Iic (⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩ :
        D.strata t)) :=
  (D.totalHomeomorph s).symm.trans
    ((CompHausLike.homeoOfIso (eqToIso (D.X.totalObj_face h s.val).symm)).trans
      (D.totalHomeomorph ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩))

/-- `faceHomeomorph h s` is the face map `D.X.face h` on points. -/
@[simp]
lemma coe_faceHomeomorph_apply (h : t.IsFace k t') (s : D.strata t')
    (x : D.stratum t' ⁻¹' Set.Iic s) :
    (D.faceHomeomorph h s x : D.X.obj t) = D.X.face h x := by
  conv_rhs => rw [← (D.totalHomeomorph s).apply_symm_apply x]
  rw [faceHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply, coe_totalHomeomorph_apply,
    coe_totalHomeomorph_apply, FlowModule.totalMap_face, CompHausLike.coe_homeoOfIso,
    eqToIso.hom, ← ConcreteCategory.comp_apply, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ConcreteCategory.comp_apply]

/-- The face map `D.X.face h` sends the image of a point under the inverse of
`faceHomeomorph h s` back to that point. -/
@[simp]
lemma face_coe_faceHomeomorph_symm_apply (h : t.IsFace k t') (s : D.strata t')
    (y : D.stratum t ⁻¹' Set.Iic (⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩ :
      D.strata t)) :
    D.X.face h ((D.faceHomeomorph h s).symm y) = y := by
  rw [← coe_faceHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- `faceHomeomorph h s` sends the stratum of a point, in the strata below `s`, to its image
under the order isomorphism `FlowModule.iicFaceOrderIso h s` (`stratum_face`). -/
lemma restrictPreimage_faceHomeomorph_apply (h : t.IsFace k t') (s : D.strata t')
    (x : D.stratum t' ⁻¹' Set.Iic s) :
    (Set.Iic _).restrictPreimage (D.stratum t) (D.faceHomeomorph h s x) =
      FlowModule.iicFaceOrderIso h s ((Set.Iic s).restrictPreimage (D.stratum t') x) :=
  Subtype.ext <| Subtype.ext <| by
    rw [Set.restrictPreimage_coe, coe_faceHomeomorph_apply, D.stratum_face,
      FlowModule.coe_coe_iicFaceOrderIso_apply, Set.restrictPreimage_coe]

/-- `faceHomeomorph h s` carries the boundary of the closed stratum `X t' ^≤ s`, the points whose
stratum is not `s`, onto the boundary of the closed stratum `X t ^≤ s.face h`, the points whose
stratum is not `s.face h`. -/
theorem boundary_eq_preimage_faceHomeomorph (h : t.IsFace k t') (s : D.strata t') :
    closedStratumBoundary s = D.faceHomeomorph h s ⁻¹'
      closedStratumBoundary ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩ := by
  rw [closedStratumBoundary_def, closedStratumBoundary_def, ← Set.preimage_comp,
    ← FlowModule.preimage_iicFaceOrderIso_Iio h s, ← Set.preimage_comp]
  exact congrArg (· ⁻¹' _) (funext (D.restrictPreimage_faceHomeomorph_apply h s)).symm

/-- For a product map `h : t.IsProd t₁ t₂` and strata `s₁`, `s₂` of `D` at `t₁` and `t₂`, the
product map `D.X.prod h` restricts to a homeomorphism from the product of the closed strata
`X t₁ ^≤ s₁` and `X t₂ ^≤ s₂` onto the closed stratum `X t ^≤ Stratum.prod h s₁ s₂`
(`coe_prodHomeomorph_apply`). It is built from the homeomorphisms `totalHomeomorph` of the closed
strata with the products of the flow spaces of the factors, through
`FlowModule.totalObjProdIso` and `FlowModule.totalMap_prod`. -/
noncomputable def prodHomeomorph (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁) (s₂ : D.strata t₂) :
    (D.stratum t₁ ⁻¹' Set.Iic s₁) × (D.stratum t₂ ⁻¹' Set.Iic s₂) ≃ₜ
      (D.stratum t ⁻¹' Set.Iic (FlowModule.strataProdMk h s₁ s₂)) :=
  ((D.totalHomeomorph s₁).symm.prodCongr (D.totalHomeomorph s₂).symm).trans
    ((CompHausLike.tensorObjHomeomorph _ _).symm.trans
      ((CompHausLike.homeoOfIso (D.X.totalObjProdIso h s₁.val s₂.val)).symm.trans
        (D.totalHomeomorph (FlowModule.strataProdMk h s₁ s₂))))

/-- `prodHomeomorph h s₁ s₂` is the product map `D.X.prod h` on points. -/
@[simp]
lemma coe_prodHomeomorph_apply (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁) (s₂ : D.strata t₂)
    (x : (D.stratum t₁ ⁻¹' Set.Iic s₁) × (D.stratum t₂ ⁻¹' Set.Iic s₂)) :
    (D.prodHomeomorph h s₁ s₂ x : D.X.obj t) =
      D.X.prod h (CompHausLike.prodMk x.1.val x.2.val) := by
  rw [prodHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply,
    coe_totalHomeomorph_apply, FlowModule.totalMap_prod, CompHausLike.coe_homeoOfIso_symm,
    ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, ConcreteCategory.comp_apply]
  congr 1
  rw [CompHausLike.tensorHom_apply, CompHausLike.tensorObjHomeomorph_symm_apply,
    CompHausLike.fst_prodMk, CompHausLike.snd_prodMk,
    Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd, ← coe_totalHomeomorph_apply,
    ← coe_totalHomeomorph_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The product map `D.X.prod h` sends the pair of the images of a point under the inverse of
`prodHomeomorph h s₁ s₂` back to that point. -/
@[simp]
lemma prod_coe_prodHomeomorph_symm_apply (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁)
    (s₂ : D.strata t₂) (y : D.stratum t ⁻¹' Set.Iic (FlowModule.strataProdMk h s₁ s₂)) :
    D.X.prod h (CompHausLike.prodMk ((D.prodHomeomorph h s₁ s₂).symm y).1.val
      ((D.prodHomeomorph h s₁ s₂).symm y).2.val) =
      y := by
  rw [← coe_prodHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- `prodHomeomorph h s₁ s₂` sends the pair of strata of a pair of points, in the strata below
`s₁` and `s₂`, to their image under the order isomorphism `FlowModule.iicProdOrderIso h s₁ s₂`,
which is the stratum of the image of the pair (`stratum_prod`). -/
lemma restrictPreimage_prodHomeomorph_apply (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁)
    (s₂ : D.strata t₂) (x : (D.stratum t₁ ⁻¹' Set.Iic s₁) × (D.stratum t₂ ⁻¹' Set.Iic s₂)) :
    (Set.Iic _).restrictPreimage (D.stratum t) (D.prodHomeomorph h s₁ s₂ x) =
      FlowModule.iicProdOrderIso h s₁ s₂
        ((Set.Iic s₁).restrictPreimage (D.stratum t₁) x.1,
          (Set.Iic s₂).restrictPreimage (D.stratum t₂) x.2) :=
  Subtype.ext <| Subtype.ext <| by
    rw [Set.restrictPreimage_coe, coe_prodHomeomorph_apply, D.stratum_prod,
      FlowModule.coe_coe_iicProdOrderIso_apply, Set.restrictPreimage_coe,
      Set.restrictPreimage_coe, CompHausLike.fst_prodMk, CompHausLike.snd_prodMk]

/-- `prodHomeomorph h s₁ s₂` maps the pairs of points of `X t₁ ^≤ s₁` and `X t₂ ^≤ s₂` with the
stratum of the first point other than `s₁` or that of the second other than `s₂` onto the points
of `X t ^≤ Stratum.prod h s₁ s₂` whose stratum is not `Stratum.prod h s₁ s₂`. -/
theorem preimage_prodHomeomorph_Iio (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁)
    (s₂ : D.strata t₂) :
    D.prodHomeomorph h s₁ s₂ ⁻¹' ((Set.Iic _).restrictPreimage (D.stratum t) ⁻¹'
        Set.Iio ⟨FlowModule.strataProdMk h s₁ s₂, Set.self_mem_Iic⟩) =
      Prod.map ((Set.Iic s₁).restrictPreimage (D.stratum t₁))
          ((Set.Iic s₂).restrictPreimage (D.stratum t₂)) ⁻¹'
        ↑(LowerSet.Iio (⟨s₁, Set.self_mem_Iic⟩ : Set.Iic s₁) ×ˢ (⊤ : LowerSet (Set.Iic s₂)) ⊔
          (⊤ : LowerSet (Set.Iic s₁)) ×ˢ LowerSet.Iio (⟨s₂, Set.self_mem_Iic⟩ : Set.Iic s₂)) := by
  rw [← Set.preimage_comp, ← FlowModule.preimage_iicProdOrderIso_Iio h s₁ s₂,
    ← Set.preimage_comp]
  exact congrArg (· ⁻¹' _) (funext (D.restrictPreimage_prodHomeomorph_apply h s₁ s₂))

/-- `prodHomeomorph h s₁ s₂` carries the boundary of the product of the closed strata, the pairs
of which one point is on the boundary, onto the boundary of the closed stratum of the product. -/
theorem boundary_prod_eq_preimage_prodHomeomorph (h : t.IsProd t₁ t₂) (s₁ : D.strata t₁)
    (s₂ : D.strata t₂) :
    closedStratumBoundary s₁ ×ˢ Set.univ ∪ Set.univ ×ˢ closedStratumBoundary s₂ =
      D.prodHomeomorph h s₁ s₂ ⁻¹' closedStratumBoundary (FlowModule.strataProdMk h s₁ s₂) := by
  rw [closedStratumBoundary_def (FlowModule.strataProdMk h s₁ s₂), preimage_prodHomeomorph_Iio]
  ext x
  simp [← Subtype.coe_lt_coe]

end closedStrata

/-! ### The order of factors -/

/-- The order on triples by factors: `t'` precedes `t` when `t'` is a factor of a stratum of `D`
at `t` other than the top stratum. It is the order of factors `FlowModule.factorLT` of the flow
module of `D`, whose lemmas apply to it. -/
abbrev factorLT (t' t : Triple D.P) : Prop :=
  D.X.factorLT (fun K ↦ IsEmpty K) t' t

lemma factorLT_def (t' t : Triple D.P) :
    D.factorLT t' t ↔ D.X.factorLT (fun K ↦ IsEmpty K) t' t := Iff.rfl

/-- The order on triples by factors is well-founded: it is a strict order in which every triple
has finitely many predecessors, as it has finitely many strata. -/
theorem wellFounded_factorLT : WellFounded D.factorLT :=
  D.X.wellFounded_factorLT _ D.finite_strata

end FlowCategoryDiagram

/-! ### Translating triples -/

namespace Generators

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*} [∀ z, VAdd H (P.P z)]

/-- Maps `h +ᵥ ·` of the generators that add `a h` to the action preserve the strict order of
the action. -/
lemma a_vadd_lt_a_vadd {a : H → ℝ} (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p)
    (h : H) {z z' : Z.obj (op ⦋0⦌ₛ)} {p : P.P z} {q : P.P z'} (hpq : P.a p < P.a q) :
    P.a (h +ᵥ p) < P.a (h +ᵥ q) := by
  rw [a_vadd, a_vadd]
  exact add_lt_add_right hpq _

end Generators

namespace Triple

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*}

section VAdd

variable [∀ z, VAdd H (P.P z)]

/-- The translate `(σ, h +ᵥ p, h +ᵥ q)` of a triple `t = (σ, p, q)` by `h`, for maps `h +ᵥ ·` of
the generators over each vertex that add `a h` to the action. -/
@[expose] def translate (a : H → ℝ) (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p)
    (h : H) (t : Triple P) : Triple P where
  n := t.n
  σ := t.σ
  p := h +ᵥ t.p
  q := h +ᵥ t.q
  lt hn := Generators.a_vadd_lt_a_vadd a_vadd h (t.lt hn)

variable (a : H → ℝ) (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (h : H)
  (t : Triple P)

@[simp]
lemma n_translate : (t.translate a a_vadd h).n = t.n := (rfl)

@[simp]
lemma σ_translate : (t.translate a a_vadd h).σ = t.σ := (rfl)

@[simp]
lemma p_translate : (t.translate a a_vadd h).p = h +ᵥ t.p := (rfl)

@[simp]
lemma q_translate : (t.translate a a_vadd h).q = h +ᵥ t.q := (rfl)

/-- Translating commutes with restricting a triple to a face of its simplex. -/
lemma translate_restrict {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1)) {i j : Fin (t.n + 1)}
    (hi : e 0 = i) (hj : e (Fin.last m) = j) (p : P.P (vertex t.σ i)) (q : P.P (vertex t.σ j))
    (hpq : m = 0 → P.a p < P.a q) :
    (t.restrict e hi hj p q hpq).translate a a_vadd h =
      (t.translate a a_vadd h).restrict e hi hj (h +ᵥ p) (h +ᵥ q)
        (fun hm ↦ Generators.a_vadd_lt_a_vadd a_vadd h (hpq hm)) := by
  have hpq' : m = 0 → P.a (h +ᵥ p) < P.a (h +ᵥ q) := fun hm ↦
    Generators.a_vadd_lt_a_vadd a_vadd h (hpq hm)
  refine Triple.ext rfl HEq.rfl ?_ ?_
  · exact (congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
      ((vertex_face _ _ _).trans (congrArg _ hi)) (p_restrict_heq ..)).trans
      (p_restrict_heq _ e hi hj _ _ hpq').symm
  · exact (congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
      ((vertex_face _ _ _).trans (congrArg _ hj)) (q_restrict_heq ..)).trans
      (q_restrict_heq _ e hi hj _ _ hpq').symm

/-- The translates of the sources of a product map are the sources of a product map into the
translate of its target. -/
lemma IsProd.translate {t₁ t₂ : Triple P} (hp : t.IsProd t₁ t₂) :
    (t.translate a a_vadd h).IsProd (t₁.translate a a_vadd h) (t₂.translate a a_vadd h) := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := (isProd_iff ..).1 hp
  exact (isProd_iff ..).2 ⟨k, hk, h +ᵥ q,
    fun hk ↦ Generators.a_vadd_lt_a_vadd a_vadd h (hl hk),
    fun hk ↦ Generators.a_vadd_lt_a_vadd a_vadd h (hr hk),
    translate_restrict .., translate_restrict ..⟩

/-- The translate of the source of a face map is the source of the face map of the
translate. -/
lemma IsFace.translate {t' : Triple P} {k : ℕ} (hf : t.IsFace k t') :
    (t.translate a a_vadd h).IsFace k (t'.translate a a_vadd h) := by
  obtain ⟨h₀, h₁, rfl⟩ := (isFace_iff ..).1 hf
  exact (isFace_iff ..).2 ⟨h₀, h₁, translate_restrict ..⟩

section Emb

variable {t t' t₁ t₂ : Triple P} {k : ℕ}

/-- The face map of the translates takes the same vertices as the face map. -/
@[simp]
lemma IsFace.emb_translate (hf : t.IsFace k t') :
    (hf.translate a a_vadd h).emb = hf.emb := by
  ext i; exact (IsFace.val_emb _ i).trans (IsFace.val_emb hf i).symm

/-- The product map of the translates takes the same vertices for its first source. -/
@[simp]
lemma IsProd.embLeft_translate (hp : t.IsProd t₁ t₂) :
    (hp.translate a a_vadd h).embLeft = hp.embLeft := by
  ext i; exact (IsProd.val_embLeft _ i).trans (IsProd.val_embLeft hp i).symm

/-- The product map of the translates takes the same vertices for its second source. -/
@[simp]
lemma IsProd.embRight_translate (hp : t.IsProd t₁ t₂) :
    (hp.translate a a_vadd h).embRight = hp.embRight := by
  ext i; exact (IsProd.val_embRight _ i).trans (IsProd.val_embRight hp i).symm

end Emb

end VAdd

section AddAction

variable [AddMonoid H] [∀ z, AddAction H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (t : Triple P)

/-- Translating by `0` is the identity on triples. -/
@[simp]
lemma translate_zero : t.translate a a_vadd 0 = t := by
  ext
  · exact n_translate ..
  · exact heq_of_eq (σ_translate ..)
  · exact heq_of_eq ((p_translate ..).trans (zero_vadd _ _))
  · exact heq_of_eq ((q_translate ..).trans (zero_vadd _ _))

/-- Translating by `h₂` and then by `h₁` is translating by `h₁ + h₂`. -/
@[simp]
lemma translate_translate (h₁ h₂ : H) :
    (t.translate a a_vadd h₂).translate a a_vadd h₁ = t.translate a a_vadd (h₁ + h₂) := by
  ext
  · exact n_translate ..
  · exact heq_of_eq (σ_translate ..)
  · exact heq_of_eq ((p_translate ..).trans (add_vadd _ _ _).symm)
  · exact heq_of_eq ((q_translate ..).trans (add_vadd _ _ _).symm)

end AddAction

end Triple

namespace Stratum

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*} [∀ z, VAdd H (P.P z)]
  (a : H → ℝ) (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (h : H) {t : Triple P}

/-- The translate of a stratum of `t` by `h`: the stratum of the translate of `t` with the same
vertices and cut points, and the translates of its generators. -/
@[expose] def translate (s : Stratum t) : Stratum (t.translate a a_vadd h) where
  ℓ := s.ℓ
  j := s.j
  j_zero := s.j_zero
  j_last := s.j_last
  m := s.m
  one_le_m := s.one_le_m
  a := s.a
  a_zero := s.a_zero
  a_last := s.a_last
  p i := h +ᵥ s.p i
  p_zero := congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
    (congrArg (vertex t.σ) ((congrArg s.j s.a_zero).trans s.j_zero)) s.p_zero
  p_last := congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
    (congrArg (vertex t.σ) ((congrArg s.j s.a_last).trans s.j_last)) s.p_last
  lt i hi := Generators.a_vadd_lt_a_vadd a_vadd h (s.lt i hi)

variable (s : Stratum t)

@[simp]
lemma ℓ_translate : (s.translate a a_vadd h).ℓ = s.ℓ := (rfl)

@[simp]
lemma j_translate : (s.translate a a_vadd h).j = s.j := (rfl)

@[simp]
lemma m_translate : (s.translate a a_vadd h).m = s.m := (rfl)

@[simp]
lemma a_translate : (s.translate a a_vadd h).a = s.a := (rfl)

@[simp]
lemma p_translate (i : Fin (s.m + 1)) : (s.translate a a_vadd h).p i = h +ᵥ s.p i := (rfl)

/-- The translate of a stratum keeps its vertices. -/
@[simp]
lemma vertices_translate (s : Stratum t) : (s.translate a a_vadd h).vertices = s.vertices := by
  rw [vertices_def, vertices_def]
  -- `Stratum.translate` keeps `j`, and `vertices` is not exposed
  rfl

/-- The cut pairs of the translate of a stratum are its cut pairs with translated generators. -/
lemma cuts_translate (s : Stratum t) :
    (s.translate a a_vadd h).cuts =
      Sigma.map (β₂ := fun v ↦ P.P (vertex t.σ v)) id (fun _ ↦ (h +ᵥ ·)) '' s.cuts := by
  rw [cuts_def, cuts_def, ← Set.range_comp]
  refine congrArg Set.range (funext fun i ↦ ?_)
  exact (cut_def (s.translate a a_vadd h) i).trans
    (congrArg (Sigma.map id fun _ ↦ (h +ᵥ ·)) (cut_def s i)).symm

/-- Translating strata is monotone. -/
lemma translate_mono {s s' : Stratum t} (hss' : s ≤ s') :
    s.translate a a_vadd h ≤ s'.translate a a_vadd h := by
  rw [le_iff] at hss' ⊢
  rw [vertices_translate, vertices_translate, cuts_translate, cuts_translate]
  exact ⟨hss'.1, Set.image_mono hss'.2⟩

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-- Translating commutes with the stratum given by a face map. -/
lemma translate_face (hf : t.IsFace k t') (s : Stratum t') :
    (s.face hf).translate a a_vadd h = (s.translate a a_vadd h).face (hf.translate a a_vadd h) := by
  refine ext_of_vertices_cuts ?_ ?_
  · rw [vertices_translate, vertices_face, vertices_face, vertices_translate]
    exact congrArg (fun f : Fin (t'.n + 1) ↪o Fin (t.n + 1) ↦ ⇑f '' s.vertices)
      (Triple.IsFace.emb_translate a a_vadd h hf).symm
  · rw [cuts_translate, cuts_face, cuts_face, cuts_translate]
    exact Generators.image_sigma_map_vadd_image_sigma_map_cast h
      (DFunLike.congr_fun (Triple.IsFace.emb_translate a a_vadd h hf).symm) _ _ _

/-- Translating commutes with the stratum given by a product map. -/
lemma translate_prod (hp : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    (prod hp s₁ s₂).translate a a_vadd h =
      prod (hp.translate a a_vadd h) (s₁.translate a a_vadd h) (s₂.translate a a_vadd h) := by
  refine ext_of_vertices_cuts ?_ ?_
  · rw [vertices_translate, vertices_prod, vertices_prod, vertices_translate, vertices_translate]
    exact congrArg₂ (fun (f : Fin (t₁.n + 1) ↪o Fin (t.n + 1)) (g : Fin (t₂.n + 1) ↪o _) ↦
      ⇑f '' s₁.vertices ∪ ⇑g '' s₂.vertices) (Triple.IsProd.embLeft_translate a a_vadd h hp).symm
      (Triple.IsProd.embRight_translate a a_vadd h hp).symm
  · rw [cuts_translate, cuts_prod, cuts_prod, cuts_translate, cuts_translate]
    exact (Set.image_union _ _ _).trans (congrArg₂ (α := Set _) (β := Set _) (· ∪ ·)
      (Generators.image_sigma_map_vadd_image_sigma_map_cast h
        (DFunLike.congr_fun (Triple.IsProd.embLeft_translate a a_vadd h hp).symm) _ _ _)
      (Generators.image_sigma_map_vadd_image_sigma_map_cast h
        (DFunLike.congr_fun (Triple.IsProd.embRight_translate a a_vadd h hp).symm) _ _ _))

end Stratum

namespace Stratum

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*} [AddMonoid H]
  [∀ z, AddAction H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) {t : Triple P}

/-- Translating a stratum by `0` gives the stratum back, over `t.translate a a_vadd 0 = t`. -/
lemma translate_zero (s : Stratum t) : s.translate a a_vadd 0 ≍ s :=
  heq_of_triple_eq (Triple.translate_zero ..) rfl HEq.rfl rfl HEq.rfl
    (heq_of_eq (funext fun _ ↦ zero_vadd ..))

/-- Translating a stratum by `h₂` and then by `h₁` is translating it by `h₁ + h₂`. -/
lemma translate_translate (h₁ h₂ : H) (s : Stratum t) :
    (s.translate a a_vadd h₂).translate a a_vadd h₁ ≍ s.translate a a_vadd (h₁ + h₂) :=
  heq_of_triple_eq (Triple.translate_translate ..) rfl HEq.rfl rfl HEq.rfl
    (heq_of_eq (funext fun _ ↦ (add_vadd ..).symm))

end Stratum

/-! ### Symmetries -/

namespace FlowCategoryDiagram

variable {Z : SemiSSet.{u}}

/-- An equivariant structure on a flow category diagram, for an additive group `H` acting freely
on the generators over each vertex (`AddAction`, `IsCancelVAdd`) [Pardon2016, Definition 7.2.1]:
homomorphisms `gr : H →+ ℤ` and `a : H →+ ℝ` such that `h` adds `gr h` to the grading and `a h`
to the action of every generator, and an action of `H` on the flow spaces by isomorphisms
(homeomorphisms) `X t ≅ X (h +ᵥ t)` such that

* `0` acts as the identity and `h₁ + h₂` as `h₂` followed by `h₁` (`iso_zero`, `iso_add`);
* the isomorphisms commute with the product and face maps (`iso_prod`, `iso_face`);
* they carry the stratification of `X t` to that of `X (h +ᵥ t)`: the stratum of the image of
  `x` is the translate of the stratum of `x` (`stratum_iso`).

Milestone: *Flow category diagram* (`21FF4`, `C7JTZ@1`), the symmetries. -/
structure EquivariantStructure (D : FlowCategoryDiagram.{w, v, u} Z) (H : Type*) [AddGroup H]
    [∀ z, AddAction H (D.P.P z)] [∀ z, IsCancelVAdd H (D.P.P z)] where
  /-- The shift of the grading: `h` adds `gr h` to the grading of every generator. -/
  gr : H →+ ℤ
  /-- The shift of the action: `h` adds `a h` to the action of every generator. -/
  a : H →+ ℝ
  /-- The action of `H` adds `gr h` to the grading. -/
  gr_vadd (z : Z.obj (op ⦋0⦌ₛ)) (h : H) (p : D.P.P z) : D.P.gr (h +ᵥ p) = gr h + D.P.gr p
  /-- The action of `H` adds `a h` to the action. -/
  a_vadd (z : Z.obj (op ⦋0⦌ₛ)) (h : H) (p : D.P.P z) : D.P.a (h +ᵥ p) = a h + D.P.a p
  /-- The isomorphism of flow spaces from a triple to its translate. -/
  iso (h : H) (t : Triple D.P) : D.X.obj t ≅ D.X.obj (t.translate a a_vadd h)
  /-- `0` acts as the identity on the flow spaces. -/
  iso_zero (t : Triple D.P) (e : t.translate a a_vadd 0 = t) :
    (iso 0 t).hom ≫ eqToHom (congrArg D.X.obj e) = 𝟙 _
  /-- `h₁ + h₂` acts as `h₂` followed by `h₁` on the flow spaces. -/
  iso_add (h₁ h₂ : H) (t : Triple D.P)
    (e : (t.translate a a_vadd h₂).translate a a_vadd h₁ = t.translate a a_vadd (h₁ + h₂)) :
    (iso h₂ t).hom ≫ (iso h₁ _).hom ≫ eqToHom (congrArg D.X.obj e) = (iso (h₁ + h₂) t).hom
  /-- The isomorphisms commute with the product maps. -/
  iso_prod (h : H) {t t₁ t₂ : Triple D.P} (hp : t.IsProd t₁ t₂) :
    D.X.prod hp ≫ (iso h t).hom =
      ((iso h t₁).hom ⊗ₘ (iso h t₂).hom) ≫ D.X.prod (hp.translate a a_vadd h)
  /-- The isomorphisms commute with the face maps. -/
  iso_face (h : H) {t t' : Triple D.P} {k : ℕ} (hf : t.IsFace k t') :
    D.X.face hf ≫ (iso h t).hom = (iso h t').hom ≫ D.X.face (hf.translate a a_vadd h)
  /-- The isomorphisms carry the stratification to the stratification: the stratum of the image
  of `x` is the translate of the stratum of `x`. -/
  stratum_iso (h : H) (t : Triple D.P) (x : D.X.obj t) :
    (D.stratum _ ((iso h t).hom x)).val = (D.stratum t x).val.translate a a_vadd h

namespace EquivariantStructure

variable {D : FlowCategoryDiagram.{w, v, u} Z} {H : Type*} [AddGroup H]
  [∀ z, AddAction H (D.P.P z)] [∀ z, IsCancelVAdd H (D.P.P z)] (E : D.EquivariantStructure H)

/-- The translate of a triple by an element of the group. -/
abbrev translate (h : H) (t : Triple D.P) : Triple D.P :=
  t.translate E.a E.a_vadd h

/-- The isomorphism of flow spaces for `0` is the identity, up to the equality `0 +ᵥ t = t`. -/
lemma iso_zero_hom (t : Triple D.P) :
    (E.iso 0 t).hom = eqToHom (congrArg D.X.obj (Triple.translate_zero ..).symm) := by
  rw [← cancel_mono (eqToHom (congrArg D.X.obj (Triple.translate_zero _ E.a_vadd t))),
    E.iso_zero t, eqToHom_trans, eqToHom_refl]
  exact Triple.translate_zero ..

/-- The action of `h₁ + h₂` is that of `h₂` followed by that of `h₁`, up to `eqToHom` along
any equalities of triples. -/
lemma iso_hom_comp_eqToHom_comp_iso_hom (h₁ h₂ : H) (t : Triple D.P) {u v : Triple D.P}
    (e : E.translate h₂ t = u) (e' : E.translate h₁ u = v) (e'' : E.translate (h₁ + h₂) t = v) :
    (E.iso h₂ t).hom ≫ eqToHom (congrArg D.X.obj e) ≫ (E.iso h₁ u).hom ≫
      eqToHom (congrArg D.X.obj e') = (E.iso (h₁ + h₂) t).hom ≫ eqToHom (congrArg D.X.obj e'') := by
  subst e e'
  rw [← E.iso_add h₁ h₂ t e''.symm]
  simp

/-- The isomorphisms commute with the product maps, up to `eqToHom` along any equalities of
the translated triples. -/
lemma prod_comp_iso_hom_comp_eqToHom (h : H) {t t₁ t₂ u u₁ u₂ : Triple D.P}
    (hp : t.IsProd t₁ t₂) (hq : u.IsProd u₁ u₂) (e : E.translate h t = u)
    (e₁ : E.translate h t₁ = u₁) (e₂ : E.translate h t₂ = u₂) :
    D.X.prod hp ≫ (E.iso h t).hom ≫ eqToHom (congrArg D.X.obj e) =
      (((E.iso h t₁).hom ≫ eqToHom (congrArg D.X.obj e₁)) ⊗ₘ
        ((E.iso h t₂).hom ≫ eqToHom (congrArg D.X.obj e₂))) ≫ D.X.prod hq := by
  subst e e₁ e₂
  simpa using E.iso_prod h hp

/-- The isomorphisms commute with the face maps, up to `eqToHom` along any equalities of the
translated triples. -/
lemma face_comp_iso_hom_comp_eqToHom (h : H) {t t₁ u u₁ : Triple D.P} {k : ℕ}
    (hf : t.IsFace k t₁) (hg : u.IsFace k u₁) (e : E.translate h t = u)
    (e₁ : E.translate h t₁ = u₁) :
    D.X.face hf ≫ (E.iso h t).hom ≫ eqToHom (congrArg D.X.obj e) =
      ((E.iso h t₁).hom ≫ eqToHom (congrArg D.X.obj e₁)) ≫ D.X.face hg := by
  subst e e₁
  simpa using E.iso_face h hf

end EquivariantStructure

end FlowCategoryDiagram

/-! ### Pullback along a map of semisimplicial sets -/

namespace FlowCategoryDiagram

variable {Y Z : SemiSSet.{u}} (D : FlowCategoryDiagram.{w, v, u} Z) (f : Y ⟶ Z)

/-- The strata of points of the flow spaces at equal triples that correspond under `eqToHom`
agree, as a heterogeneous equality. -/
lemma stratum_eqToHom_heq {t t' : Triple D.P} (e : t = t') (x : D.X.obj t) :
    (D.stratum t' (eqToHom (congrArg D.X.obj e) x)).val ≍ (D.stratum t x).val := by
  subst e
  simp

/-- The pullback of a flow category diagram along a map `f : Y ⟶ Z` of semisimplicial sets: the
generators `P.pullback f`, the flow module `X.pullback f`, whose flow space at a triple `t` is
that of `t.map f`, and the stratification of `X (t.map f)`, carried to the strata of `t` by the
order isomorphism `FlowModule.strataPullbackOrderIso`. -/
@[expose, implicit_reducible]
noncomputable def pullback : FlowCategoryDiagram.{w, v, u} Y where
  P := D.P.pullback f
  X := D.X.pullback f
  finite_strata t :=
    Set.finite_coe_iff.1 (Finite.of_equiv _ (D.X.strataPullbackOrderIso f _ t).toEquiv.symm)
  stratum t x := (D.X.strataPullbackOrderIso f _ t).symm (D.stratum (t.map f) x)
  isStratification_stratum t := TauCeti.isStratification_iff.2 fun s ↦ by
    have := D.isClosed_stratum_preimage_Iic (D.X.strataPullbackOrderIso f _ t s)
    rwa [← OrderIso.symm_symm (D.X.strataPullbackOrderIso f _ t), ← OrderIso.preimage_Iic,
      Set.preimage_preimage] at this
  stratum_prod h x := Stratum.map_injective (f := f) <| by
    rw [Stratum.map_prod]
    simp only [FlowModule.coe_strataPullbackOrderIso_symm_apply, Stratum.map_comap]
    exact D.stratum_prod (h.map f) x
  stratum_face h x := Stratum.map_injective (f := f) <| by
    rw [Stratum.map_face]
    simp only [FlowModule.coe_strataPullbackOrderIso_symm_apply, Stratum.map_comap]
    exact D.stratum_face (h.map f) x
  isClosedEmbedding_totalMap s := by
    rw [FlowModule.totalMap_pullback]
    have := D.isClosedEmbedding_totalMap (D.X.strataPullbackOrderIso f _ _ s)
    rw [FlowModule.coe_strataPullbackOrderIso_apply] at this
    exact this.comp (CompHausLike.homeoOfIso (eqToIso _)).isClosedEmbedding
  range_totalMap {t} s := by
    rw [FlowModule.totalMap_pullback]
    refine ((CompHausLike.homeoOfIso (eqToIso _)).surjective.range_comp
      (D.X.totalMap (Stratum.map f s.val))).trans ?_
    rw [← FlowModule.coe_strataPullbackOrderIso_apply, D.range_totalMap,
      ← OrderIso.symm_symm (D.X.strataPullbackOrderIso f _ t), ← OrderIso.preimage_Iic,
      Set.preimage_preimage]
    rfl
  finite_lt_action {n} σ p M := by
    refine ((D.finite_lt_action (f.app _ σ) (D.P.cast (map_vertex f σ 0) p) M).preimage
      (Generators.cast_injective (map_vertex f σ (Fin.last n))).injOn).subset ?_
    rintro q ⟨lt, hne, hq⟩
    exact ⟨_, hne, (Generators.a_cast (P := D.P) _ _).trans_lt
      (hq.trans_eq (congrArg (· + M) (Generators.a_cast (P := D.P) _ _).symm))⟩
  bddBelow_action {n} σ := (D.bddBelow_action (f.app _ σ)).mono <| by
    rintro r ⟨p, q, lt, hne, rfl⟩
    exact ⟨D.P.cast (map_vertex f σ 0) p, D.P.cast (map_vertex f σ (Fin.last n)) q, _, hne,
      congrArg₂ (· - ·) (Generators.a_cast (P := D.P) _ _) (Generators.a_cast (P := D.P) _ _)⟩

@[simp]
lemma pullback_P : (D.pullback f).P = D.P.pullback f := (rfl)

@[simp]
lemma pullback_X : (D.pullback f).X = D.X.pullback f := (rfl)

/-- The flow space of the pullback at a triple `t` is the flow space of `D` at `t.map f`. -/
lemma pullback_obj (t : Triple (D.pullback f).P) : (D.pullback f).X.obj t = D.X.obj (t.map f) :=
  (rfl)

/-- The stratum of a point of the flow space of the pullback at `t` is the image of its stratum
in `D` under the inverse of the order isomorphism `FlowModule.strataPullbackOrderIso`. -/
lemma pullback_stratum (t : Triple (D.pullback f).P) (x : (D.pullback f).X.obj t) :
    (D.pullback f).stratum t x = (D.X.strataPullbackOrderIso f _ t).symm (D.stratum (t.map f) x) :=
  (rfl)

/-- The stratum of a point of the flow space of the pullback at `t` is the stratum of `t` whose
image under `Stratum.map f` is its stratum in `D`. -/
lemma coe_pullback_stratum (t : Triple (D.pullback f).P) (x : (D.pullback f).X.obj t) :
    ((D.pullback f).stratum t x : Stratum t) = (D.stratum (t.map f) x).val.comap f := by
  rw [pullback_stratum, FlowModule.coe_strataPullbackOrderIso_symm_apply]

/-- The image under `Stratum.map f` of the stratum of a point of the flow space of the pullback
is its stratum in `D`. -/
@[simp]
lemma map_pullback_stratum (t : Triple (D.pullback f).P) (x : (D.pullback f).X.obj t) :
    ((D.pullback f).stratum t x).val.map f = (D.stratum (t.map f) x).val := by
  rw [coe_pullback_stratum, Stratum.map_comap]

/-! ### Closed strata of the pullback -/

section closedStrata

variable {D f} {t t' t₁ t₂ : Triple (D.pullback f).P} {k : ℕ}

/-- The closed stratum of a stratum `s` of the pullback at `t` is, as a set of points of the flow
space `X (t.map f)`, the closed stratum in `D` of its image under
`FlowModule.strataPullbackOrderIso`. -/
lemma pullback_stratum_preimage_Iic (s : (D.pullback f).strata t) :
    (D.pullback f).stratum t ⁻¹' Set.Iic s =
      D.stratum (t.map f) ⁻¹' Set.Iic (D.X.strataPullbackOrderIso f _ t s) := by
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_Iic, Set.mem_Iic, pullback_stratum]
  exact (D.X.strataPullbackOrderIso f _ t).symm_apply_le

/-- The closed stratum of a stratum `s` of the pullback at `t` is homeomorphic to the closed
stratum in `D` of its image under `FlowModule.strataPullbackOrderIso`, by the map that keeps each
point of the flow space `X (t.map f)` (`coe_pullbackHomeomorph_apply`). -/
noncomputable def pullbackHomeomorph (s : (D.pullback f).strata t) :
    ((D.pullback f).stratum t ⁻¹' Set.Iic s) ≃ₜ
      (D.stratum (t.map f) ⁻¹' Set.Iic (D.X.strataPullbackOrderIso f _ t s)) :=
  Homeomorph.setCongr (pullback_stratum_preimage_Iic s)

/-- `pullbackHomeomorph s` keeps each point of the flow space. -/
@[simp]
lemma coe_pullbackHomeomorph_apply (s : (D.pullback f).strata t)
    (x : (D.pullback f).stratum t ⁻¹' Set.Iic s) :
    (pullbackHomeomorph s x : D.X.obj (t.map f)) = (x : (D.pullback f).X.obj t) :=
  (rfl)

/-- The inverse of `pullbackHomeomorph s` keeps each point of the flow space. -/
@[simp]
lemma coe_pullbackHomeomorph_symm_apply (s : (D.pullback f).strata t)
    (y : D.stratum (t.map f) ⁻¹' Set.Iic (D.X.strataPullbackOrderIso f _ t s)) :
    ((pullbackHomeomorph s).symm y : (D.pullback f).X.obj t) = (y : D.X.obj (t.map f)) :=
  (rfl)

/-- `pullbackHomeomorph s` sends the stratum of a point, in the strata below `s`, to its image
under the order isomorphism `FlowModule.iicPullbackOrderIso s`. -/
lemma restrictPreimage_pullbackHomeomorph_apply (s : (D.pullback f).strata t)
    (x : (D.pullback f).stratum t ⁻¹' Set.Iic s) :
    (Set.Iic _).restrictPreimage (D.stratum (t.map f)) (pullbackHomeomorph s x) =
      FlowModule.iicPullbackOrderIso s
        ((Set.Iic s).restrictPreimage ((D.pullback f).stratum t) x) :=
  Subtype.ext <| Subtype.ext <| by
    rw [Set.restrictPreimage_coe, FlowModule.coe_coe_iicPullbackOrderIso_apply,
      Set.restrictPreimage_coe, map_pullback_stratum, coe_pullbackHomeomorph_apply]

/-- `pullbackHomeomorph s` carries the boundary of the closed stratum of `s` in the pullback onto
the boundary of the closed stratum of its image in `D`. -/
theorem boundary_eq_preimage_pullbackHomeomorph (s : (D.pullback f).strata t) :
    closedStratumBoundary s =
      pullbackHomeomorph s ⁻¹' closedStratumBoundary (D.X.strataPullbackOrderIso f _ t s) := by
  ext x
  rw [Set.mem_preimage, mem_closedStratumBoundary, mem_closedStratumBoundary, pullback_stratum,
    coe_pullbackHomeomorph_apply]
  exact (D.X.strataPullbackOrderIso f _ t).symm_apply_lt

/-- The boundary of the closed stratum of the image of a stratum `s` of the pullback is the
preimage of that of `s` under the inverse of `pullbackHomeomorph s`. -/
lemma closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm (s : (D.pullback f).strata t) :
    closedStratumBoundary (D.X.strataPullbackOrderIso f _ t s) =
      (pullbackHomeomorph s).symm ⁻¹' closedStratumBoundary s := by
  rw [boundary_eq_preimage_pullbackHomeomorph]
  exact ((pullbackHomeomorph s).toEquiv.symm_preimage_preimage _).symm

/-- The face homeomorphism of the pullback along `h` is that of `D` along `h.map f`, on the points
of the flow spaces, through `pullbackHomeomorph`. -/
lemma coe_pullbackHomeomorph_faceHomeomorph_apply (h : t.IsFace k t')
    (s : (D.pullback f).strata t') (x : (D.pullback f).stratum t' ⁻¹' Set.Iic s) :
    (pullbackHomeomorph _ ((D.pullback f).faceHomeomorph h s x) : D.X.obj (t.map f)) =
      D.faceHomeomorph (h.map f) _ (pullbackHomeomorph s x) := by
  rw [coe_pullbackHomeomorph_apply, coe_faceHomeomorph_apply, coe_faceHomeomorph_apply,
    coe_pullbackHomeomorph_apply]
  exact ConcreteCategory.congr_hom (FlowModule.pullback_face f D.X h) _

/-- The face homeomorphism of the pullback along `h`, followed by `pullbackHomeomorph`, is
`pullbackHomeomorph` followed by the face homeomorphism of `D` along `h.map f` and the
identification of the closed strata of the two equal strata of `D`
(`FlowModule.strataPullbackOrderIso_face`). -/
theorem faceHomeomorph_trans_pullbackHomeomorph (h : t.IsFace k t')
    (s : (D.pullback f).strata t') :
    ((D.pullback f).faceHomeomorph h s).trans (pullbackHomeomorph _) =
      ((pullbackHomeomorph s).trans (D.faceHomeomorph (h.map f) _)).trans
        (Homeomorph.setCongr (congrArg (D.stratum (t.map f) ⁻¹' Set.Iic ·)
          (FlowModule.strataPullbackOrderIso_face h s).symm)) :=
  Homeomorph.ext fun x ↦ Subtype.ext (coe_pullbackHomeomorph_faceHomeomorph_apply h s x)

/-- The inverse of `pullbackHomeomorph s` followed by the face homeomorphism of the pullback along
`h` is the face homeomorphism of `D` along `h.map f`, followed by the identification of the closed
strata of the two equal strata of `D` (`FlowModule.strataPullbackOrderIso_face`) and the inverse
of `pullbackHomeomorph`: `faceHomeomorph_trans_pullbackHomeomorph`, solved for the face
homeomorphism of the pullback. -/
theorem pullbackHomeomorph_symm_trans_faceHomeomorph (h : t.IsFace k t')
    (s : (D.pullback f).strata t') :
    (pullbackHomeomorph s).symm.trans ((D.pullback f).faceHomeomorph h s) =
      (D.faceHomeomorph (h.map f) _).trans ((Homeomorph.setCongr
        (congrArg (D.stratum _ ⁻¹' Set.Iic ·)
          (FlowModule.strataPullbackOrderIso_face h s).symm)).trans
        (pullbackHomeomorph _).symm) :=
  Homeomorph.ext fun x ↦ (Homeomorph.eq_symm_apply _).2 <| by
    simpa using DFunLike.congr_fun (faceHomeomorph_trans_pullbackHomeomorph h s)
      ((pullbackHomeomorph s).symm x)

/-- The product homeomorphism of the pullback along `h` is that of `D` along `h.map f`, on the
points of the flow spaces, through `pullbackHomeomorph`. -/
lemma coe_pullbackHomeomorph_prodHomeomorph_apply (h : t.IsProd t₁ t₂)
    (s₁ : (D.pullback f).strata t₁) (s₂ : (D.pullback f).strata t₂)
    (x : ((D.pullback f).stratum t₁ ⁻¹' Set.Iic s₁) × ((D.pullback f).stratum t₂ ⁻¹' Set.Iic s₂)) :
    (pullbackHomeomorph _ ((D.pullback f).prodHomeomorph h s₁ s₂ x) : D.X.obj (t.map f)) =
      D.prodHomeomorph (h.map f) _ _
        ((pullbackHomeomorph s₁).prodCongr (pullbackHomeomorph s₂) x) := by
  rw [coe_pullbackHomeomorph_apply, coe_prodHomeomorph_apply, coe_prodHomeomorph_apply,
    Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd, coe_pullbackHomeomorph_apply,
    coe_pullbackHomeomorph_apply]
  exact ConcreteCategory.congr_hom (FlowModule.pullback_prod f D.X h) _

/-- The product homeomorphism of the pullback along `h`, followed by `pullbackHomeomorph`, is the
product of the `pullbackHomeomorph`s followed by the product homeomorphism of `D` along
`h.map f` and the identification of the closed strata of the two equal strata of `D`
(`FlowModule.strataPullbackOrderIso_strataProdMk`). -/
theorem prodHomeomorph_trans_pullbackHomeomorph (h : t.IsProd t₁ t₂)
    (s₁ : (D.pullback f).strata t₁) (s₂ : (D.pullback f).strata t₂) :
    ((D.pullback f).prodHomeomorph h s₁ s₂).trans (pullbackHomeomorph _) =
      (((pullbackHomeomorph s₁).prodCongr (pullbackHomeomorph s₂)).trans
          (D.prodHomeomorph (h.map f) _ _)).trans
        (Homeomorph.setCongr (congrArg (D.stratum (t.map f) ⁻¹' Set.Iic ·)
          (FlowModule.strataPullbackOrderIso_strataProdMk h s₁ s₂).symm)) :=
  Homeomorph.ext fun x ↦ Subtype.ext (coe_pullbackHomeomorph_prodHomeomorph_apply h s₁ s₂ x)

/-- The product of the inverses of `pullbackHomeomorph s₁` and `pullbackHomeomorph s₂`, followed by
the product homeomorphism of the pullback along `h`, is the product homeomorphism of `D` along
`h.map f`, followed by the identification of the closed strata of the two equal strata of `D`
(`FlowModule.strataPullbackOrderIso_strataProdMk`) and the inverse of `pullbackHomeomorph`:
`prodHomeomorph_trans_pullbackHomeomorph`, solved for the product homeomorphism of the
pullback. -/
theorem pullbackHomeomorph_symm_prodCongr_trans_prodHomeomorph (h : t.IsProd t₁ t₂)
    (s₁ : (D.pullback f).strata t₁) (s₂ : (D.pullback f).strata t₂) :
    ((pullbackHomeomorph s₁).symm.prodCongr (pullbackHomeomorph s₂).symm).trans
        ((D.pullback f).prodHomeomorph h s₁ s₂) =
      (D.prodHomeomorph (h.map f) _ _).trans ((Homeomorph.setCongr
        (congrArg (D.stratum (t.map f) ⁻¹' Set.Iic ·)
          (FlowModule.strataPullbackOrderIso_strataProdMk h s₁ s₂).symm)).trans
        (pullbackHomeomorph _).symm) :=
  Homeomorph.ext fun x ↦ by
    have := DFunLike.congr_fun (prodHomeomorph_trans_pullbackHomeomorph h s₁ s₂)
      (((pullbackHomeomorph s₁).symm.prodCongr (pullbackHomeomorph s₂).symm) x)
    simp only [Homeomorph.trans_apply] at this ⊢
    rw [Homeomorph.eq_symm_apply, this, ← Homeomorph.prodCongr_symm, Homeomorph.apply_symm_apply]

end closedStrata

section Equivariant

variable {H : Type*} [AddGroup H] [∀ z, AddAction H (D.P.P z)] [∀ z, IsCancelVAdd H (D.P.P z)]

/-! Instance search does not see through `(D.pullback f).P` to `D.P.pullback f`, so the
instances on the pulled-back generators from `FlowCategory/Module.lean` are restated here for the
generators of the pullback. -/

instance (y : Y.obj (op ⦋0⦌ₛ)) : AddAction H ((D.pullback f).P.P y) :=
  inferInstanceAs (AddAction H ((D.P.pullback f).P y))

instance (y : Y.obj (op ⦋0⦌ₛ)) : IsCancelVAdd H ((D.pullback f).P.P y) :=
  inferInstanceAs (IsCancelVAdd H ((D.P.pullback f).P y))

namespace EquivariantStructure

variable {D} (E : D.EquivariantStructure H)

/-- Translating a triple over the pulled-back generators and then taking its image under `f` is
taking its image and then translating it. -/
lemma map_translate (h : H) (t : Triple (D.pullback f).P) :
    (t.translate E.a (fun y ↦ E.a_vadd (f.app _ y)) h).map f = E.translate h (t.map f) :=
  Triple.ext rfl HEq.rfl
    ((Triple.p_map_heq ..).trans (congr_arg₂_heq (fun z (x : D.P.P z) ↦ h +ᵥ x)
      (map_vertex f t.σ 0) (Triple.p_map_heq f t).symm))
    ((Triple.q_map_heq ..).trans (congr_arg₂_heq (fun z (x : D.P.P z) ↦ h +ᵥ x)
      (map_vertex f t.σ (Fin.last t.n)) (Triple.q_map_heq f t).symm))

/-- Translating a stratum of a triple over the pulled-back generators and then taking its image
under `f` is taking its image and then translating it, as a heterogeneous equality. -/
lemma map_translate_stratum_heq (h : H) {t : Triple (D.pullback f).P} (s : Stratum t) :
    (s.translate E.a (fun y ↦ E.a_vadd (f.app _ y)) h).map f ≍
      (s.map f).translate E.a E.a_vadd h :=
  Stratum.heq_of_triple_eq (E.map_translate f h t) rfl HEq.rfl rfl HEq.rfl
    (heq_of_eq (funext fun _ ↦ Generators.cast_vadd ..))

/-- The pullback of an equivariant structure on `D` along `f`: an equivariant structure on
`D.pullback f`, with the same homomorphisms `gr` and `a`, whose isomorphism at a triple `t` is
that of `E` at `t.map f`. -/
noncomputable def pullback : (D.pullback f).EquivariantStructure H where
  gr := E.gr
  a := E.a
  gr_vadd y := E.gr_vadd (f.app _ y)
  a_vadd y := E.a_vadd (f.app _ y)
  iso h t := E.iso h (t.map f) ≪≫ eqToIso (congrArg D.X.obj (E.map_translate f h t).symm)
  iso_zero t e := by
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans]
    exact E.iso_zero _ (Triple.translate_zero ..)
  iso_add h₁ h₂ t e := by
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans]
    exact E.iso_hom_comp_eqToHom_comp_iso_hom _ _ _ (E.map_translate f h₂ t).symm
      ((E.map_translate f h₁ _).symm.trans (congrArg (Triple.map f) e))
      (E.map_translate f (h₁ + h₂) t).symm
  iso_prod h {t t₁ t₂} hp := by
    simp only [Iso.trans_hom, eqToIso.hom]
    exact E.prod_comp_iso_hom_comp_eqToHom h (hp.map f) ((hp.translate ..).map f)
      (E.map_translate f h t).symm (E.map_translate f h t₁).symm (E.map_translate f h t₂).symm
  iso_face h {t t'} k hf := by
    simp only [Iso.trans_hom, eqToIso.hom]
    exact E.face_comp_iso_hom_comp_eqToHom h (hf.map f) ((hf.translate ..).map f)
      (E.map_translate f h t).symm (E.map_translate f h t').symm
  stratum_iso h t x := Stratum.map_injective (f := f) <| eq_of_heq <| by
    rw [map_pullback_stratum]
    refine (D.stratum_eqToHom_heq (E.map_translate f h t).symm ((E.iso h (t.map f)).hom x)).trans ?_
    rw [E.stratum_iso, ← map_pullback_stratum D f t x]
    exact (E.map_translate_stratum_heq f h _).symm

@[simp]
lemma pullback_gr : (E.pullback f).gr = E.gr := (rfl)

@[simp]
lemma pullback_a : (E.pullback f).a = E.a := (rfl)

/-- The isomorphism of the pulled-back equivariant structure at a triple `t` is that of `E` at
`t.map f`, followed by `eqToHom` along `E.map_translate`. -/
lemma pullback_iso_hom (h : H) (t : Triple (D.pullback f).P) :
    ((E.pullback f).iso h t).hom =
      (E.iso h (t.map f)).hom ≫ eqToHom (congrArg D.X.obj (E.map_translate f h t).symm) :=
  (rfl)

end EquivariantStructure

end Equivariant


/-! ### The empty diagram -/

/-- The empty flow category diagram over `Z`: no generators, hence no triples. -/
@[expose]
noncomputable def empty (Z : SemiSSet.{u}) : FlowCategoryDiagram.{w, v, u} Z where
  P := Generators.empty Z
  X := FlowModule.trivial _ _
  finite_strata t := t.p.elim
  stratum t := t.p.elim
  isStratification_stratum t := t.p.elim
  stratum_prod {t} := t.p.elim
  stratum_face {t} := t.p.elim
  isClosedEmbedding_totalMap {t} := t.p.elim
  range_totalMap {t} := t.p.elim
  finite_lt_action _ p := p.elim
  bddBelow_action _ := ⟨0, by rintro _ ⟨p, -⟩; exact p.elim⟩

/-- A monoid acts on the generators of the empty diagram, of which there are none. -/
instance (H : Type*) [AddMonoid H] (z : Z.obj (op ⦋0⦌ₛ)) :
    AddAction H ((empty.{w, v, u} Z).P.P z) where
  vadd _ p := p
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

/-- The action of a monoid on the (empty) generators of the empty diagram is free. -/
instance (H : Type*) [AddMonoid H] (z : Z.obj (op ⦋0⦌ₛ)) :
    IsCancelVAdd H ((empty.{w, v, u} Z).P.P z) where
  left_cancel' _ p := p.elim
  right_cancel' _ _ p := p.elim

/-- An equivariant structure on the empty flow category diagram, for any group, with `gr` and
`a` zero. -/
noncomputable def equivariantStructureEmpty (Z : SemiSSet.{u}) (H : Type*) [AddGroup H] :
    (empty.{w, v, u} Z).EquivariantStructure H where
  gr := 0
  a := 0
  gr_vadd _ _ p := p.elim
  a_vadd _ _ p := p.elim
  iso _ t := t.p.elim
  iso_zero t := t.p.elim
  iso_add _ _ t := t.p.elim
  iso_prod _ {t} := t.p.elim
  iso_face _ {t} := t.p.elim
  stratum_iso _ t := t.p.elim

end FlowCategoryDiagram

end SymplecticGeometry

end
