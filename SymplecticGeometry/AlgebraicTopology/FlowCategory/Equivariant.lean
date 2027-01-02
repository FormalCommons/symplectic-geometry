/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Basic
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Translate
import SymplecticGeometry.Topology.Category.CompHausLike.Basic
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# Closed strata under an equivariant structure

For an equivariant structure `E : D.EquivariantStructure H` on a flow category diagram `D`
[Pardon2016, Definition 7.2.1], the isomorphism `E.iso h t : X t ≅ X (h +ᵥ t)` carries the
stratification of `X t` to that of `X (h +ᵥ t)` (`EquivariantStructure.stratum_iso`). This file
restricts it to the closed strata, in the style of `FlowCategoryDiagram.faceHomeomorph`,
`FlowCategoryDiagram.prodHomeomorph` and `FlowCategoryDiagram.pullbackHomeomorph`, as the lift of
the action of `H` to an implicit atlas on `D` needs.

## Main definitions and results

* `EquivariantStructure.translate_mem_support`, `EquivariantStructure.translate_mem_strata`:
  translating keeps the support of the flow module and the strata of `D`.
* `EquivariantStructure.strataTranslate E h t`: translating, as an order embedding of the strata
  of `D` at `t` into those at `h +ᵥ t`. The stratum of the image of a point under `E.iso h t` is
  the image of its stratum (`EquivariantStructure.stratum_iso_hom_apply`).
* `EquivariantStructure.translateHomeomorph E h s`: the homeomorphism of the closed stratum
  `X t ^≤ s` onto `X (h +ᵥ t) ^≤ (h +ᵥ s)` given by `E.iso h t` on points
  (`coe_translateHomeomorph_apply`). It carries the boundary of the one onto that of the other
  (`boundary_eq_preimage_translateHomeomorph`), and it commutes with the inclusions of closed
  strata (`translateHomeomorph_inclusion`), with `faceHomeomorph`
  (`coe_translateHomeomorph_faceHomeomorph_apply`, `faceHomeomorph_trans_translateHomeomorph`)
  and with `prodHomeomorph` (`coe_translateHomeomorph_prodHomeomorph_apply`,
  `prodHomeomorph_trans_translateHomeomorph`), up to the equalities of strata
  `strataTranslate_face` and `strataTranslate_strataProdMk`.
* The laws of an action, on points: `translateHomeomorph_zero_apply_heq` and
  `translateHomeomorph_translateHomeomorph_apply_heq`.

## Implementation notes

The translate of a triple by `0` is equal to it, but not definitionally, and likewise for the
translate by `h₁` of the translate by `h₂` and the translate by `h₁ + h₂`; so the laws of the
action relate points of different flow spaces, and are stated as heterogeneous equalities. They
follow from `EquivariantStructure.iso_zero_hom` and `EquivariantStructure.iso_add`, through Tau
Ceti's `TauCeti.eqToHom_apply_heq`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory

universe w v u

namespace SymplecticGeometry

namespace FlowCategoryDiagram

namespace EquivariantStructure

variable {Z : SemiSSet.{u}} {D : FlowCategoryDiagram.{w, v, u} Z} {H : Type*} [AddGroup H]
  [∀ z, AddAction H (D.P.P z)] [∀ z, IsCancelVAdd H (D.P.P z)]
  (E : D.EquivariantStructure H) (h : H)

/-! ### Translating the strata of `D` -/

/-- The translate of a triple in the support of the flow module is in the support. -/
lemma translate_mem_support {t : Triple D.P} (ht : t ∈ D.X.support (fun K ↦ IsEmpty K)) :
    E.translate h t ∈ D.X.support (fun K ↦ IsEmpty K) := by
  rw [FlowModule.mem_support_iff] at ht ⊢
  induction ht with
  | of_not_empty ht =>
    exact .of_not_empty fun (he : IsEmpty _) ↦ ht ⟨fun x ↦ he.false ((E.iso h _).hom x)⟩
  | prod hp _ _ ih₁ ih₂ => exact .prod (hp.translate ..) ih₁ ih₂
  | face hf _ ih => exact .face (hf.translate ..) ih

/-- The translate of a stratum of `D` at `t` is a stratum of `D` at the translate of `t`. -/
lemma translate_mem_strata {t : Triple D.P} {s : Stratum t} (hs : s ∈ D.strata t) :
    s.translate E.a E.a_vadd h ∈ D.strata (E.translate h t) := by
  rw [strata_def, FlowModule.mem_strata_iff]
  intro u hu
  obtain ⟨i, rfl⟩ := (Stratum.mem_factors _).1 hu
  have := E.translate_mem_support h
    (FlowModule.mem_support_of_mem_factors hs ((Stratum.mem_factors s).2 ⟨i, rfl⟩))
  exact (Stratum.factor_translate E.a E.a_vadd h s i).symm ▸ this

/-- Translating the strata of `D` at `t` by `h`, as an order embedding into the strata of `D` at
the translate of `t`. -/
def strataTranslate (t : Triple D.P) : D.strata t ↪o D.strata (E.translate h t) :=
  OrderEmbedding.ofMapLEIff
    (fun s ↦ ⟨s.val.translate E.a E.a_vadd h, E.translate_mem_strata h s.prop⟩)
    fun _ _ ↦ Stratum.translate_le_translate_iff ..

@[simp]
lemma coe_strataTranslate_apply {t : Triple D.P} (s : D.strata t) :
    (E.strataTranslate h t s : Stratum (E.translate h t)) = s.val.translate E.a E.a_vadd h :=
  (rfl)

/-- The stratum of the image of a point under `E.iso h t` is the translate of its stratum. -/
lemma stratum_iso_hom_apply {t : Triple D.P} (x : D.X.obj t) :
    D.stratum _ ((E.iso h t).hom x) = E.strataTranslate h t (D.stratum t x) :=
  Subtype.ext ((E.stratum_iso h t x).trans (E.coe_strataTranslate_apply h _).symm)

/-- Translating commutes with the strata given by a face map. -/
lemma strataTranslate_face {t t' : Triple D.P} {k : ℕ} (hf : t.IsFace k t') (s : D.strata t') :
    E.strataTranslate h t ⟨s.val.face hf, FlowModule.face_mem_strata hf s.prop⟩ =
      ⟨(E.strataTranslate h t' s).val.face (hf.translate ..),
        FlowModule.face_mem_strata _ (E.strataTranslate h t' s).prop⟩ :=
  Subtype.ext ((E.coe_strataTranslate_apply h _).trans (Stratum.translate_face ..))

/-- Translating commutes with the strata given by a product map. -/
lemma strataTranslate_strataProdMk {t t₁ t₂ : Triple D.P} (hp : t.IsProd t₁ t₂)
    (s₁ : D.strata t₁) (s₂ : D.strata t₂) :
    E.strataTranslate h t (FlowModule.strataProdMk hp s₁ s₂) =
      FlowModule.strataProdMk (hp.translate ..) (E.strataTranslate h t₁ s₁)
        (E.strataTranslate h t₂ s₂) :=
  Subtype.ext ((E.coe_strataTranslate_apply h _).trans (Stratum.translate_prod ..))

/-! ### The homeomorphisms of closed strata -/

/-- For a stratum `s` of `D` at `t`, the isomorphism `E.iso h t` restricts to a homeomorphism from
the closed stratum `X t ^≤ s` onto the closed stratum of the translate of `s` in the flow space of
the translate of `t` (`coe_translateHomeomorph_apply`). -/
noncomputable def translateHomeomorph {t : Triple D.P} (s : D.strata t) :
    (D.stratum t ⁻¹' Set.Iic s) ≃ₜ
      (D.stratum (E.translate h t) ⁻¹' Set.Iic (E.strataTranslate h t s)) :=
  (CompHausLike.homeoOfIso (E.iso h t)).subtype fun x ↦ by
    rw [CompHausLike.coe_homeoOfIso, Set.mem_preimage, Set.mem_preimage, Set.mem_Iic,
      Set.mem_Iic, stratum_iso_hom_apply, OrderEmbedding.le_iff_le]

/-- `translateHomeomorph h s` is the isomorphism `E.iso h t` on points. -/
@[simp]
lemma coe_translateHomeomorph_apply {t : Triple D.P} (s : D.strata t)
    (x : D.stratum t ⁻¹' Set.Iic s) :
    (E.translateHomeomorph h s x : D.X.obj (E.translate h t)) = (E.iso h t).hom x :=
  (rfl)

/-- The inverse of `translateHomeomorph h s` is the inverse of `E.iso h t` on points. -/
@[simp]
lemma coe_translateHomeomorph_symm_apply {t : Triple D.P} (s : D.strata t)
    (y : D.stratum (E.translate h t) ⁻¹' Set.Iic (E.strataTranslate h t s)) :
    ((E.translateHomeomorph h s).symm y : D.X.obj t) = (E.iso h t).inv y :=
  (rfl)

/-- `translateHomeomorph h s` carries the boundary of the closed stratum of `s` onto the boundary
of the closed stratum of its translate. -/
theorem boundary_eq_preimage_translateHomeomorph {t : Triple D.P} (s : D.strata t) :
    closedStratumBoundary s =
      E.translateHomeomorph h s ⁻¹' closedStratumBoundary (E.strataTranslate h t s) := by
  ext x
  rw [Set.mem_preimage, mem_closedStratumBoundary, mem_closedStratumBoundary,
    coe_translateHomeomorph_apply, stratum_iso_hom_apply, OrderEmbedding.lt_iff_lt]

/-- `translateHomeomorph` commutes with the inclusions of closed strata `X t ^≤ s ⊆ X t ^≤ s'`
for `s ≤ s'`. -/
lemma translateHomeomorph_inclusion {t : Triple D.P} {s s' : D.strata t} (hss' : s ≤ s')
    (x : D.stratum t ⁻¹' Set.Iic s) :
    E.translateHomeomorph h s' (Set.inclusion (Set.preimage_mono (Set.Iic_subset_Iic.2 hss')) x) =
      Set.inclusion (Set.preimage_mono (Set.Iic_subset_Iic.2
        ((E.strataTranslate h t).monotone hss'))) (E.translateHomeomorph h s x) :=
  Subtype.ext (by simp)

/-- `translateHomeomorph` commutes with the face homeomorphisms, on the points of the flow
spaces. -/
lemma coe_translateHomeomorph_faceHomeomorph_apply {t t' : Triple D.P} {k : ℕ}
    (hf : t.IsFace k t') (s : D.strata t') (x : D.stratum t' ⁻¹' Set.Iic s) :
    (E.translateHomeomorph h _ (D.faceHomeomorph hf s x) : D.X.obj (E.translate h t)) =
      D.faceHomeomorph (hf.translate ..) (E.strataTranslate h t' s)
        (E.translateHomeomorph h s x) := by
  rw [coe_translateHomeomorph_apply, coe_faceHomeomorph_apply, coe_faceHomeomorph_apply,
    coe_translateHomeomorph_apply, ← ConcreteCategory.comp_apply, E.iso_face,
    ConcreteCategory.comp_apply]

/-- The face homeomorphism along `hf` followed by `translateHomeomorph` is `translateHomeomorph`
followed by the face homeomorphism of the translates and the identification of the closed strata
of the two equal strata `strataTranslate_face`. -/
theorem faceHomeomorph_trans_translateHomeomorph {t t' : Triple D.P} {k : ℕ}
    (hf : t.IsFace k t') (s : D.strata t') :
    (D.faceHomeomorph hf s).trans (E.translateHomeomorph h _) =
      ((E.translateHomeomorph h s).trans (D.faceHomeomorph (hf.translate ..) _)).trans
        (Homeomorph.setCongr (congrArg (D.stratum (E.translate h t) ⁻¹' Set.Iic ·)
          (E.strataTranslate_face h hf s).symm)) :=
  Homeomorph.ext fun x ↦ Subtype.ext (E.coe_translateHomeomorph_faceHomeomorph_apply h hf s x)

/-- `translateHomeomorph` commutes with the product homeomorphisms, on the points of the flow
spaces. -/
lemma coe_translateHomeomorph_prodHomeomorph_apply {t t₁ t₂ : Triple D.P}
    (hp : t.IsProd t₁ t₂) (s₁ : D.strata t₁) (s₂ : D.strata t₂)
    (x : (D.stratum t₁ ⁻¹' Set.Iic s₁) × (D.stratum t₂ ⁻¹' Set.Iic s₂)) :
    (E.translateHomeomorph h _ (D.prodHomeomorph hp s₁ s₂ x) : D.X.obj (E.translate h t)) =
      D.prodHomeomorph (hp.translate ..) (E.strataTranslate h t₁ s₁) (E.strataTranslate h t₂ s₂)
        ((E.translateHomeomorph h s₁).prodCongr (E.translateHomeomorph h s₂) x) := by
  rw [coe_translateHomeomorph_apply, coe_prodHomeomorph_apply, coe_prodHomeomorph_apply,
    Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd, coe_translateHomeomorph_apply,
    coe_translateHomeomorph_apply, ← ConcreteCategory.comp_apply, E.iso_prod,
    ConcreteCategory.comp_apply, CompHausLike.tensorHom_apply, CompHausLike.fst_prodMk,
    CompHausLike.snd_prodMk]

/-- The product homeomorphism along `hp` followed by `translateHomeomorph` is the product of the
`translateHomeomorph`s followed by the product homeomorphism of the translates and the
identification of the closed strata of the two equal strata `strataTranslate_strataProdMk`. -/
theorem prodHomeomorph_trans_translateHomeomorph {t t₁ t₂ : Triple D.P} (hp : t.IsProd t₁ t₂)
    (s₁ : D.strata t₁) (s₂ : D.strata t₂) :
    (D.prodHomeomorph hp s₁ s₂).trans (E.translateHomeomorph h _) =
      (((E.translateHomeomorph h s₁).prodCongr (E.translateHomeomorph h s₂)).trans
          (D.prodHomeomorph (hp.translate ..) _ _)).trans
        (Homeomorph.setCongr (congrArg (D.stratum (E.translate h t) ⁻¹' Set.Iic ·)
          (E.strataTranslate_strataProdMk h hp s₁ s₂).symm)) :=
  Homeomorph.ext fun x ↦
    Subtype.ext (E.coe_translateHomeomorph_prodHomeomorph_apply h hp s₁ s₂ x)

/-! ### The laws of the action -/

/-- `translateHomeomorph 0 s` is the identity on points, over `t.translate E.a E.a_vadd 0 = t`. -/
lemma translateHomeomorph_zero_apply_heq {t : Triple D.P} (s : D.strata t)
    (x : D.stratum t ⁻¹' Set.Iic s) :
    (E.translateHomeomorph 0 s x : D.X.obj (E.translate 0 t)) ≍ (x : D.X.obj t) := by
  rw [coe_translateHomeomorph_apply, E.iso_zero_hom]
  exact TauCeti.eqToHom_apply_heq _ _

/-- `translateHomeomorph h₂` followed by `translateHomeomorph h₁` is `translateHomeomorph (h₁ + h₂)`
on points, over `(t.translate E.a E.a_vadd h₂).translate E.a E.a_vadd h₁ =
t.translate E.a E.a_vadd (h₁ + h₂)`. -/
lemma translateHomeomorph_translateHomeomorph_apply_heq (h₁ h₂ : H) {t : Triple D.P}
    (s : D.strata t) (x : D.stratum t ⁻¹' Set.Iic s) :
    (E.translateHomeomorph h₁ _ (E.translateHomeomorph h₂ s x) :
        D.X.obj (E.translate h₁ (E.translate h₂ t))) ≍
      (E.translateHomeomorph (h₁ + h₂) s x : D.X.obj (E.translate (h₁ + h₂) t)) := by
  have e := Triple.translate_translate E.a E.a_vadd t h₁ h₂
  rw [coe_translateHomeomorph_apply, coe_translateHomeomorph_apply, coe_translateHomeomorph_apply,
    ← E.iso_add h₁ h₂ t e, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact (TauCeti.eqToHom_apply_heq (congrArg D.X.obj e) _).symm

end EquivariantStructure

end FlowCategoryDiagram

end SymplecticGeometry

end
