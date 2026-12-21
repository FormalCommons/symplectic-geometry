/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Sigma

/-!
# Forgetting marks along two embeddings that collapse the same components

Let `C` be a tree of spheres with marks labelled by `L`. A point of the glued curve of
`C.forget e` is determined by its projections onto the components of `C.forget e`
(`TreeCurve.eq_of_forall_pointTowardPoint_eq`), each of which is a component `u` of `C` kept in
coordinates by the contraction map, with the same projections
(`TreeCurve.exists_contraction_mk_eq`, `TreeCurve.pointTowardPoint_forget_of_contraction_mk_eq`).
So two points of the glued curve of `C` have the same image under `C.contraction e` exactly when
they have the same projections onto every component of `C` that `e` does not collapse
(`TreeCurve.contraction_eq_contraction_iff`). Only the set of collapsed components enters here:
for two embeddings of labels `e₁ : L₁ ↪ L` and `e₂ : L₂ ↪ L` that collapse the same components,
the two contraction maps have the same fibres
(`TreeCurve.contraction_eq_contraction_iff_of_isContractedBy_iff`).

The two forgotten trees are then isomorphic, compatibly with the contractions. A component of
`C.forget e₁` is the image of a component `u` of `C` that `e₁` keeps; then `e₂` keeps `u` too, as
a component of `C.forget e₂`. This is a bijection of components, and the map that is the identity
of the sphere of each component in these coordinates is an isomorphism of nodal curves, since two
points of the normalization are identified in the glued curve of `C.forget e₁` exactly when the
corresponding points of `C` have the same image under `C.contraction e₁`, hence under
`C.contraction e₂`. Its map of glued curves sends `C.contraction e₁ x` to `C.contraction e₂ x`.
If a type of labels `L₀` names the same marks on both sides, through `a₁ : L₀ ↪ L₁` and
`a₂ : L₀ ↪ L₂` with `a₁.trans e₁ = a₂.trans e₂`, it carries marks to marks, and so is an
isomorphism of the trees with marks labelled by `L₀`
(`TreeCurve.exists_iso_reindex_forget_of_isContractedBy_iff`).

No bound on the number of labels is needed: the argument uses only which components are
collapsed.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.contraction_eq_contraction_iff`: the fibres of the
  contraction map, through the projections onto the components that it keeps.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_iso_reindex_forget_of_isContractedBy_iff`:
  forgetting marks along two embeddings that collapse the same components gives isomorphic
  trees, by an isomorphism that commutes with the two contraction maps.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

open TauCeti NodalGluing
open scoped Manifold ContDiff

variable {L L₁ L₂ : Type*} {C : TreeCurve L}

section Fibres

variable (e : L₁ ↪ L)

/-- **The fibres of the contraction map.** Two points of the glued curve of `C` have the same
image under the contraction map of forgetting the marks outside the range of `e` exactly when
they have the same projection onto every component of `C` that this map does not collapse. -/
theorem contraction_eq_contraction_iff {x y : GluedCurve C.data} :
    C.contraction e x = C.contraction e y ↔
      ∀ v, ¬ C.IsContractedBy e v → C.pointTowardPoint v x = C.pointTowardPoint v y := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ eq_of_forall_pointTowardPoint_eq fun w ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (not_isContractedBy_iff e).1 hv
    rw [← pointTowardPoint_forget_of_contraction_mk_eq e hw x, h,
      pointTowardPoint_forget_of_contraction_mk_eq e hw y]
  · obtain ⟨u, hu⟩ := exists_contraction_mk_eq e w
    rw [pointTowardPoint_forget_of_contraction_mk_eq e hu,
      pointTowardPoint_forget_of_contraction_mk_eq e hu]
    exact h u ((not_isContractedBy_iff e).2 ⟨w, hu⟩)

end Fibres

variable {e₁ : L₁ ↪ L} {e₂ : L₂ ↪ L}

/-- **Contractions that collapse the same components have the same fibres.** If the embeddings of
labels `e₁` and `e₂` collapse the same components of `C`, then two points of the glued curve of
`C` have the same image under `C.contraction e₁` exactly when they have the same image under
`C.contraction e₂`. -/
theorem contraction_eq_contraction_iff_of_isContractedBy_iff
    (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v) {x y : GluedCurve C.data} :
    C.contraction e₁ x = C.contraction e₁ y ↔ C.contraction e₂ x = C.contraction e₂ y := by
  simp only [contraction_eq_contraction_iff, h]

/-- A component of `C.forget e₁` comes from a component `u` of `C` that `e₁` keeps; if every
component collapsed by `e₂` is collapsed by `e₁`, then `e₂` keeps `u` as well. -/
private theorem exists_contraction_mk_eq_and_contraction_mk_eq
    (h : ∀ v, C.IsContractedBy e₂ v → C.IsContractedBy e₁ v) (w₁ : (C.forget e₁).V) :
    ∃ w₂ : (C.forget e₂).V, ∃ u : C.V,
      (∀ z, C.contraction e₁ (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w₁, z⟩) ∧
        ∀ z, C.contraction e₂ (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w₂, z⟩ := by
  obtain ⟨u, hu⟩ := exists_contraction_mk_eq e₁ w₁
  obtain ⟨w₂, hw₂⟩ := (not_isContractedBy_iff e₂).1 fun hc ↦
    (not_isContractedBy_iff e₁).2 ⟨w₁, hu⟩ (h u hc)
  exact ⟨w₂, u, hu, hw₂⟩

/-- The component of `C.forget e₂` that corresponds to a component of `C.forget e₁`. -/
private noncomputable def forgetVertexMap
    (h : ∀ v, C.IsContractedBy e₂ v → C.IsContractedBy e₁ v) (w₁ : (C.forget e₁).V) :
    (C.forget e₂).V :=
  (exists_contraction_mk_eq_and_contraction_mk_eq h w₁).choose

/-- A component of `C` kept by `e₁` as `w₁` is kept by `e₂` as `forgetVertexMap h w₁`. -/
private theorem contraction_mk_eq_forgetVertexMap
    (h : ∀ v, C.IsContractedBy e₂ v → C.IsContractedBy e₁ v) {u : C.V} {w₁ : (C.forget e₁).V}
    (hu : ∀ z, C.contraction e₁ (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w₁, z⟩) (z : OnePoint ℂ) :
    C.contraction e₂ (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨forgetVertexMap h w₁, z⟩ := by
  obtain ⟨u', hu', hu''⟩ := (exists_contraction_mk_eq_and_contraction_mk_eq h w₁).choose_spec
  obtain rfl := eq_of_contraction_mk_eq e₁ hu hu'
  unfold forgetVertexMap
  exact hu'' z

/-- The bijection of the components of the two forgotten trees. -/
private noncomputable def forgetVertexEquiv
    (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v) :
    (C.forget e₁).V ≃ (C.forget e₂).V where
  toFun := forgetVertexMap fun v ↦ (h v).2
  invFun := forgetVertexMap fun v ↦ (h v).1
  left_inv w₁ := by
    obtain ⟨u, hu⟩ := exists_contraction_mk_eq e₁ w₁
    exact eq_of_forall_mk_sigmaMk_eq fun z ↦
      (contraction_mk_eq_forgetVertexMap _ (contraction_mk_eq_forgetVertexMap _ hu) z).symm.trans
        (hu z)
  right_inv w₂ := by
    obtain ⟨u, hu⟩ := exists_contraction_mk_eq e₂ w₂
    exact eq_of_forall_mk_sigmaMk_eq fun z ↦
      (contraction_mk_eq_forgetVertexMap _ (contraction_mk_eq_forgetVertexMap _ hu) z).symm.trans
        (hu z)

/-- The bijection of components acts as `forgetVertexMap`. -/
private theorem forgetVertexEquiv_apply (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v)
    (w₁ : (C.forget e₁).V) :
    forgetVertexEquiv h w₁ = forgetVertexMap (fun v ↦ (h v).2) w₁ :=
  rfl

/-- Each point `⟨w₁, z⟩` of the normalization of `C.forget e₁` and its image `⟨w₂, z⟩` under the
bijection of components are the images under the two contraction maps of one point of `C`. -/
private theorem exists_contraction_eq_mk_and_contraction_eq_mk
    (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v) (w₁ : (C.forget e₁).V)
    (z : OnePoint ℂ) :
    ∃ y : GluedCurve C.data, C.contraction e₁ y = Quotient.mk _ ⟨w₁, z⟩ ∧
      C.contraction e₂ y = Quotient.mk _ ⟨forgetVertexEquiv h w₁, z⟩ := by
  obtain ⟨u, hu⟩ := exists_contraction_mk_eq e₁ w₁
  rw [forgetVertexEquiv_apply]
  exact ⟨_, hu z, contraction_mk_eq_forgetVertexMap _ hu z⟩

/-- The isomorphism of nodal curves between the two forgotten trees: the identity of the sphere of
each component, over the bijection of components. -/
private noncomputable def forgetNodalIso
    (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v) :
    NodalGluing.Iso 𝓘(ℂ) ∞ (C.forget e₁).data (C.forget e₂).data where
  toDiffeomorph := Diffeomorph.sigmaCongr (forgetVertexEquiv h) fun _ ↦
    Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞
  flagRel_apply_iff' x y := by
    obtain ⟨w, z⟩ := x
    obtain ⟨w', z'⟩ := y
    obtain ⟨p, hp₁, hp₂⟩ := exists_contraction_eq_mk_and_contraction_eq_mk h w z
    obtain ⟨q, hq₁, hq₂⟩ := exists_contraction_eq_mk_and_contraction_eq_mk h w' z'
    rw [flagRel_iff_mk_eq_and_ne, flagRel_iff_mk_eq_and_ne]
    refine and_congr ?_ (EquivLike.injective _).ne_iff
    simp only [Diffeomorph.sigmaCongr_apply, Diffeomorph.coe_refl, id]
    rw [← hp₁, ← hp₂, ← hq₁, ← hq₂]
    exact (contraction_eq_contraction_iff_of_isContractedBy_iff h).symm

/-- `forgetNodalIso` is the identity of the sphere of each component, in coordinates. -/
private theorem forgetNodalIso_apply (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v)
    (x : Σ _ : (C.forget e₁).V, OnePoint ℂ) :
    forgetNodalIso h x = ⟨forgetVertexEquiv h x.1, x.2⟩ :=
  Diffeomorph.sigmaCongr_apply _ _ x

/-- The map of glued curves of `forgetNodalIso` sends the image of a point under the first
contraction map to its image under the second. -/
private theorem forgetNodalIso_gluedCurveHomeomorph_contraction
    (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v) (x : GluedCurve C.data) :
    (forgetNodalIso h).gluedCurveHomeomorph (C.contraction e₁ x) = C.contraction e₂ x := by
  obtain ⟨⟨w, z⟩, hx⟩ := Quotient.exists_rep (C.contraction e₁ x)
  obtain ⟨y, hy₁, hy₂⟩ := exists_contraction_eq_mk_and_contraction_eq_mk h w z
  rw [← hx, NodalGluing.Iso.gluedCurveHomeomorph_mk, forgetNodalIso_apply, ← hy₂]
  exact (contraction_eq_contraction_iff_of_isContractedBy_iff h).1 (hy₁.trans hx)

/-- `forgetNodalIso` carries the mark of `a₁ l` of `C.forget e₁` to the mark of `a₂ l` of
`C.forget e₂`, when `a₁.trans e₁ = a₂.trans e₂`. -/
private theorem forgetNodalIso_marking_point
    (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v) {L₀ : Type*} {a₁ : L₀ ↪ L₁}
    {a₂ : L₀ ↪ L₂} (ha : a₁.trans e₁ = a₂.trans e₂) (l : L₀) :
    forgetNodalIso h ((C.forget e₁).marking.point (a₁ l)) =
      (C.forget e₂).marking.point (a₂ l) := by
  refine (eq_of_mk_eq_of_notMem_flagPointSet
    ((C.forget e₂).marking.point_notMem_flagPointSet (a₂ l)) ?_).symm
  have hl := DFunLike.congr_fun ha l
  simp only [Function.Embedding.trans_apply] at hl
  rw [← NodalGluing.Iso.gluedCurveHomeomorph_mk, ← contraction_mk_marking_point,
    ← contraction_mk_marking_point, forgetNodalIso_gluedCurveHomeomorph_contraction, hl]

/-- **Forgetting marks along embeddings that collapse the same components.** Let `e₁ : L₁ ↪ L`
and `e₂ : L₂ ↪ L` be embeddings of labels that collapse the same components of `C`, and let
`a₁ : L₀ ↪ L₁` and `a₂ : L₀ ↪ L₂` be embeddings with `a₁.trans e₁ = a₂.trans e₂`, so that each
label of `L₀` names the same mark of `C` on both sides. Then the trees `C.forget e₁` and
`C.forget e₂`, with their marks of the labels of `L₀`, are isomorphic, by an isomorphism whose map
of glued curves sends `C.contraction e₁ x` to `C.contraction e₂ x` for every point `x` of the
glued curve of `C`. -/
theorem exists_iso_reindex_forget_of_isContractedBy_iff
    (h : ∀ v, C.IsContractedBy e₁ v ↔ C.IsContractedBy e₂ v) {L₀ : Type*} (a₁ : L₀ ↪ L₁)
    (a₂ : L₀ ↪ L₂) (ha : a₁.trans e₁ = a₂.trans e₂) :
    ∃ f : ((C.forget e₁).reindex a₁).Iso ((C.forget e₂).reindex a₂),
      ∀ x, f.toIso.gluedCurveHomeomorph (C.contraction e₁ x) = C.contraction e₂ x := by
  have hmark (l : L₀) : forgetNodalIso h (((C.forget e₁).reindex a₁).marking.point l) =
      ((C.forget e₂).reindex a₂).marking.point l := by
    rw [marking_point_reindex, marking_point_reindex]
    exact forgetNodalIso_marking_point h ha l
  have hf := Iso.toIso_mk' (C := (C.forget e₁).reindex a₁) (C' := (C.forget e₂).reindex a₂)
    (forgetNodalIso h) hmark
  refine ⟨Iso.mk' (forgetNodalIso h) hmark, fun x ↦ ?_⟩
  rw [hf]
  exact forgetNodalIso_gluedCurveHomeomorph_contraction h x

end TreeCurve

end SymplecticGeometry.StableCurve

end
