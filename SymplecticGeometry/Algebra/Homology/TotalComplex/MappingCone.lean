/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import TauCeti.Algebra.Homology.TotalComplex.MappingCone
public import TauCeti.CategoryTheory.Exact.HomologicalComplex
import SymplecticGeometry.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Naturality of the total mapping-cone comparison

Tau Ceti's `HomologicalComplex₂.totalMappingConeIso` identifies the mapping cone of the total
map of a morphism `ψ : K ⟶ L` of double complexes indexed by `ℤ × ℤ` with the total complex of
the horizontal mapping cone of `ψ`. This file shows that this comparison is natural for
commutative squares: `HomologicalComplex₂.totalMappingConeIso_hom_naturality`
says that it intertwines the map of mapping cones `CochainComplex.mappingCone.map` induced on the
total maps with the total of the map induced on the horizontal mapping cones, and
`HomologicalComplex₂.totalMappingConeIso_inv_naturality` says the same for the inverse.
The horizontal mapping cone has a total complex as soon as the source and the target of `ψ` have
one (`HomologicalComplex₂.hasTotal_mappingCone`), since its terms are binary biproducts of terms
of the two (`CategoryTheory.Limits.hasCoproduct_biprod`); the reindexing of the summands of `K`
follows Mathlib's `HasTotal` instance for `HomologicalComplex₂.shiftFunctor₁`. The file also
describes the inverse of the comparison on the summands of the total complex
(`HomologicalComplex₂.inl_v_f_ιTotal_totalMappingConeIso_inv_f`,
`HomologicalComplex₂.inr_f_f_ιTotal_totalMappingConeIso_inv_f`).

The proof tests both sides on the two summands of the mapping cone of the total map
(`CochainComplex.mappingCone.ext_from`, `HomologicalComplex₂.total.hom_ext`), where Tau Ceti's
`HomologicalComplex₂.totalMappingConeIso_inr` and
`HomologicalComplex₂.totalMappingConeIso_ι_inl` compute the comparison and Tau Ceti's
`CochainComplex.mappingCone.inl_v_map_f` computes the map of mapping cones.

The naturality serves to commute totals of double complexes, such as the flag totals that model
homotopy colimits over finite partially ordered sets [Pardon2016, Appendix A.7], with mapping
cones of maps between them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]
-/

public section

open CategoryTheory Limits CochainComplex

namespace HomologicalComplex₂

section

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (ψ : K ⟶ L)
  [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]

/-- The horizontal mapping cone of a morphism of double complexes indexed by `ℤ × ℤ` has a total
complex when its source and target have one: in degree `n`, the summands
`((K.X (p + 1)).X q) ⊞ ((L.X p).X q)` with `p + q = n` have the coproduct
`(K.total _).X (n + 1) ⊞ (L.total _).X n`. -/
instance hasTotal_mappingCone : HasTotal (mappingCone ψ) (ComplexShape.up ℤ) := fun n ↦ by
  let A : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n} → C := fun ⟨⟨p, q⟩, _⟩ ↦
    (K.X (p + 1)).X q
  let B : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n} → C := fun ⟨⟨p, q⟩, _⟩ ↦ (L.X p).X q
  -- the summands of `A` are those of `K.total` in degree `n + 1`, reindexed by `p ↦ p + 1`
  let e : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n} ≃
      ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n + 1} :=
    { toFun := fun ⟨⟨p, q⟩, h⟩ ↦ ⟨(p + 1, q), by
        simp only [Set.mem_preimage, ComplexShape.π_def, Set.mem_singleton_iff] at h ⊢
        omega⟩
      invFun := fun ⟨⟨p, q⟩, h⟩ ↦ ⟨(p - 1, q), by
        simp only [Set.mem_preimage, ComplexShape.π_def, Set.mem_singleton_iff] at h ⊢
        omega⟩
      left_inv := fun ⟨⟨p, q⟩, h⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨p, q⟩, h⟩ ↦ by ext <;> simp }
  have : HasCoproduct A :=
    hasCoproduct_of_equiv_of_iso
      (K.toGradedObject.mapObjFun (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) (n + 1)) _ e
      fun ⟨⟨_, _⟩, _⟩ ↦ Iso.refl _
  have : HasCoproduct B := inferInstanceAs (HasCoproduct (L.toGradedObject.mapObjFun _ n))
  have := hasCoproduct_biprod A B
  exact hasCoproduct_of_equiv_of_iso (fun x ↦ A x ⊞ B x) _ (Equiv.refl _) fun ⟨⟨p, q⟩, _⟩ ↦
    (HomologicalComplex.eval C _ q).mapIso
        (HomologicalComplex.homotopyCofiber.XIsoBiprod ψ p (p + 1) rfl) ≪≫
      (HomologicalComplex.eval C _ q).mapBiprod _ _

end


variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L K' L' : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  (ψ : K ⟶ L) (ψ' : K' ⟶ L') (α : K ⟶ K') (β : L ⟶ L') (comm : ψ ≫ β = α ≫ ψ')
  [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]
  [K'.HasTotal (ComplexShape.up ℤ)] [L'.HasTotal (ComplexShape.up ℤ)]

/-- The comparison `totalMappingConeIso` is natural for commutative squares: the map of mapping
cones induced by the totals of `α` and `β` corresponds to the total of the map of horizontal
mapping cones induced by `α` and `β`. -/
@[reassoc]
lemma totalMappingConeIso_hom_naturality :
    mappingCone.map (total.map ψ _) (total.map ψ' _) (total.map α _) (total.map β _)
        (by rw [← total.map_comp, comm, total.map_comp]) ≫ (totalMappingConeIso ψ').hom =
      (totalMappingConeIso ψ).hom ≫ total.map (mappingCone.map ψ ψ' α β comm) _ := by
  ext n
  apply mappingCone.ext_from _ (n + 1) n rfl
  · apply total.hom_ext
    intro p q h
    obtain ⟨p, rfl⟩ : ∃ p', p' + 1 = p := ⟨p - 1, by omega⟩
    simp only [HomologicalComplex.comp_f, mappingCone.inl_v_map_f_assoc, ιTotal_map_assoc,
      totalMappingConeIso_ι_inl ψ' (p + 1) p q n rfl h,
      totalMappingConeIso_ι_inl_assoc ψ (p + 1) p q n rfl h, ιTotal_map]
    rw [← HomologicalComplex.comp_f_assoc ((mappingCone.inl ψ).v _ _ _), mappingCone.inl_v_map_f,
      HomologicalComplex.comp_f_assoc]
  · simp only [mappingCone.map, ← HomologicalComplex.comp_f, Category.assoc,
      mappingCone.inr_desc_assoc, mappingCone.inr_desc, totalMappingConeIso_inr_assoc,
      totalMappingConeIso_inr, ← total.map_comp]

/-- The inverse of `totalMappingConeIso` is natural for commutative squares: it intertwines the
total of the map of horizontal mapping cones induced by `α` and `β` with the map of mapping cones
induced by the totals of `α` and `β`. -/
@[reassoc]
lemma totalMappingConeIso_inv_naturality :
    (totalMappingConeIso ψ).inv ≫
        mappingCone.map (total.map ψ _) (total.map ψ' _) (total.map α _) (total.map β _)
          (by rw [← total.map_comp, comm, total.map_comp]) =
      total.map (mappingCone.map ψ ψ' α β comm) _ ≫ (totalMappingConeIso ψ').inv := by
  rw [Iso.inv_comp_eq, ← totalMappingConeIso_hom_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

end HomologicalComplex₂

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C]
  {K L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (ψ : K ⟶ L)
  [HomologicalComplex.HasHomotopyCofiber ψ] [K.HasTotal (ComplexShape.up ℤ)]
  [L.HasTotal (ComplexShape.up ℤ)]
  [HasTotal (mappingCone ψ) (ComplexShape.up ℤ)]
  [HomologicalComplex.HasHomotopyCofiber (total.map ψ (ComplexShape.up ℤ))]

/-- The inverse of `totalMappingConeIso` sends the total of the horizontal inclusion `inr ψ` to
the inclusion `inr` of the total of `L` into the mapping cone of the total map. -/
@[reassoc (attr := simp)]
lemma total_map_inr_totalMappingConeIso_inv :
    total.map (mappingCone.inr ψ) (ComplexShape.up ℤ) ≫ (totalMappingConeIso ψ).inv =
      mappingCone.inr (total.map ψ (ComplexShape.up ℤ)) := by
  rw [Iso.comp_inv_eq, totalMappingConeIso_inr]

/-- On the summand `(L.X p).X q` of the total of the horizontal mapping cone, the inverse of
`totalMappingConeIso` is the inclusion of that summand of `L.total` followed by `inr`. -/
@[reassoc]
lemma inr_f_f_ιTotal_totalMappingConeIso_inv_f (p q n : ℤ) (h : p + q = n) :
    ((mappingCone.inr ψ).f p).f q ≫ ιTotal (mappingCone ψ) (ComplexShape.up ℤ) p q n h ≫
        (totalMappingConeIso ψ).inv.f n =
      L.ιTotal (ComplexShape.up ℤ) p q n h ≫
        (mappingCone.inr (total.map ψ (ComplexShape.up ℤ))).f n := by
  rw [← ιTotal_map_assoc, ← HomologicalComplex.comp_f, total_map_inr_totalMappingConeIso_inv]

/-- On the summand `(K.X p).X q` of the total of the horizontal mapping cone, through the
horizontal inclusion `inl ψ`, the inverse of `totalMappingConeIso` is the inclusion of that
summand of `K.total` followed by `inl`, without sign. -/
@[reassoc]
lemma inl_v_f_ιTotal_totalMappingConeIso_inv_f (p p' q n : ℤ) (hp : p' + 1 = p)
    (h : p + q = n + 1) :
    ((mappingCone.inl ψ).v p p' (by omega)).f q ≫
        ιTotal (mappingCone ψ) (ComplexShape.up ℤ) p' q n (by dsimp; omega) ≫
          (totalMappingConeIso ψ).inv.f n =
      K.ιTotal (ComplexShape.up ℤ) p q (n + 1) h ≫
        (mappingCone.inl (total.map ψ (ComplexShape.up ℤ))).v (n + 1) n (by omega) := by
  rw [← totalMappingConeIso_ι_inl_assoc ψ p p' q n hp h, ← HomologicalComplex.comp_f,
    Iso.hom_inv_id, HomologicalComplex.id_f, Category.comp_id]

end HomologicalComplex₂

end
