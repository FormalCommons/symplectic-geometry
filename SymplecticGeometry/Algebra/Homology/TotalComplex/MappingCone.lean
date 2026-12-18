/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import TauCeti.Algebra.Homology.TotalComplex.MappingCone
public import TauCeti.CategoryTheory.Exact.HomologicalComplex

/-!
# Naturality of the total mapping-cone comparison

Tau Ceti's `HomologicalComplex₂.totalMappingConeIso` identifies the mapping cone of the total
map of a morphism `ψ : K ⟶ L` of double complexes indexed by `ℤ × ℤ` with the total complex of
the horizontal mapping cone of `ψ`. This file shows that this comparison is natural for
commutative squares: `HomologicalComplex₂.mappingCone_map_comp_totalMappingConeIso_hom`
says that it intertwines the map of mapping cones `CochainComplex.mappingCone.map` induced on the
total maps with the total of the map induced on the horizontal mapping cones, and
`HomologicalComplex₂.totalMappingConeIso_inv_comp_mappingCone_map` says the same for the inverse.

The proof tests both sides on the two summands of the mapping cone of the total map
(`CochainComplex.mappingCone.ext_from`, `HomologicalComplex₂.total.hom_ext`), where Tau Ceti's
`HomologicalComplex₂.totalMappingConeIso_inr` and
`HomologicalComplex₂.totalMappingConeIso_ι_inl` compute the comparison.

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

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L K' L' : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  (ψ : K ⟶ L) (ψ' : K' ⟶ L') (α : K ⟶ K') (β : L ⟶ L') (comm : ψ ≫ β = α ≫ ψ')
  [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]
  [K'.HasTotal (ComplexShape.up ℤ)] [L'.HasTotal (ComplexShape.up ℤ)]
  [HasTotal (mappingCone ψ) (ComplexShape.up ℤ)] [HasTotal (mappingCone ψ') (ComplexShape.up ℤ)]

/-- The comparison `totalMappingConeIso` is natural for commutative squares: the map of mapping
cones induced by the totals of `α` and `β` corresponds to the total of the map of horizontal
mapping cones induced by `α` and `β`. -/
@[reassoc]
lemma mappingCone_map_comp_totalMappingConeIso_hom :
    mappingCone.map (total.map ψ _) (total.map ψ' _) (total.map α _) (total.map β _)
        (by rw [← total.map_comp, comm, total.map_comp]) ≫ (totalMappingConeIso ψ').hom =
      (totalMappingConeIso ψ).hom ≫ total.map (mappingCone.map ψ ψ' α β comm) _ := by
  -- Mathlib states no component lemmas for `mappingCone.map`, so the proof unfolds it to
  -- `mappingCone.desc` and uses the lemmas of the latter.
  ext n
  apply mappingCone.ext_from _ (n + 1) n rfl
  · apply total.hom_ext
    intro p q h
    obtain ⟨p, rfl⟩ : ∃ p', p' + 1 = p := ⟨p - 1, by omega⟩
    simp only [HomologicalComplex.comp_f, mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      totalMappingConeIso_ι_inl_assoc ψ (p + 1) p q n rfl h]
    rw [HomComplex.Cochain.comp_v _ _ (zero_add _) (n + 1) (n + 1) n (add_zero _) (by omega),
      HomComplex.Cochain.ofHom_v, Category.assoc, ιTotal_map_assoc,
      totalMappingConeIso_ι_inl ψ' (p + 1) p q n rfl, ιTotal_map,
      ← HomologicalComplex.comp_f_assoc ((mappingCone.inl ψ).v _ _ _), mappingCone.inl_v_desc_f,
      HomComplex.Cochain.comp_v _ _ (zero_add _) (p + 1) (p + 1) p (add_zero _) (by omega),
      HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f_assoc]
  · simp only [← HomologicalComplex.comp_f, Category.assoc, mappingCone.map,
      mappingCone.inr_desc_assoc, mappingCone.inr_desc, totalMappingConeIso_inr_assoc,
      totalMappingConeIso_inr, ← total.map_comp]

/-- The inverse of `totalMappingConeIso` is natural for commutative squares: it intertwines the
total of the map of horizontal mapping cones induced by `α` and `β` with the map of mapping cones
induced by the totals of `α` and `β`. -/
@[reassoc]
lemma totalMappingConeIso_inv_comp_mappingCone_map :
    (totalMappingConeIso ψ).inv ≫
        mappingCone.map (total.map ψ _) (total.map ψ' _) (total.map α _) (total.map β _)
          (by rw [← total.map_comp, comm, total.map_comp]) =
      total.map (mappingCone.map ψ ψ' α β comm) _ ≫ (totalMappingConeIso ψ').inv := by
  rw [Iso.inv_comp_eq, ← mappingCone_map_comp_totalMappingConeIso_hom_assoc, Iso.hom_inv_id,
    Category.comp_id]

end HomologicalComplex₂

end
