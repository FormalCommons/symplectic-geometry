/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.KPresheaf
import TauCeti.Topology.Sheaves.KSheaf.OfPresheaf

/-!
# Local isomorphisms of presheaves on compact sets

The value of the K-presheaf `P.toKPresheaf` of a presheaf `P` on a compact set `K` is the colimit
of the values of `P` on the open neighbourhoods of `K`. When `K` lies in an open set `V`, the
neighbourhoods inside `V` suffice, as `W ⊓ V` is one for every neighbourhood `W`. So a morphism of
presheaves that is an isomorphism on every open subset of `V` is an isomorphism on the values of
the K-presheaves on every compact subset of `V`
(`TopCat.Presheaf.isIso_toKPresheafFunctorMapApp_of_le`).

## Main results

* `TopCat.Presheaf.isIso_toKPresheafFunctorMapApp_of_le`: a morphism of presheaves that is an
  isomorphism on the open subsets of `V` induces isomorphisms on the values on compact subsets of
  `V`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Definition A.1.6.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.Presheaf

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C] {X : TopCat.{w}}

/-- A morphism of presheaves `φ : P ⟶ Q` that is an isomorphism on every open subset of an open set
`V` is an isomorphism on the values of the K-presheaves on every compact subset of `V`. -/
theorem isIso_toKPresheafFunctorMapApp_of_le {P Q : Presheaf C X} (φ : P ⟶ Q) {V : Opens X}
    (hφ : ∀ W : Opens X, W ≤ V → IsIso (φ.app (op W))) {K : Compacts X}
    (hK : (K : Set X) ⊆ V) : IsIso (toKPresheafFunctorMapApp φ K) := by
  -- the inverse sends the germ of `t ∈ Q(W)` to the germ of `φ⁻¹ (t|_{W ⊓ V})`
  let ψ (W : Opens X) : Q.obj (op W) ⟶ P.obj (op (W ⊓ V)) :=
    have := hφ (W ⊓ V) inf_le_right
    Q.map (homOfLE inf_le_left).op ≫ inv (φ.app (op (W ⊓ V)))
  have hψ {W W' : Opens X} (i : W ⟶ W') :
      Q.map i.op ≫ ψ W = ψ W' ≫ P.map (homOfLE (inf_le_inf_right V i.le)).op := by
    have := hφ (W ⊓ V) inf_le_right
    have := hφ (W' ⊓ V) inf_le_right
    have key : inv (φ.app (op (W' ⊓ V))) ≫ P.map (homOfLE (inf_le_inf_right V i.le)).op =
        Q.map (homOfLE (inf_le_inf_right V i.le)).op ≫ inv (φ.app (op (W ⊓ V))) := by
      rw [IsIso.inv_comp_eq, ← φ.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
    simp only [ψ, Category.assoc, key, ← Q.map_comp_assoc]
    rfl
  let c : Cocone (openNhdsDiagram Q K) :=
    { pt := P.toKPresheaf.obj (op K)
      ι :=
        { app W := ψ W.unop.val ≫ P.kGerm K _ (Set.subset_inter W.unop.property hK)
          naturality W W' i := by
            dsimp
            rw [Category.comp_id, reassoc_of% (hψ _), kGerm_res] } }
  have hc (W : Opens X) (hW : (K : Set X) ⊆ W) :
      Q.kGerm K W hW ≫ (Q.isColimitToKPresheafObjCocone K).desc c =
        ψ W ≫ P.kGerm K _ (Set.subset_inter hW hK) :=
    Q.toKPresheafObj_ι_desc c ⟨W, hW⟩
  refine ⟨(Q.isColimitToKPresheafObjCocone K).desc c, ?_, ?_⟩
  · refine P.toKPresheaf_hom_ext fun W hW ↦ ?_
    have := hφ (W ⊓ V) inf_le_right
    rw [kGerm_toKPresheafFunctorMapApp_assoc, hc]
    simp only [ψ, Category.assoc, ← φ.naturality_assoc, IsIso.hom_inv_id_assoc, kGerm_res]
    exact (Category.comp_id _).symm
  · refine Q.toKPresheaf_hom_ext fun W hW ↦ ?_
    have := hφ (W ⊓ V) inf_le_right
    rw [reassoc_of% (hc W hW)]
    simp only [ψ, Category.assoc, kGerm_toKPresheafFunctorMapApp, IsIso.inv_hom_id_assoc,
      kGerm_res]
    exact (Category.comp_id _).symm

end TopCat.Presheaf
