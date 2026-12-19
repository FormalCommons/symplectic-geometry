/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.KPresheaf
import Mathlib.CategoryTheory.Filtered.Final
import SymplecticGeometry.CategoryTheory.Limits.Final

/-!
# Local isomorphisms of presheaves on compact sets

The value of the K-presheaf `P.toKPresheaf` of a presheaf `P` on a compact set `K` is the colimit
of the values of `P` on the open neighbourhoods of `K`. When `K` lies in an open set `V`, the
neighbourhoods inside `V` suffice, as `W ⊓ V` is one for every neighbourhood `W`: they form a
final subdiagram. So a morphism of presheaves that is an isomorphism on every open subset of `V`
is an isomorphism on the values of the K-presheaves on every compact subset of `V`
(`TopCat.Presheaf.isIso_toKPresheafFunctorMapApp_of_le`), by
`CategoryTheory.Functor.Final.isIso_colimMap`.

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
  -- the open neighbourhoods of `K` inside `V` are final among all of them, as `W ⊓ V` is one
  let S : ObjectProperty (K.openNhds)ᵒᵖ := fun W ↦ W.unop.val ≤ V
  have : S.ι.Final := by
    rw [ObjectProperty.final_ι_iff_of_isFilteredOrEmpty]
    intro W
    exact ⟨op ⟨W.unop.val ⊓ V, Set.subset_inter W.unop.property hK⟩, inf_le_right,
      ⟨(homOfLE (show (⟨W.unop.val ⊓ V, Set.subset_inter W.unop.property hK⟩ : K.openNhds) ≤
        W.unop from Subtype.coe_le_coe.mp inf_le_left)).op⟩⟩
  let β := Functor.whiskerLeft (Set.subtypeVal_monotone K.openNhds).functor.op φ
  have : IsIso (Functor.whiskerLeft S.ι β) :=
    have (W : S.FullSubcategory) : IsIso ((Functor.whiskerLeft S.ι β).app W) := hφ _ W.property
    NatIso.isIso_of_isIso_app _
  have := Functor.Final.isIso_colimMap S.ι β
  -- compare the values of the K-presheaves with the colimits of `colimit.isColimit`
  let eP := (P.isColimitToKPresheafObjCocone K).coconePointUniqueUpToIso (colimit.isColimit _)
  let eQ := (Q.isColimitToKPresheafObjCocone K).coconePointUniqueUpToIso (colimit.isColimit _)
  have e : toKPresheafFunctorMapApp φ K = eP.hom ≫ colimMap β ≫ eQ.inv := by
    refine P.toKPresheafObj_hom_ext _ _ fun W ↦ ?_
    have hP := IsColimit.comp_coconePointUniqueUpToIso_hom (P.isColimitToKPresheafObjCocone K)
      (colimit.isColimit _) (op W)
    have hQ := IsColimit.comp_coconePointUniqueUpToIso_hom (Q.isColimitToKPresheafObjCocone K)
      (colimit.isColimit _) (op W)
    rw [toKPresheafObjCocone_ι_app, colimit.cocone_ι] at hP hQ
    rw [ι_toKPresheafFunctorMapApp, reassoc_of% hP, ι_colimMap_assoc, ← hQ, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    simp [β]
  rw [e]
  infer_instance

end TopCat.Presheaf
