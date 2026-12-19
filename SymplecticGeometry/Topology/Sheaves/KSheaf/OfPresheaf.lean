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
`CategoryTheory.Functor.Final.isIso_of_isColimit`.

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
  refine Functor.Final.isIso_of_isColimit S.ι (P.isColimitToKPresheafObjCocone K)
    (Q.isColimitToKPresheafObjCocone K)
    (Functor.whiskerLeft (Set.subtypeVal_monotone K.openNhds).functor.op φ) _ (fun W ↦ ?_)
    fun W ↦ hφ _ W.property
  rw [toKPresheafObjCocone_ι_app, toKPresheafObjCocone_ι_app, Functor.whiskerLeft_app]
  exact ι_toKPresheafFunctorMapApp φ W.unop

end TopCat.Presheaf
