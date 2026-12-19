/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.ToPresheaf
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Restriction maps of the presheaf of a K-presheaf along cofinal compact sets

For a K-presheaf `F` on `X`, the sections of `F.toPresheaf` over an open set `U` are the limit of
the values of `F` on the compact subsets of `U` (`TopCat.KPresheaf.isLimitKRestrictCone`). If a
monotone family `K : ι → Compacts X`, indexed by a directed order, lies in `U` and is cofinal
among the compact subsets of `U`, this limit may be computed over `ι` alone, since the inclusion
of `ι` is then a final functor (`Monotone.final_functor_iff`), and its opposite an initial one
(`CategoryTheory.Functor.Initial.isLimitWhiskerEquiv`).

The main result, `TopCat.KPresheaf.isIso_toPresheaf_map_of_cofinal`, compares two open sets
`V ≤ U` with such families `L` and `K` over the same `ι`, paired by `L i ≤ K i`. If each
restriction `F(K i) ⟶ F(L i)` is an isomorphism, these form a natural isomorphism of the diagrams
over `ιᵒᵖ`, so the induced map of limits, which is the restriction map
`F.toPresheaf(U) ⟶ F.toPresheaf(V)`, is an isomorphism. The transition maps `F(K j) ⟶ F(K i)`
need not be isomorphisms.

This serves to compare sections of a sheaf of local homology over a half-ball at a
boundary point with its sections over the trace of that half-ball on the interior, a step in the
proof of Lemma A.6.4 of Pardon's paper (Lemma A.6.3 of arXiv:1309.2370v4).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1 (the presheaf of a K-presheaf) and
  Lemma A.6.4.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.KPresheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} [HasLimitsOfSize.{w, w} C]

/-- Let `V ≤ U` be open sets, and let `K L : ι → Compacts X` be monotone families over a directed
order, with `K i ⊆ U` cofinal among the compact subsets of `U`, `L i ⊆ V` cofinal among the
compact subsets of `V`, and `L i ≤ K i`. If every restriction map `F(K i) ⟶ F(L i)` of the
K-presheaf `F` is an isomorphism, then so is the restriction map `F.toPresheaf(U) ⟶
F.toPresheaf(V)`. -/
theorem isIso_toPresheaf_map_of_cofinal (F : KPresheaf C X) {U V : Opens X} (hVU : V ≤ U)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {K L : ι → Compacts X} (hK : Monotone K)
    (hL : Monotone L) (hKU : ∀ i, (K i : Set X) ⊆ U)
    (hKc : ∀ M : Compacts X, (M : Set X) ⊆ U → ∃ i, M ≤ K i) (hLV : ∀ i, (L i : Set X) ⊆ V)
    (hLc : ∀ M : Compacts X, (M : Set X) ⊆ V → ∃ i, M ≤ L i) (hLK : ∀ i, L i ≤ K i)
    (hiso : ∀ i, IsIso (F.map (homOfLE (hLK i)).op)) :
    IsIso (F.toPresheaf.map (homOfLE hVU).op) := by
  have hK' : Monotone fun i ↦ (⟨K i, hKU i⟩ : U.compactsInside) := fun _ _ h ↦ hK h
  have hL' : Monotone fun i ↦ (⟨L i, hLV i⟩ : V.compactsInside) := fun _ _ h ↦ hL h
  have : hK'.functor.Final := hK'.final_functor_iff.2 fun M ↦ hKc M.val M.property
  have : hL'.functor.Final := hL'.final_functor_iff.2 fun M ↦ hLc M.val M.property
  -- Both limits may be computed over `ιᵒᵖ`.
  let P := (Functor.Initial.isLimitWhiskerEquiv hK'.functor.op _).symm (F.isLimitKRestrictCone U)
  let Q := (Functor.Initial.isLimitWhiskerEquiv hL'.functor.op _).symm (F.isLimitKRestrictCone V)
  -- The restrictions `F(K i) ⟶ F(L i)` form a natural isomorphism of the diagrams over `ιᵒᵖ`.
  let w : hK'.functor.op ⋙ F.compactsInsideDiagram U ≅
      hL'.functor.op ⋙ F.compactsInsideDiagram V :=
    NatIso.ofComponents (fun i ↦ asIso (F.map (homOfLE (hLK i.unop)).op)) fun _ ↦ by
      -- Both sides are `F.map` of a morphism of the preorder `(Compacts X)ᵒᵖ`.
      simp only [Functor.comp_map, asIso_hom, ← F.map_comp]
      congr 1
  have h : (P.conePointsIsoOfNatIso Q w).hom = F.toPresheaf.map (homOfLE hVU).op := by
    refine Q.hom_ext fun i ↦ ?_
    rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
    simp only [Cone.whisker_π, Functor.whiskerLeft_app,
      kRestrictCone_π_app, Functor.op_obj, Monotone.functor_obj, w, NatIso.ofComponents_hom_app,
      asIso_hom, toPresheaf_map, Quiver.Hom.unop_op]
    exact (F.kRestrict_map U _ _).trans (F.toPresheaf_map_kRestrict (homOfLE hVU) _ _).symm
  rw [← h]
  exact Iso.isIso_hom _

end TopCat.KPresheaf

end
