/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.ToPresheaf
import TauCeti.CategoryTheory.Limits.Final

/-!
# Restriction maps of the presheaf of a K-presheaf along cofinal compact sets

For a K-presheaf `F` on `X`, the sections of `F.toPresheaf` over an open set `U` are the limit of
the values of `F` on the compact subsets of `U` (`TopCat.KPresheaf.isLimitKRestrictCone`). If a
monotone family `K : ι → Compacts X`, indexed by a directed order, lies in `U` and is cofinal
among the compact subsets of `U`, this limit may be computed over `ι` alone, by Tau Ceti's
`CategoryTheory.Limits.IsLimit.whiskerOfCofinal`. This gives the limit cone
`TopCat.KPresheaf.isLimitKRestrictConeOfCofinal`, and with it
`TopCat.KPresheaf.toPresheaf_hom_ext_of_cofinal`: morphisms into `F.toPresheaf(U)` that agree after
the components on every `K i` are equal.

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

/-- If a monotone family `K : ι → Compacts X` over a directed order lies in the open set `U` and is
cofinal among the compact subsets of `U`, then the cone of components `F.kRestrictCone U`,
restricted to the compact sets `K i`, is still a limit cone: the value of `F.toPresheaf` on `U` is
the limit of the values `F(K i)`. -/
noncomputable def isLimitKRestrictConeOfCofinal (F : KPresheaf C X) (U : Opens X) {ι : Type*}
    [Preorder ι] [IsDirectedOrder ι] {K : ι → Compacts X} (hK : Monotone K)
    (hKU : ∀ i, (K i : Set X) ⊆ U) (hKc : ∀ M : Compacts X, (M : Set X) ⊆ U → ∃ i, M ≤ K i) :
    IsLimit (Cone.whisker (Monotone.functor (f := fun i ↦ (⟨K i, hKU i⟩ : U.compactsInside))
      fun _ _ h ↦ hK h).op (F.kRestrictCone U)) :=
  (F.isLimitKRestrictCone U).whiskerOfCofinal ⟨fun i ↦ ⟨K i, hKU i⟩, fun _ _ h ↦ hK h⟩
    fun M ↦ hKc M.val M.property

/-- Morphisms into the value of `F.toPresheaf` on `U` are equal if they agree after the components
on the members of a monotone family of compact subsets of `U`, over a directed order, that is
cofinal among the compact subsets of `U`. -/
theorem toPresheaf_hom_ext_of_cofinal (F : KPresheaf C X) {U : Opens X} {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] {K : ι → Compacts X} (hK : Monotone K) (hKU : ∀ i, (K i : Set X) ⊆ U)
    (hKc : ∀ M : Compacts X, (M : Set X) ⊆ U → ∃ i, M ≤ K i) {Z : C}
    {f g : Z ⟶ F.toPresheaf.obj (op U)}
    (h : ∀ i, f ≫ F.kRestrict U (K i) (hKU i) = g ≫ F.kRestrict U (K i) (hKU i)) :
    f = g :=
  (F.isLimitKRestrictConeOfCofinal U hK hKU hKc).hom_ext fun i ↦ h i.unop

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
  -- Both limits may be computed over `ιᵒᵖ`.
  let P := F.isLimitKRestrictConeOfCofinal U hK hKU hKc
  let Q := F.isLimitKRestrictConeOfCofinal V hL hLV hLc
  -- The restrictions `F(K i) ⟶ F(L i)` form a natural isomorphism of the diagrams over `ιᵒᵖ`.
  let w : hK'.functor.op ⋙ F.compactsInsideDiagram U ≅
      hL'.functor.op ⋙ F.compactsInsideDiagram V :=
    NatIso.ofComponents (fun i ↦ asIso (F.map (homOfLE (hLK i.unop)).op)) fun _ ↦ by
      -- Both sides are `F.map` of a morphism of the preorder `(Compacts X)ᵒᵖ`.
      simp only [Functor.comp_map, asIso_hom, ← F.map_comp]
      congr 1
  have h : (P.conePointsIsoOfNatIso Q w).hom = F.toPresheaf.map (homOfLE hVU).op := by
    refine F.toPresheaf_hom_ext_of_cofinal hL hLV hLc fun i ↦ ?_
    refine (P.conePointsIsoOfNatIso_hom_comp Q w (op i)).trans ?_
    simp only [Cone.whisker_π, Functor.whiskerLeft_app,
      kRestrictCone_π_app, Functor.op_obj, Monotone.functor_obj, w, NatIso.ofComponents_hom_app,
      asIso_hom, toPresheaf_map, Quiver.Hom.unop_op]
    exact (F.kRestrict_map U _ _).trans (F.toPresheaf_map_kRestrict (homOfLE hVU) _ _).symm
  rw [← h]
  exact Iso.isIso_hom _

end TopCat.KPresheaf

end
