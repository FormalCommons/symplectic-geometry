/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.Sheaves.KSheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Yoneda
import TauCeti.Topology.Sets.Compacts
import TauCeti.Topology.Sheaves.KSheaf.Basic
import TauCeti.Topology.Sheaves.KSheaf.Gluing

/-!
# Gluing morphisms into a K-sheaf along an open cover

Let `G` be a K-presheaf of types on a Hausdorff space `X` that meets the first two K-sheaf axioms,
and let `U` be a family of open subsets of `X`. As every compact set `K` covered by `U` lies under a
finite union of compact sets each inside one member of `U`, Tau Ceti's finite gluing
(`TopCat.KPresheaf.eq_of_forall_map_eq_of_finset` and
`TopCat.KPresheaf.exists_forall_map_eq_of_finset`) shows that an element of `G(K)` is the same as a
family of elements of `G(L)`, for the compact sets `L ⊆ K` lying in a single member of `U`,
compatible under restriction (`TopCat.KPresheaf.eq_of_forall_map_eq_of_subset_iUnion` and
`TopCat.KPresheaf.existsUnique_forall_map_eq_of_subset_iUnion`). These two statements and their
proofs adapt Tau Ceti's `TopCat.KPresheaf.IsKSheaf.eq_of_forall_map_eq_types` and
`TopCat.KPresheaf.IsKSheaf.existsUnique_forall_map_eq_types`
(`TauCeti/Topology/Sheaves/KSheaf/ToPresheaf.lean`), which assume all three K-sheaf axioms; here
only the first two are assumed, and the family is given only on the compact subsets of `K`.

For a K-sheaf `Q` with values in any category `C` and an object `W` of `C`, the K-presheaf of
types `M ↦ (W ⟶ Q(M))` meets the first two K-sheaf axioms, so a morphism `W ⟶ Q(K)` is the same as
a compatible family of morphisms `W ⟶ Q(L)` over those `L`
(`TopCat.KPresheaf.IsKSheaf.hom_ext_of_forall_comp_map_eq` and
`TopCat.KPresheaf.IsKSheaf.existsUnique_forall_comp_map_eq`).

When `U` covers `X`, this glues morphisms of K-presheaves: for a K-presheaf `P`, morphisms
`P(K) ⟶ Q(K)` given for the compact sets `K` inside each `U i`, natural in `K` within each `U i`
and independent of `i`, are the components of a unique morphism `P ⟶ Q`
(`TopCat.KPresheaf.IsKSheaf.glueHom`, `TopCat.KPresheaf.IsKSheaf.glueHom_app` and
`TopCat.KPresheaf.IsKSheaf.hom_ext_of_isOpenCover`). No local compactness is used.

## Main definitions

* `TopCat.KPresheaf.IsKSheaf.glueHom`: the morphism `P ⟶ Q` into a K-sheaf glued from morphisms
  given on the compact subsets of the members of an open cover.

## Main results

* `TopCat.KPresheaf.existsUnique_forall_map_eq_of_subset_iUnion`: on a compact set covered by `U`,
  compatible sections on the compact subsets lying in single members of `U` glue uniquely.
* `TopCat.KPresheaf.IsKSheaf.glueHom_app`: the glued morphism restricts to the given ones.
* `TopCat.KPresheaf.IsKSheaf.hom_ext_of_isOpenCover`: two morphisms into a K-sheaf that agree on
  the compact subsets of each member of an open cover are equal.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Definition A.1.4 and Lemma A.1.8.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.KPresheaf

section types

variable {X : TopCat.{w}} [T2Space X] {G : KPresheaf (Type v) X}
  (hG₀ : Nonempty (IsTerminal (G.obj (op ⊥))))
  (hG : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
    IsPullback (G.map (opHomOfLE h.le₂₄)) (G.map (opHomOfLE h.le₃₄)) (G.map (opHomOfLE h.le₁₂))
      (G.map (opHomOfLE h.le₁₃)))
  {ι : Type*} {U : ι → Opens X}

include hG₀ hG

/-- **Locality on compact sets.** Let `G` be a K-presheaf of types on a Hausdorff space that meets
the first two K-sheaf axioms, and let `K` be a compact set covered by a family `U` of open sets.
Two elements of `G(K)` are equal if their restrictions to every compact subset of `K` lying in a
single member of `U` are. -/
theorem eq_of_forall_map_eq_of_subset_iUnion {K : Compacts X}
    (hK : (K : Set X) ⊆ ⋃ i, (U i : Set X)) {y y' : G.obj (op K)}
    (h : ∀ (L : Compacts X) (hLK : L ≤ K), (∃ i, (L : Set X) ⊆ U i) →
      G.map (opHomOfLE hLK) y = G.map (opHomOfLE hLK) y') :
    y = y' := by
  obtain ⟨t, L, hLU, hKL⟩ := Compacts.exists_finset_le_sup_of_subset_iUnion hK
  exact eq_of_forall_map_eq_of_finset hG₀ hG L t hKL
    fun i _ M hM hMi ↦ h M hM ⟨i, (SetLike.coe_subset_coe.2 hMi).trans (hLU i)⟩

/-- **Gluing on compact sets.** Let `G` be a K-presheaf of types on a Hausdorff space that meets the
first two K-sheaf axioms, let `U` be a family of open sets and let `K` be a compact set covered by
`U`. A family of elements of `G(L)`, for the compact sets `L ⊆ K` lying in a single member of `U`,
compatible under restriction, is the family of restrictions of a unique element of `G(K)`. -/
theorem existsUnique_forall_map_eq_of_subset_iUnion {K : Compacts X}
    (hK : (K : Set X) ⊆ ⋃ i, (U i : Set X))
    (x : ∀ (L : Compacts X), L ≤ K → (∃ i, (L : Set X) ⊆ U i) → G.obj (op L))
    (hx : ∀ (L M : Compacts X) (hLK : L ≤ K) (hMK : M ≤ K) (hL : ∃ i, (L : Set X) ⊆ U i)
      (hM : ∃ i, (M : Set X) ⊆ U i) (h : M ≤ L), G.map (opHomOfLE h) (x L hLK hL) = x M hMK hM) :
    ∃! y : G.obj (op K), ∀ (L : Compacts X) (h : L ≤ K) (hL : ∃ i, (L : Set X) ⊆ U i),
      G.map (opHomOfLE h) y = x L h hL := by
  obtain ⟨t, L, hLU, hKL⟩ := Compacts.exists_finset_le_sup_of_subset_iUnion hK
  -- glue over the finite cover of `K` by the compact sets `K ⊓ L i`, each in a member of `U`
  let L' (i : ι) : Compacts X := K ⊓ L i
  have hL'U (i : ι) (M : Compacts X) (hM : M ≤ L' i) : ∃ i, (M : Set X) ⊆ U i :=
    ⟨i, (SetLike.coe_subset_coe.2 (hM.trans inf_le_right)).trans (hLU i)⟩
  have hKL' : K ≤ t.sup L' := by
    rw [← Finset.sup_inf_distrib_left]
    exact le_inf le_rfl hKL
  obtain ⟨y, hy⟩ := exists_forall_map_eq_of_finset hG₀ hG L'
    (fun i ↦ x (L' i) inf_le_left (hL'U i _ le_rfl))
    (fun i j M hi hj ↦ (hx _ _ _ (hi.trans inf_le_left) _ (hL'U i M hi) hi).trans
      (hx _ _ _ _ _ _ hj).symm) t hKL'
  -- `y` restricts to `x M` on every compact `M ⊆ K` in a member of `U`, as both sides restrict to
  -- the values of `x` on the compact subsets of `M` in a single `L' i`.
  have hyx (M : Compacts X) (hM : M ≤ K) (hMU : ∃ i, (M : Set X) ⊆ U i) :
      G.map (opHomOfLE hM) y = x M hM hMU :=
    eq_of_forall_map_eq_of_finset hG₀ hG L' t (hM.trans hKL') fun i hi N hN hNi ↦ by
      rw [map_opHomOfLE_comp_map_opHomOfLE_apply, hy i hi N (hN.trans hM) hNi,
        hx _ _ _ (hN.trans hM) _ (hL'U i N hNi), hx _ _ _ (hN.trans hM) _ (hL'U i N hNi)]
  exact ⟨y, hyx, fun y' hy' ↦ eq_of_forall_map_eq_of_subset_iUnion hG₀ hG hK fun M h hM ↦
    (hy' M h hM).trans (hyx M h hM).symm⟩

end types

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} [T2Space X] {Q : KPresheaf C X}
  {ι : Type*} {U : ι → Opens X}

/-- **Locality on compact sets for morphisms.** Let `Q` be a K-sheaf on a Hausdorff space and let
`K` be a compact set covered by a family `U` of open sets. Two morphisms `W ⟶ Q(K)` are equal if
their composites with the restrictions to every compact subset of `K` lying in a single member of
`U` are. -/
theorem IsKSheaf.hom_ext_of_forall_comp_map_eq (hQ : Q.IsKSheaf) {K : Compacts X}
    (hK : (K : Set X) ⊆ ⋃ i, (U i : Set X)) {W : C} {f g : W ⟶ Q.obj (op K)}
    (h : ∀ (L : Compacts X) (hLK : L ≤ K), (∃ i, (L : Set X) ⊆ U i) →
      f ≫ Q.map (opHomOfLE hLK) = g ≫ Q.map (opHomOfLE hLK)) :
    f = g :=
  eq_of_forall_map_eq_of_subset_iUnion (G := Q ⋙ coyoneda.obj (op W))
    ⟨hQ.nonempty_isTerminal.some.isTerminalObj (coyoneda.obj (op W))⟩
    (fun h ↦ (hQ.isPullback h).map (coyoneda.obj (op W))) hK h

/-- **Gluing on compact sets for morphisms.** Let `Q` be a K-sheaf on a Hausdorff space, let `U` be
a family of open sets and let `K` be a compact set covered by `U`. A family of morphisms
`W ⟶ Q(L)`, for the compact sets `L ⊆ K` lying in a single member of `U`, compatible under
restriction, is the family of composites of a unique morphism `W ⟶ Q(K)` with the restrictions. -/
theorem IsKSheaf.existsUnique_forall_comp_map_eq (hQ : Q.IsKSheaf) {K : Compacts X}
    (hK : (K : Set X) ⊆ ⋃ i, (U i : Set X)) {W : C}
    (x : ∀ (L : Compacts X), L ≤ K → (∃ i, (L : Set X) ⊆ U i) → (W ⟶ Q.obj (op L)))
    (hx : ∀ (L M : Compacts X) (hLK : L ≤ K) (hMK : M ≤ K) (hL : ∃ i, (L : Set X) ⊆ U i)
      (hM : ∃ i, (M : Set X) ⊆ U i) (h : M ≤ L), x L hLK hL ≫ Q.map (opHomOfLE h) = x M hMK hM) :
    ∃! y : W ⟶ Q.obj (op K), ∀ (L : Compacts X) (h : L ≤ K) (hL : ∃ i, (L : Set X) ⊆ U i),
      y ≫ Q.map (opHomOfLE h) = x L h hL :=
  existsUnique_forall_map_eq_of_subset_iUnion (G := Q ⋙ coyoneda.obj (op W))
    ⟨hQ.nonempty_isTerminal.some.isTerminalObj (coyoneda.obj (op W))⟩
    (fun h ↦ (hQ.isPullback h).map (coyoneda.obj (op W))) hK x hx

variable {P : KPresheaf C X}

section glueHom

variable (hQ : Q.IsKSheaf) (hU : IsOpenCover U)
  (φ : ∀ (i : ι) (K : Compacts X), (K : Set X) ⊆ U i → (P.obj (op K) ⟶ Q.obj (op K)))
  (hφ : ∀ (i : ι) (K L : Compacts X) (hK : (K : Set X) ⊆ U i) (h : L ≤ K),
    P.map (opHomOfLE h) ≫ φ i L ((SetLike.coe_subset_coe.2 h).trans hK) =
      φ i K hK ≫ Q.map (opHomOfLE h))
  (hφ' : ∀ (i j : ι) (K : Compacts X) (hi : (K : Set X) ⊆ U i) (hj : (K : Set X) ⊆ U j),
    φ i K hi = φ j K hj)

include hQ hU hφ hφ'

/-- For every compact set `K` there is a morphism `P(K) ⟶ Q(K)` whose composite with the
restriction to each compact `L ⊆ K` inside some `U i` is the restriction of `P` followed by
`φ i L`. -/
private theorem exists_glueHom_app (K : Compacts X) :
    ∃ y : P.obj (op K) ⟶ Q.obj (op K), ∀ (i : ι) (L : Compacts X) (h : L ≤ K)
      (hL : (L : Set X) ⊆ U i), y ≫ Q.map (opHomOfLE h) = P.map (opHomOfLE h) ≫ φ i L hL := by
  have hK : (K : Set X) ⊆ ⋃ i, (U i : Set X) := by simp [hU.iSup_set_eq_univ]
  obtain ⟨y, hy, -⟩ := hQ.existsUnique_forall_comp_map_eq hK
    (fun L h hL ↦ P.map (opHomOfLE h) ≫ φ hL.choose L hL.choose_spec) <| by
      intro L M hLK hMK hL hM h
      rw [Category.assoc, ← hφ, ← Category.assoc, map_opHomOfLE_comp_map_opHomOfLE,
        hφ' _ hM.choose]
  exact ⟨y, fun i L h hL ↦ by rw [hy L h ⟨i, hL⟩, hφ' _ i]⟩

/-- **Gluing morphisms into a K-sheaf.** Let `Q` be a K-sheaf on a Hausdorff space `X`, let `P` be
a K-presheaf and let `U` be an open cover of `X`. Morphisms `φ i K : P(K) ⟶ Q(K)`, for the compact
sets `K ⊆ U i`, that commute with the restrictions between compact subsets of each `U i` and do not
depend on `i`, are the components of a morphism `P ⟶ Q` (`IsKSheaf.glueHom_app`), and of a unique
one (`IsKSheaf.hom_ext_of_isOpenCover`). -/
noncomputable def IsKSheaf.glueHom : P ⟶ Q where
  app K := (exists_glueHom_app hQ hU φ hφ hφ' K.unop).choose
  naturality K L f := by
    have hLK := leOfHom f.unop
    have hK : (L.unop : Set X) ⊆ ⋃ i, (U i : Set X) := by simp [hU.iSup_set_eq_univ]
    refine hQ.hom_ext_of_forall_comp_map_eq hK fun M hM ⟨i, hMi⟩ ↦ ?_
    have hf : f = opHomOfLE hLK := Subsingleton.elim _ _
    have h₁ := (exists_glueHom_app hQ hU φ hφ hφ' K.unop).choose_spec i M (hM.trans hLK) hMi
    have h₂ := (exists_glueHom_app hQ hU φ hφ hφ' L.unop).choose_spec i M hM hMi
    rw [hf, Category.assoc, h₂, ← Category.assoc, map_opHomOfLE_comp_map_opHomOfLE,
      Category.assoc, map_opHomOfLE_comp_map_opHomOfLE, h₁]

/-- The glued morphism `IsKSheaf.glueHom` has component `φ i K` on every compact set `K ⊆ U i`. -/
theorem IsKSheaf.glueHom_app (i : ι) (K : Compacts X) (hK : (K : Set X) ⊆ U i) :
    (hQ.glueHom hU φ hφ hφ').app (op K) = φ i K hK := by
  have := (exists_glueHom_app hQ hU φ hφ hφ' K).choose_spec i K le_rfl hK
  rwa [map_opHomOfLE_refl, map_opHomOfLE_refl, Category.comp_id, Category.id_comp] at this

end glueHom

/-- Two morphisms of K-presheaves into a K-sheaf on a Hausdorff space are equal if they agree on
the compact subsets of each member of an open cover. -/
theorem IsKSheaf.hom_ext_of_isOpenCover (hQ : Q.IsKSheaf) (hU : IsOpenCover U) {τ τ' : P ⟶ Q}
    (h : ∀ (i : ι) (K : Compacts X), (K : Set X) ⊆ U i → τ.app (op K) = τ'.app (op K)) :
    τ = τ' := by
  ext K
  have hK : (K.unop : Set X) ⊆ ⋃ i, (U i : Set X) := by simp [hU.iSup_set_eq_univ]
  refine hQ.hom_ext_of_forall_comp_map_eq hK fun L hLK ⟨i, hL⟩ ↦ ?_
  rw [← τ.naturality, ← τ'.naturality, h i L hL]

end TopCat.KPresheaf
