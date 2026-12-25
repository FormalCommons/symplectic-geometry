/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

/-!
# Reindexing the partial virtual complexes along the virtual dimension

Let `𝒜` be an implicit atlas, through its core `TauCeti.ImplicitAtlas.Core`, let `B` be a finite
set of indices and `m_B = dim E_B`. The partial virtual complex `R_IJ` of virtual dimension `d` is
the complex of invariant chains of the deformation pairs, placed in the cochain degrees
`d + m_B - •`, so the virtual dimension enters only through the grading. For `d + n = d'`, the
complex formed in dimension `d'` is the shift by `-n` of the one formed in dimension `d`,
interval by interval and compatibly with the weighted interval arrows.

* `TauCeti.ImplicitAtlas.Core.partialVirtualComplexReindexIso`: the isomorphism of K-presheaves
  `R_IJ^(d') ≅ R_IJ^d[-n]`, the reindexing of the invariant chains
  `TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso` on the deformation pairs. In cochain
  degree `q` it carries the sign `(-1)^(n (q - n))` of that reindexing.
* `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`: the same isomorphisms as an
  isomorphism of interval diagrams from the partial virtual diagram of dimension `d'` to that of
  dimension `d` followed by the shift by `-n` on each value.

Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso` compares the flag totals of the
two diagrams instead, through `TauCeti.ImplicitAtlas.Core.partialVirtualChainDiagramIso` on the
diagrams in chain degrees; the isomorphisms here stay in cochain degrees on each interval.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  and 4.2.6 (the partial virtual complexes and their interval arrows).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]
  (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (k : Type u) [CommRing k]

/-- **Reindexing a partial virtual complex along the virtual dimension.** For `I ⊆ J ⊆ B` and
`d + n = d'`, the partial virtual complex `R_IJ` formed in the virtual dimension `d'` is the shift
`R_IJ[-n]` of the one formed in dimension `d`, as K-presheaves: on each compact set `K` both are
the invariant chains of the deformation pair of `K`, and the isomorphism is the reindexing
`invariantChainsFunctorReindexIso` of these chains, which in cochain degree `q` carries the sign
`(-1)^(n (q - n))` (`invariantChainsFunctorReindexIso_hom_app_f`). -/
def partialVirtualComplexReindexIso (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {d d' : ℤ}
    (n : ℤ) (h : d + n = d') :
    𝒜.partialVirtualComplex k d' I hJB ≅
      𝒜.partialVirtualComplex k d I hJB ⋙
        shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n) :=
  Functor.isoWhiskerLeft (𝒜.deformationPairPresheaf I hJB)
    (invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring))

/-- The component at `K` of the reindexing of a partial virtual complex is the reindexing of the
invariant chains of the deformation pair of `K`. -/
theorem partialVirtualComplexReindexIso_hom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.partialVirtualComplexReindexIso k I hJB n h).hom.app K =
      (invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).hom.app
        ((𝒜.deformationPairPresheaf I hJB).obj K) :=
  (rfl)

/-- The component at `K` of the inverse of the reindexing of a partial virtual complex is the
inverse of the reindexing of the invariant chains of the deformation pair of `K`. -/
theorem partialVirtualComplexReindexIso_inv_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.partialVirtualComplexReindexIso k I hJB n h).inv.app K =
      (invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).inv.app
        ((𝒜.deformationPairPresheaf I hJB).obj K) :=
  (rfl)

variable {𝒜 k}

/-- **The reindexing commutes with the comparisons of partial virtual complexes**, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B` and `d + n = d'`: both comparisons are induced by the comparison of the
deformation pairs, and the reindexing of the invariant chains is natural in the pair. -/
@[reassoc]
theorem partialVirtualComplexMap_comp_partialVirtualComplexReindexIso_hom
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    𝒜.partialVirtualComplexMap k d' hII' hI'J' hJ'J hJB ≫
        (𝒜.partialVirtualComplexReindexIso k I' (hJ'J.trans hJB) n h).hom =
      (𝒜.partialVirtualComplexReindexIso k I hJB n h).hom ≫
        Functor.whiskerRight (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    partialVirtualComplexMap_app, partialVirtualComplexMap_app,
    partialVirtualComplexReindexIso_hom_app, partialVirtualComplexReindexIso_hom_app]
  exact (invariantChainsFunctorReindexIso ρ k B n _).hom.naturality
    (𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K.unop)

variable (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The reindexing commutes with the interval arrows**, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B` and
`d + n = d'`: the interval arrows in the two dimensions carry the same weight `|Γ_(J ∖ J')|⁻¹`,
which the shift preserves, and their comparisons commute with the reindexing
(`partialVirtualComplexMap_comp_partialVirtualComplexReindexIso_hom`). -/
@[reassoc]
theorem partialVirtualComplexArrow_comp_partialVirtualComplexReindexIso_hom
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    𝒜.partialVirtualComplexArrow k hΓ d' hII' hI'J' hJ'J hJB ≫
        (𝒜.partialVirtualComplexReindexIso k I' (hJ'J.trans hJB) n h).hom =
      (𝒜.partialVirtualComplexReindexIso k I hJB n h).hom ≫
        Functor.whiskerRight (𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)) := by
  ext K : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, partialVirtualComplexArrow_def,
    NatTrans.app_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  exact congrArg _ (NatTrans.congr_app
    (partialVirtualComplexMap_comp_partialVirtualComplexReindexIso_hom hII' hI'J' hJ'J hJB n h) K)

variable (𝒜 k)

/-- **Reindexing the partial virtual diagram along the virtual dimension.** For a finite set `B`
of indices and `d + n = d'`, the interval diagram of partial virtual complexes formed in the
virtual dimension `d'` is isomorphic to the one formed in dimension `d` followed by the shift by
`-n` on each value: on each interval `I ⊆ J` the isomorphism is
`partialVirtualComplexReindexIso`, which commutes with the weighted interval arrows
(`partialVirtualComplexArrow_comp_partialVirtualComplexReindexIso_hom`). -/
def partialVirtualDiagramReindexIso (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    𝒜.partialVirtualDiagram k hΓ d' B ≅
      𝒜.partialVirtualDiagram k hΓ d B ⋙
        (Functor.whiskeringRight _ _ _).obj
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)) :=
  NatIso.ofComponents
    (fun x ↦ 𝒜.partialVirtualComplexReindexIso k x.unop.fst.val x.unop.snd.property n h)
    fun _ ↦ partialVirtualComplexArrow_comp_partialVirtualComplexReindexIso_hom hΓ _ _ _ _ n h

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The component of the reindexing of the partial virtual diagram at an interval `I ⊆ J` is the
reindexing of the partial virtual complex `R_IJ`. -/
theorem partialVirtualDiagramReindexIso_hom_app (B : Finset A) {d d' : ℤ} (n : ℤ)
    (h : d + n = d') (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒜.partialVirtualComplex k d' x.unop.fst.val x.unop.snd.property ⟶
        𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property ⋙
          shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n))
      ((𝒜.partialVirtualDiagramReindexIso k hΓ B n h).hom.app x)
      (𝒜.partialVirtualComplexReindexIso k x.unop.fst.val x.unop.snd.property n h).hom :=
  (rfl)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The component of the inverse of the reindexing of the partial virtual diagram at an interval
`I ⊆ J` is the inverse of the reindexing of the partial virtual complex `R_IJ`. -/
theorem partialVirtualDiagramReindexIso_inv_app (B : Finset A) {d d' : ℤ} (n : ℤ)
    (h : d + n = d') (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property ⋙
          shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n) ⟶
        𝒜.partialVirtualComplex k d' x.unop.fst.val x.unop.snd.property)
      ((𝒜.partialVirtualDiagramReindexIso k hΓ B n h).inv.app x)
      (𝒜.partialVirtualComplexReindexIso k x.unop.fst.val x.unop.snd.property n h).inv :=
  (rfl)

end TauCeti.ImplicitAtlas.Core
