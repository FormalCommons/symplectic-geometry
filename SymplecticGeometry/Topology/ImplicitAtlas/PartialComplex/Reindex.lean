/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Shift
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Reindex
import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Additive

/-!
# Reindexing the partial virtual complexes along the virtual dimension

Let `𝒜` be an implicit atlas, through its core `TauCeti.ImplicitAtlas.Core`, let `B` be a finite
set of indices and `m_B = dim E_B`. The partial virtual complex `R_IJ` of virtual dimension `d` is
the complex of invariant chains of the deformation pairs, placed in the cochain degrees
`d + m_B - •`, so the virtual dimension enters only through the grading. For `d + n = d'`, the
complex formed in dimension `d'` is the shift by `-n` of the one formed in dimension `d`,
interval by interval and compatibly with the weighted interval arrows.

The file first completes Tau Ceti's component formula for the reindexing of the invariant chains
`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`: the formula for its inverse
(`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso_inv_app_f`), and the formulas in each
degree for a map of invariant chains induced by an equivariant map of pairs, followed by the
reindexing or preceded by its inverse
(`TauCeti.ImplicitAtlas.invariantChainsFunctor_map_comp_invariantChainsFunctorReindexIso_hom_app_f`,
`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso_inv_app_comp_invariantChainsFunctor_map_f`).

* `TauCeti.ImplicitAtlas.Core.partialVirtualComplexReindexIso`: the isomorphism of K-presheaves
  `R_IJ^(d') ≅ R_IJ^d[-n]`, the reindexing of the invariant chains
  `TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso` on the deformation pairs. In cochain
  degree `q` it carries the sign `(-1)^(n (q - n))` of that reindexing.
* `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`: the same isomorphisms as an
  isomorphism of interval diagrams from the partial virtual diagram of dimension `d'` to that of
  dimension `d` followed by the shift by `-n` on each value.

Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso` compares the flag totals of the
two diagrams instead, through `TauCeti.ImplicitAtlas.Core.partialVirtualChainDiagramIso` on the
diagrams in chain degrees. The two are related as follows.

* `intervalDiagramRestrictionMap_partialVirtualDiagramReindexIso_hom_comp`:
  read in chain degrees and followed by `TopCat.KPresheaf.intervalDiagramRestrictionShiftIso`, the
  reindexing of the diagram is `(-1)^(n (d + m_B))` times `partialVirtualChainDiagramIso`.
* `TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso_hom_eq`: Tau Ceti's reindexing of the
  virtual complex is `(-1)^(n d)` times the map of flag totals of
  `partialVirtualDiagramReindexIso` followed by the comparison
  `TopCat.KPresheaf.intervalDiagramTotalShiftIso` of the flag total with the shift.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  and 4.2.6 (the partial virtual complexes and their interval arrows).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas

section InvariantChains

open Limits

variable {A : Type u} {Γ : A → Type u} [∀ α, Group (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α))
  (k : Type u) [CommRing k] (B : Finset A)

/-- In the degree `q = n' - i`, the inverse of the reindexing of the invariant chains of a pair
`P` is `(-1)^(d (q - d))` times the composite of the identifications of both terms with the
invariant chains of dimension `i`, the reverse of `invariantChainsFunctorReindexIso_hom_app_f`. -/
theorem invariantChainsFunctorReindexIso_inv_app_f {n n' : ℤ} (d : ℤ) (h : n + d = n')
    (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE n').f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE n).f i = q + -d) :
    ((invariantChainsFunctorReindexIso ρ k B d h).inv.app P).f q =
      (d * (q - d)).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq').hom ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq).inv) := by
  -- The component is the inverse of that of the reindexing, and the sign squares to `1`.
  refine Iso.inv_ext (f := (HomologicalComplex.eval _ _ q).mapIso
    ((invariantChainsFunctorReindexIso ρ k B d h).app P)) ?_
  rw [Functor.mapIso_hom, HomologicalComplex.eval_map, Iso.app_hom,
    invariantChainsFunctorReindexIso_hom_app_f ρ k B d h P hq hq']
  have e : ((d * (q - d)).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq).hom ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq').inv)) ≫
      ((d * (q - d)).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq').hom ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq).inv)) = 𝟙 _ := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  -- The values of the invariant chains and of their shift are the extensions of the limits by
  -- definition (`invariantChainsFunctor_obj`), which `rw` cannot see through.
  exact e

/-- **The reindexing of the invariant chains after a map of pairs, in each degree.** For an
equivariant map of pairs `τ : P ⟶ Q`, in the degree `q = n' - i`, the map of invariant chains
induced by `τ` followed by the reindexing at `Q` is `(-1)^(d (q - d))` times the map of invariant
chains of dimension `i` induced by `τ`, read through the identifications of both terms with these
chains. -/
theorem invariantChainsFunctor_map_comp_invariantChainsFunctorReindexIso_hom_app_f {n n' : ℤ}
    (d : ℤ) (h : n + d = n') {P Q : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}} (τ : P ⟶ Q)
    {i : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n').f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE n).f i = q + -d) :
    ((invariantChainsFunctor ρ k B n').map τ ≫
        (invariantChainsFunctorReindexIso ρ k B d h).hom.app Q).f q =
      (d * (q - d)).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq).hom ≫
          (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B) τ)).f i ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) Q)).extendXIso
            _ hq').inv) := by
  rw [HomologicalComplex.comp_f, invariantChainsFunctor_map,
    HomologicalComplex.extendMap_f _ _ hq,
    invariantChainsFunctorReindexIso_hom_app_f ρ k B d h Q hq hq']
  refine (Linear.comp_units_smul _ _ _).trans (congrArg _ ?_)
  -- The values of the invariant chains are the extensions of the limits by definition
  -- (`invariantChainsFunctor_obj`), which `rw` cannot see through.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))))

/-- **The inverse reindexing of the invariant chains before a map of pairs, in each degree.** For
an equivariant map of pairs `τ : P ⟶ Q`, in the degree `q = n' - i`, the inverse of the
reindexing at `P` followed by the map of invariant chains induced by `τ` is `(-1)^(d (q - d))`
times the map of invariant chains of dimension `i` induced by `τ`, read through the
identifications of both terms with these chains. -/
theorem invariantChainsFunctorReindexIso_inv_app_comp_invariantChainsFunctor_map_f {n n' : ℤ}
    (d : ℤ) (h : n + d = n') {P Q : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}} (τ : P ⟶ Q)
    {i : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE n').f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE n).f i = q + -d) :
    ((invariantChainsFunctorReindexIso ρ k B d h).inv.app P ≫
        (invariantChainsFunctor ρ k B n').map τ).f q =
      (d * (q - d)).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq').hom ≫
          (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B) τ)).f i ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) Q)).extendXIso
            _ hq).inv) := by
  rw [HomologicalComplex.comp_f, invariantChainsFunctor_map,
    HomologicalComplex.extendMap_f _ _ hq,
    invariantChainsFunctorReindexIso_inv_app_f ρ k B d h P hq hq']
  refine (Linear.units_smul_comp _ _ _).trans (congrArg _ ?_)
  -- The values of the invariant chains are the extensions of the limits by definition
  -- (`invariantChainsFunctor_obj`), which `rw` cannot see through.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))

end InvariantChains

end TauCeti.ImplicitAtlas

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

/-- **The reindexing of the partial virtual diagram, read in chain degrees.** For `d + n = d'`,
reading the reindexing of the partial virtual diagram in the chain degrees `d' + m_B - •`, and then
the comparison `TopCat.KPresheaf.intervalDiagramRestrictionShiftIso` of the shifted diagram with
the diagram of dimension `d` read in the degrees `d + m_B - •`, gives `(-1)^(n (d + m_B))` times
Tau Ceti's identification `partialVirtualChainDiagramIso` of the two diagrams in chain degrees. -/
theorem intervalDiagramRestrictionMap_partialVirtualDiagramReindexIso_hom_comp (B : Finset A)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    TopCat.KPresheaf.intervalDiagramRestrictionMap (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (𝒜.partialVirtualDiagramReindexIso k hΓ B n h).hom ≫
      (TopCat.KPresheaf.intervalDiagramRestrictionShiftIso (𝒜.partialVirtualDiagram k hΓ d B) n
        (by rw [← h]; ring)).hom =
    (n * (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).negOnePow •
      (𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom := by
  ext K x : 4
  -- The component of the reindexing is `(-1)^n` times Tau Ceti's comparison of the extensions of
  -- the invariant chains `L` of the deformation pair of `K` along the two embeddings.
  have e : ((𝒜.partialVirtualDiagramReindexIso k hΓ B n h).hom.app x).app K =
      n.negOnePow • (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k) (-n)
        (n' := d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (n := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (by rw [← h]; ring)).hom.app (Limits.limit (TopPair.diagonalChainAction
          (partialVirtualCoefficients ρ k B)
          ((𝒜.deformationPairPresheaf x.unop.fst.val x.unop.snd.property).obj K))) :=
    (congrArg (NatTrans.app · K) (partialVirtualDiagramReindexIso_hom_app 𝒜 k hΓ B n h x)).trans
      ((partialVirtualComplexReindexIso_hom_app 𝒜 k _ _ n h K).trans
        (invariantChainsFunctorReindexIso_hom_app ρ k B n _ _))
  have hsign : (n * (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).negOnePow =
      n.negOnePow * (n * (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).negOnePow := by
    rw [← h, show n * (d + n + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) =
      n * (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) + n * n by ring, Int.negOnePow_add,
      Int.negOnePow_mul_self, mul_left_comm, Int.units_mul_self, mul_one]
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.app_units_zsmul, NatTrans.app_units_zsmul,
    TopCat.KPresheaf.intervalDiagramRestrictionMap_app_app,
    TopCat.KPresheaf.intervalDiagramRestrictionShiftIso_hom_app_app,
    partialVirtualChainDiagramIso_hom_app_app, hsign]
  -- On any chain complex `L`, the comparison of the extensions carries the sign `(-1)^n` of the
  -- reindexing of invariant chains, and is then computed by
  -- `restrictionMap_extendFunctorEmbeddingUpIntLEIsoShift_hom_app_comp`.
  have key : ∀ L : ChainComplex (ModuleCat.{u} k) ℕ,
      HomologicalComplex.restrictionMap (n.negOnePow •
          (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k) (-n)
            (n' := d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (n := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
            (by rw [← h]; ring)).hom.app L)
          (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≫
        (CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso (ModuleCat.{u} k) n
          (by rw [← h]; ring)).hom.app
          (L.extend (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))) =
      (n.negOnePow * (n * (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).negOnePow) •
        ((ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
            (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app L ≫
          (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
            (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).inv.app L) := by
    intro L
    rw [← ComplexShape.Embedding.restrictionFunctor_map, Units.smul_def, Functor.map_zsmul,
      ComplexShape.Embedding.restrictionFunctor_map, Preadditive.zsmul_comp, ← Units.smul_def,
      CochainComplex.restrictionMap_extendFunctorEmbeddingUpIntLEIsoShift_hom_app_comp, smul_smul]
  -- The source of the component is by definition that of `e`, so `e` is substituted by congruence.
  exact (congrArg (fun f ↦ HomologicalComplex.restrictionMap f
    (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≫ _) e).trans (key _)

/-- **The reindexing of the virtual complex is the flag total of the reindexing of the partial
virtual diagram.** For `d + n = d'`, Tau Ceti's reindexing `virtualComplexReindexIso` of the
virtual cochain complex is `(-1)^(n d)` times the map of flag totals, formed in the chain degrees
`d' + m_B - •`, of the reindexing `partialVirtualDiagramReindexIso` of the partial virtual
diagram, followed by the comparison `TopCat.KPresheaf.intervalDiagramTotalShiftIso` of the flag
total of the shifted diagram with the shift of the flag total. On the summand of a flag with
`p + 1` vertices in chain degree `j`, in the cochain degree `q = d' + m_B - p - j`, Tau Ceti's
reindexing carries the sign `(-1)^(n (q - d'))`, while the reindexing of the partial complexes
carries `(-1)^(n (d' + m_B - j - n))` and the comparison of the flag totals `(-1)^(n p)`; the
two differ by `(-1)^(n d)`. -/
theorem virtualComplexReindexIso_hom_eq (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    (𝒜.virtualComplexReindexIso k hΓ B n h).hom =
      (n * d).negOnePow • (TopCat.KPresheaf.intervalDiagramTotalMap
          (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (𝒜.partialVirtualDiagramReindexIso k hΓ B n h).hom ≫
        (TopCat.KPresheaf.intervalDiagramTotalShiftIso (𝒜.partialVirtualDiagram k hΓ d B) n
          (by rw [← h]; ring)).hom) := by
  ext K : 2
  have e := congrArg (fun f ↦ HomologicalComplex.extendMap (IntervalDiagram.totalMap (f.app K))
    (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))))
    (intervalDiagramRestrictionMap_partialVirtualDiagramReindexIso_hom_comp 𝒜 k hΓ B n h)
  rw [NatTrans.comp_app, IntervalDiagram.totalMap_comp, HomologicalComplex.extendMap_comp] at e
  have e' : HomologicalComplex.extendMap (IntervalDiagram.totalMap
        (((n * (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).negOnePow •
          (𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom).app K))
        (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) =
      ((n * (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).negOnePow : ℤ) •
        HomologicalComplex.extendMap (IntervalDiagram.totalMap
          ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom.app K))
          (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) := by
    rw [NatTrans.app_units_zsmul, Units.smul_def, IntervalDiagram.totalMap_zsmul,
      HomologicalComplex.extendMap_smul]
  have hsign : (n * d').negOnePow = (n * d).negOnePow *
      (n * (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).negOnePow *
        (n * (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add]
    exact (Int.negOnePow_eq_iff _ _).2
      ⟨-(n * d + n * ∑ α ∈ B, (finrank ℝ (E α) : ℤ)), by rw [← h]; ring⟩
  -- The composites are typed through the virtual complexes and the flag totals, which agree by
  -- definition, so the signs are collected in a statement about arbitrary objects.
  have gen : ∀ {P Q R Z : CochainComplex (ModuleCat.{u} k) ℤ} (a : P ⟶ Q) (b : Q ⟶ R)
      (y : P ⟶ R) (s : R ⟶ Z) (t ε v w : ℤˣ), a ≫ b = (v : ℤ) • y → t = ε * v * w →
      t • (y ≫ s) = ε • (a ≫ b ≫ (w • s)) := by
    intro P Q R Z a b y s t ε v w hab ht
    rw [reassoc_of% hab, ht, Linear.comp_units_smul, Preadditive.zsmul_comp, ← Units.smul_def,
      smul_smul, smul_smul, mul_right_comm]
  rw [virtualComplexReindexIso_hom_app, NatTrans.app_units_zsmul, NatTrans.comp_app,
    TopCat.KPresheaf.intervalDiagramTotalMap_app,
    TopCat.KPresheaf.intervalDiagramTotalShiftIso_hom_app]
  exact gen _ _ _ _ _ _ _ _ (e.trans e') hsign

end TauCeti.ImplicitAtlas.Core
