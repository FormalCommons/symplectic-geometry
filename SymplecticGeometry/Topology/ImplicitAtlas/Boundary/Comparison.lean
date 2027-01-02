/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Shift
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.AbsoluteDiagram
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Reindex
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Shift

/-!
# The sign and the interval diagram of Tau Ceti's boundary shift isomorphism

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `(X, ∂X)`, and let
`I ⊆ J ⊆ B` be finite sets of indices, `m_B = dim E_B`. Tau Ceti builds the boundary chains of
`𝒜` (Pardon, Definition 4.2.5) in two ways:

* `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplex` takes, on a compact set
  `K ⊆ X`, the partial virtual complex of the boundary atlas `𝒜.boundaryAtlas` at `K ∩ ∂X`:
  the invariant chains of the pair `(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X))` on the deformation space `D^∂` of
  the boundary atlas, in cochain degrees `(d - 1) + m_B - •`;
* `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex` takes the invariant chains of the
  pair `(∂ₓD, ∂ₓD ∖ Z_K)` on the physical boundary `∂ₓD ⊆ D_(I,J,B)`, in cochain degrees
  `d + m_B - •`.

Tau Ceti identifies the first with the shift by `1` of the second, as K-presheaves of cochain
complexes (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexShiftIso`, in
`TauCeti/Topology/ImplicitAtlas/Boundary/Shift.lean`), and shows that this isomorphism respects
the interval arrows and the inclusions of the boundary chains. This file adds statements about
it.

* `boundaryPartialVirtualComplexShiftIso_hom_app_f`: in cochain degree `q` the isomorphism is
  `(-1)^(q + 1)` times the map of invariant chains of dimension `d - 1 + m_B - q` induced by
  Tau Ceti's isomorphism of pairs `boundaryPairIso`. The sign is that of the reindexing
  (`invariantChainsFunctorReindexIso_hom_app_f`), which matches the differential of the shift,
  negated in Mathlib's convention, with that of the complex in the lower degrees.
* `boundaryPartialVirtualDiagramIso`: the isomorphism of interval diagrams from Tau Ceti's
  `boundaryPartialVirtualDiagram` to `boundaryPartialComplexDiagram` followed by the shift by `1`
  on each value, with components `boundaryPartialVirtualComplexShiftIso`. Under it and the
  reindexing of the partial virtual diagram from dimension `d - 1` to the shift by `1` of
  dimension `d` (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`), Tau Ceti's
  boundary chain maps `boundaryPartialVirtualDiagramι` are the shift by `1` of the inclusion of
  the boundary chains `boundaryPartialComplexDiagramInclusion`
  (`boundaryPartialVirtualDiagramι_comp_partialVirtualDiagramReindexIso_hom`). The square has no
  sign, as both reindexings are that of the invariant chains with shift `-1`.
* `boundaryPartialVirtualDiagramTotalIso`: the isomorphism, on flag totals, from the flag total of
  Tau Ceti's boundary diagram to the shift by `1` of the flag total of the diagram of boundary
  partial complexes, built from `boundaryPartialVirtualDiagramIso` and
  `TopCat.KPresheaf.intervalDiagramTotalShiftIso`. Under it, the shift by `1` of the map of flag
  totals of `boundaryPartialComplexDiagramInclusion` is `(-1)^d` times the map of flag totals of
  `boundaryPartialVirtualDiagramι` followed by Tau Ceti's reindexing `virtualComplexReindexIso`
  (`boundaryPartialVirtualDiagramTotalIso_hom_comp_whiskerRight_intervalDiagramTotalMap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  (the boundary partial complexes) and 4.2.6 (their interval arrows).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module Set Topology

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### The boundary partial complexes -/

section Complexes

variable (k : Type u) [CommRing k]

/-- **The sign of the isomorphism `N_IJ ≅ N'_IJ[1]` in each degree.** In the cochain degree
`q = (d - 1) + m_B - i`, the component at `K` of Tau Ceti's
`boundaryPartialVirtualComplexShiftIso` is `(-1)^(q + 1)` times the composite of the
identification of the term of degree `q` of `N_IJ(K)` with the invariant chains of dimension `i`
of `(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X))`, the map induced on them by Tau Ceti's isomorphism of pairs
`boundaryPairIso`, and the identification of the invariant chains of dimension `i` of
`(∂ₓD, ∂ₓD ∖ Z_K)` with the term of degree `q + 1` of `N'_IJ(K)`, which is the term of degree `q`
of its shift. As for Tau Ceti's `virtualComplexReindexIso_hom_app_f`, the sign is that of the
reindexing of the invariant chains (`invariantChainsFunctorReindexIso_hom_app_f`). -/
theorem boundaryPartialVirtualComplexShiftIso_hom_app_f (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q + 1) :
    ((𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).hom.app K).f q =
      (q + 1).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            (𝒜.boundaryAtlas.deformationPairFunctor I hJB
              (Subtype.val ⁻¹' (K.unop : Set X))))).extendXIso _ hq).hom ≫
          (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
            (𝒜.boundaryPairIso I hJB K).hom)).f i ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.boundaryPairPresheaf I hJB).obj K))).extendXIso _ hq').inv) := by
  rw [boundaryPartialVirtualComplexShiftIso_hom_app,
    invariantChainsFunctor_map_comp_invariantChainsFunctorReindexIso_hom_app_f ρ k B (-1) _ _ hq
      (by rw [hq', neg_neg]),
    neg_one_mul, Int.negOnePow_neg, sub_neg_eq_add]

end Complexes

/-! ### The interval diagrams -/

section Diagrams

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-- **The diagram of boundary partial complexes is the shift of Tau Ceti's boundary diagram**: for
a finite set `B` of indices, the isomorphism of interval diagrams from
`boundaryPartialVirtualDiagram`, the partial virtual complexes of the boundary atlas in dimension
`d - 1` pushed forward along `∂X ⊆ X`, to the diagram of boundary partial complexes
`boundaryPartialComplexDiagram` followed by the shift by `1` on each value. On each interval
`I ⊆ J` it is Tau Ceti's `boundaryPartialVirtualComplexShiftIso`, which commutes with the weighted
interval arrows
(`boundaryPartialVirtualComplexShiftIso_hom_app_comp_boundaryPartialComplexArrow_app`). -/
def boundaryPartialVirtualDiagramIso :
    𝒜.boundaryPartialVirtualDiagram k hΓ B ≅
      𝒜.boundaryPartialComplexDiagram k hΓ B ⋙
        (Functor.whiskeringRight _ _ _).obj
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) :=
  NatIso.ofComponents
    (fun x ↦ 𝒜.boundaryPartialVirtualComplexShiftIso k x.unop.fst.val x.unop.snd.property)
    fun f ↦ NatTrans.ext (funext fun K ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPartialVirtualDiagram_map_app]
      exact (boundaryPartialVirtualComplexShiftIso_hom_app_comp_boundaryPartialComplexArrow_app k
        hΓ _ _ _ _ K).symm)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The component of `boundaryPartialVirtualDiagramIso` at an interval `I ⊆ J` is the isomorphism
`N_IJ ≅ N'_IJ[1]` of Tau Ceti's `boundaryPartialVirtualComplexShiftIso`. -/
theorem boundaryPartialVirtualDiagramIso_hom_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒜.boundaryPartialVirtualComplex k x.unop.fst.val x.unop.snd.property ⟶
        𝒜.boundaryPartialComplex k x.unop.fst.val x.unop.snd.property ⋙
          shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))
      ((𝒜.boundaryPartialVirtualDiagramIso k hΓ B).hom.app x)
      (𝒜.boundaryPartialVirtualComplexShiftIso k x.unop.fst.val x.unop.snd.property).hom :=
  (rfl)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The component of the inverse of `boundaryPartialVirtualDiagramIso` at an interval `I ⊆ J` is
the inverse of the isomorphism `N_IJ ≅ N'_IJ[1]` of Tau Ceti's
`boundaryPartialVirtualComplexShiftIso`. -/
theorem boundaryPartialVirtualDiagramIso_inv_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒜.boundaryPartialComplex k x.unop.fst.val x.unop.snd.property ⋙
          shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ) ⟶
        𝒜.boundaryPartialVirtualComplex k x.unop.fst.val x.unop.snd.property)
      ((𝒜.boundaryPartialVirtualDiagramIso k hΓ B).inv.app x)
      (𝒜.boundaryPartialVirtualComplexShiftIso k x.unop.fst.val x.unop.snd.property).inv :=
  (rfl)

/-- **The boundary chain maps are the shifted inclusions of the boundary chains**, as maps of
interval diagrams: Tau Ceti's `boundaryPartialVirtualDiagramι`, into the partial virtual diagram
of dimension `d - 1`, followed by its reindexing to the shift by `1` of the partial virtual
diagram of dimension `d` (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`), is
`boundaryPartialVirtualDiagramIso` followed by the shift by `1` of the inclusion of the boundary
chains `boundaryPartialComplexDiagramInclusion`. The square holds without a sign. -/
@[reassoc]
theorem boundaryPartialVirtualDiagramι_comp_partialVirtualDiagramReindexIso_hom :
    𝒜.boundaryPartialVirtualDiagramι k hΓ B ≫
        (𝒜.partialVirtualDiagramReindexIso k hΓ B (-1) (sub_eq_add_neg d 1).symm).hom =
      (𝒜.boundaryPartialVirtualDiagramIso k hΓ B).hom ≫
        Functor.whiskerRight (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B)
          ((Functor.whiskeringRight _ _ _).obj
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))) := by
  refine NatTrans.ext (funext fun x ↦ NatTrans.ext (funext fun K ↦ ?_))
  simp only [NatTrans.comp_app, boundaryPartialVirtualDiagramι_app,
    partialVirtualDiagramReindexIso_hom_app, boundaryPartialVirtualDiagramIso_hom_app,
    Functor.whiskerRight_app, boundaryPartialComplexDiagramInclusion_app]
  -- `simp` leaves the components of the composites, typed at the values of the diagrams, so
  -- `NatTrans.comp_app` is applied as a term. The closing `exact` reads the shifted inclusion
  -- `((whiskeringRight _ _ _).obj _).map _` at `K` by unfolding: its category of compact sets is
  -- written through `TopCat.of X`, so `Functor.whiskeringRight_obj_map` does not rewrite it.
  refine (NatTrans.comp_app _ _ K).trans (Eq.trans ?_ (NatTrans.comp_app _ _ K).symm)
  rw [partialVirtualComplexReindexIso_hom_app]
  exact (boundaryPartialVirtualComplexShiftIso_hom_app_comp_boundaryPartialComplexInclusion_app
    (𝒜 := 𝒜) (I := x.unop.fst.val) k x.unop.snd.property K).symm

/-! ### The flag totals -/

/-- **The flag total of Tau Ceti's boundary diagram is the shift of that of the boundary partial
complexes**: for a finite set `B` of indices, the isomorphism of K-presheaves from the flag total,
formed at `d - 1 + m_B`, of `boundaryPartialVirtualDiagram` (the partial virtual complexes of the
boundary atlas in dimension `d - 1`, pushed forward along `∂X ⊆ X`) to the shift by `1` of the flag
total, formed at `d + m_B`, of `boundaryPartialComplexDiagram`. It is the map of flag totals of
`boundaryPartialVirtualDiagramIso`, followed by the commutation of flag totals with the shift
`TopCat.KPresheaf.intervalDiagramTotalShiftIso`, which is stated for the shift by `-(-1)`; the two
`eqToIso`s of `neg_neg` pass between the shift by `1` and by `-(-1)`. -/
def boundaryPartialVirtualDiagramTotalIso :
    TopCat.KPresheaf.intervalDiagramTotal (𝒜.boundaryPartialVirtualDiagram k hΓ B)
        (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ≅
      TopCat.KPresheaf.intervalDiagramTotal (𝒜.boundaryPartialComplexDiagram k hΓ B)
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⋙
        shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ) :=
  TopCat.KPresheaf.intervalDiagramTotalMapIso _
      (𝒜.boundaryPartialVirtualDiagramIso k hΓ B ≪≫
        Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso
          (eqToIso (congrArg (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ))
            (neg_neg (1 : ℤ)).symm)))) ≪≫
    TopCat.KPresheaf.intervalDiagramTotalShiftIso (𝒜.boundaryPartialComplexDiagram k hΓ B) (-1)
      (N := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (N' := d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
      (by ring) ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ))
      (neg_neg (1 : ℤ))))

/-- `boundaryPartialVirtualDiagramTotalIso` is the map of flag totals of
`boundaryPartialVirtualDiagramIso`, then `TopCat.KPresheaf.intervalDiagramTotalShiftIso`, with the
identities `eqToHom` between the shifts by `1` and by `-(-1)`. -/
theorem boundaryPartialVirtualDiagramTotalIso_hom :
    (𝒜.boundaryPartialVirtualDiagramTotalIso k hΓ B).hom =
      TopCat.KPresheaf.intervalDiagramTotalMap _
          ((𝒜.boundaryPartialVirtualDiagramIso k hΓ B).hom ≫
            Functor.whiskerLeft _ ((Functor.whiskeringRight _ _ _).map
              (eqToHom (congrArg (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ))
                (neg_neg (1 : ℤ)).symm)))) ≫
        (TopCat.KPresheaf.intervalDiagramTotalShiftIso (𝒜.boundaryPartialComplexDiagram k hΓ B)
          (-1) (N := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
          (N' := d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (by ring)).hom ≫
        Functor.whiskerLeft _ (eqToHom (congrArg
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ)) (neg_neg (1 : ℤ)))) := by
  rw [boundaryPartialVirtualDiagramTotalIso, Iso.trans_hom, Iso.trans_hom,
    TopCat.KPresheaf.intervalDiagramTotalMapIso_hom]
  rfl

open TopCat.KPresheaf in
/-- **The boundary chain map of the cone against Tau Ceti's boundary chain maps, on flag totals.**
For a finite set `B` of indices, `boundaryPartialVirtualDiagramTotalIso` followed by the shift by
`1` of the map of flag totals of the inclusion of the boundary chains
`boundaryPartialComplexDiagramInclusion` (the boundary chain map of the cone in
`absoluteVirtualComplexIsoMappingCone`) is `(-1)^d` times the map of flag totals of Tau Ceti's
boundary chain maps `boundaryPartialVirtualDiagramι`, into the virtual complex of virtual
dimension `d - 1`, followed by Tau Ceti's reindexing `virtualComplexReindexIso` to the shift by `1`
of the virtual complex of dimension `d`. The square of diagrams
(`boundaryPartialVirtualDiagramι_comp_partialVirtualDiagramReindexIso_hom`) has no sign; the sign
`(-1)^d` is the one between Tau Ceti's reindexing of the virtual complex and the flag total of the
reindexing of the partial virtual diagram (`virtualComplexReindexIso_hom_eq`). -/
@[reassoc]
theorem boundaryPartialVirtualDiagramTotalIso_hom_comp_whiskerRight_intervalDiagramTotalMap :
    (𝒜.boundaryPartialVirtualDiagramTotalIso k hΓ B).hom ≫
        Functor.whiskerRight (TopCat.KPresheaf.intervalDiagramTotalMap
            (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B))
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) =
      d.negOnePow • (TopCat.KPresheaf.intervalDiagramTotalMap _
          (𝒜.boundaryPartialVirtualDiagramι k hΓ B) ≫
        (𝒜.virtualComplexReindexIso k hΓ B (-1) (sub_eq_add_neg d 1).symm).hom) := by
  -- the shifts by `1` and by `-(-1)` agree by definition; the `eqToHom`s between them are
  -- identities, but are only removed where the terms around them are typed at the same shift
  have e₁ : eqToHom (congrArg (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ))
      (neg_neg (1 : ℤ)).symm) = 𝟙 (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) :=
    eqToHom_refl _ _
  have e₂ : eqToHom (congrArg (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ))
      (neg_neg (1 : ℤ))) = 𝟙 (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-(-1) : ℤ)) :=
    eqToHom_refl _ _
  -- the square on flag totals, with every term at the shift by `-(-1)` of
  -- `intervalDiagramTotalShiftIso`
  have h : TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒜.boundaryPartialVirtualDiagramι k hΓ B) ≫
      TopCat.KPresheaf.intervalDiagramTotalMap (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (𝒜.partialVirtualDiagramReindexIso k hΓ B (-1) (sub_eq_add_neg d 1).symm).hom ≫
      (TopCat.KPresheaf.intervalDiagramTotalShiftIso (𝒜.partialVirtualDiagram k hΓ d B) (-1)
        (N := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (N' := d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (by ring)).hom =
      TopCat.KPresheaf.intervalDiagramTotalMap _
          ((𝒜.boundaryPartialVirtualDiagramIso k hΓ B).hom ≫
            Functor.whiskerLeft _ ((Functor.whiskeringRight _ _ _).map
              (eqToHom (congrArg (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ))
                (neg_neg (1 : ℤ)).symm)))) ≫
        (TopCat.KPresheaf.intervalDiagramTotalShiftIso (𝒜.boundaryPartialComplexDiagram k hΓ B)
          (-1) (N := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
          (N' := d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (by ring)).hom ≫
        Functor.whiskerRight (TopCat.KPresheaf.intervalDiagramTotalMap
            (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B))
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-(-1) : ℤ)) := by
    rw [← intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalShiftIso_hom,
      ← TopCat.KPresheaf.intervalDiagramTotalMap_comp_assoc,
      ← TopCat.KPresheaf.intervalDiagramTotalMap_comp_assoc, Category.assoc,
      Functor.whiskerLeft_comp_whiskerRight, e₁,
      boundaryPartialVirtualDiagramι_comp_partialVirtualDiagramReindexIso_hom,
      CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
    -- the two sides differ by the identity `𝟙` of the shift by `1`, typed at the shift by `-(-1)`
    rfl
  have hsign : ∀ {P Q R : TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)}
      (a : P ⟶ Q) (b : Q ⟶ R), d.negOnePow • (a ≫ ((-1 * d).negOnePow • b)) = a ≫ b := by
    intro P Q R a b
    rw [Units.smul_def, Units.smul_def, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, show d + -1 * d = 2 * 0 by ring, Int.negOnePow_two_mul, Units.val_one,
      one_smul]
  rw [boundaryPartialVirtualDiagramTotalIso_hom, virtualComplexReindexIso_hom_eq, Category.assoc,
    Category.assoc, Functor.whiskerLeft_comp_whiskerRight, ← reassoc_of% h, e₂,
    Functor.whiskerLeft_id', Category.comp_id]
  exact (hsign _ _).symm

end Diagrams

end TauCeti.ImplicitAtlasWithBoundary
