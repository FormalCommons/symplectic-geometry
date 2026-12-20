/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.CirclePair.Trivial
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex.Comparison
public import TauCeti.Topology.ImplicitAtlas.Trace.Basic

/-!
# The equivariant global trace

Let `𝒮` be an `S¹`-equivariant structure on an implicit atlas with boundary `𝒜` on a compact
space `X`, and let `B` be a finite set of indices. The equivariant global trace of `𝒮` takes
values in the equivariant chains of the obstruction pair `(E_B, E_B ∖ 0)` of `B`, on which the
circle acts trivially (Pardon, Definition 8.4.2). This file builds that target, the map of circle
pairs that the trace pushes chains forward along, and the trace.

* **The obstruction circle pair.** `SymplecticGeometry.CircleEquivariantAtlas.obstructionCirclePair`
  is Tau Ceti's obstruction pair `TauCeti.ImplicitAtlas.obstructionPair ρ B`, with its action of
  `Γ_B`, followed by the functor `CirclePair.trivial` that gives a pair the trivial action of the
  circle. Read as pairs through `CirclePair.forget`, it is Tau Ceti's obstruction pair, by
  identities (`obstructionCirclePairForgetIso`).
* **The projection.** For `I` and `J ⊆ B`, the projection `(e, t, x) ↦ e` of the deformation space
  `D_(I,J,B)` to `E_B` is a map of circle pairs
  `SymplecticGeometry.CircleEquivariantAtlas.deformationCirclePairToObstructionCirclePair` from the
  deformation circle pair of the whole space to the obstruction circle pair, equivariant for
  `Γ_B`. It is equivariant for the circle since the circle does not change the coordinate `e`
  (`val_deformationCircleAction_apply`). The whole space is taken as the preimage under
  `π : X → X/S¹` of the greatest compact set `⊤` of `X/S¹`, the invariant set at which the
  comparison map `comparison` is evaluated on `⊤`. Through `deformationCirclePairForgetIso`, the
  restriction of Tau Ceti's deformation pairs from that preimage to Tau Ceti's `⊤`, and
  `obstructionCirclePairForgetIso`, it is Tau Ceti's projection
  `TauCeti.ImplicitAtlas.Core.deformationPairToObstructionPair`
  (`deformationCirclePairToObstructionCirclePair_forgetIso`), and it commutes with the comparisons
  of deformation circle pairs
  (`deformationCirclePairArrow_comp_deformationCirclePairToObstructionCirclePair`), as Tau Ceti's
  projection does, by the same pointwise proof
  (`TauCeti.ImplicitAtlas.Core.deformationPairArrow_comp_deformationPairToObstructionPair`).
* **The partial traces.** On the equivariant partial virtual complex `R_IJ` of the greatest
  compact set of `X/S¹`, for `I ⊆ J ⊆ B`, the trace
  `SymplecticGeometry.CircleEquivariantAtlas.partialVirtualTrace` is the pushforward along the
  projection, weighted by `|Γ_J|⁻¹`, into the `Γ_B`-invariant equivariant chains `T_B` of the
  obstruction circle pair, in the cochain degrees of the partial complexes. The weights are those
  of Tau Ceti's `TauCeti.ImplicitAtlas.Core.partialVirtualTrace`, whose module docstring says why
  they replace Pardon's unweighted pushforward: with them the traces form a cocone over the
  weighted interval arrows (`partialVirtualComplexArrow_app_comp_partialVirtualTrace`). Followed
  by the comparison of the chains at the obstruction circle pair, the trace on `R_IJ` is the
  partial comparison map at the greatest compact set of `X/S¹`, followed by the restriction from
  its preimage to Tau Ceti's greatest compact set of `X` and Tau Ceti's trace
  (`partialVirtualTrace_comp_partialVirtualChainsComparison_app`).
* **The global trace.** The cocone of these traces in chain degrees
  (`partialVirtualTraceCocone`) induces a chain map on the flag total
  (`TauCeti.IntervalDiagram.totalDesc`), equal to the traces on the one-vertex flags and to zero
  on the longer ones. Extended to cochain degrees and read in `T_B`, which vanishes above the
  truncation degree `d + m_B + 1` of the equivariant totals
  (`isStrictlyLE_partialVirtualChainsFunctor_obj`), it is the equivariant global trace
  `SymplecticGeometry.CircleEquivariantAtlas.globalTrace`. On the top partial complex `R_BB` it is
  the trace of `R_BB` (`virtualComplexTopι_app_globalTrace`).
* **The square with Tau Ceti's global trace.** Followed by the comparison of the chains at the
  obstruction circle pair, the equivariant global trace is the comparison map `comparison` at the
  greatest compact set of `X/S¹`, followed by the restriction to Tau Ceti's greatest compact set
  of `X` and Tau Ceti's global trace (`comparison_globalTrace`). On each interval this is the
  square of the partial traces; the flag totals of the two sides are formed at the truncation
  degrees `d + m_B + 1` and `d + m_B`, and
  `TauCeti.IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_comp` passes from one to the
  other.

The traces and their proofs adapt those of Tau Ceti in `TauCeti.Topology.ImplicitAtlas.Trace.Basic`:
`TauCeti.ImplicitAtlas.Core.partialVirtualTrace`,
`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow_app_comp_partialVirtualTrace`,
`TauCeti.ImplicitAtlas.Core.partialVirtualTraceCocone`, `TauCeti.ImplicitAtlas.Core.globalTrace`
and `TauCeti.ImplicitAtlas.Core.virtualComplexTopι_app_globalTrace`, with the invariant
equivariant chains and the truncation degree `d + m_B + 1` in place of the invariant singular
chains and `d + m_B`.

The map underlying the projection is Tau Ceti's projection, preceded by the restriction from the
preimage of `⊤` to Tau Ceti's `⊤`, both the identity of `D_(I,J,B)` on points; this file only adds
that it commutes with the circle. The two sets are the whole space, so the first lies in the
second by `Set.subset_preimage_univ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 8.4.2
  and equation (4.2.12).
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module TauCeti TauCeti.ImplicitAtlas

universe u

namespace SymplecticGeometry

namespace CircleEquivariantAtlas

/-! ### The obstruction circle pair -/

section ObstructionCirclePair

variable {A : Type u} {Γ : A → Type u} [∀ α, Group (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α))

/-- **The obstruction circle pair** of a finite set `B` of indices: Tau Ceti's obstruction pair
`(E_B, E_B ∖ 0)`, with its action of `Γ_B`, and with the trivial action of the circle, as a
functor `SingleObj Γ_B ⥤ CirclePair`. -/
-- Exposed so that the pair underlying it is definitionally Tau Ceti's obstruction pair: maps of
-- pairs into it typecheck as maps of circle pairs only then.
@[expose]
def obstructionCirclePair (B : Finset A) : SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u} :=
  obstructionPair ρ B ⋙ CirclePair.trivial

/-- The obstruction circle pair is Tau Ceti's obstruction pair with the trivial action of the
circle. -/
lemma obstructionCirclePair_obj (B : Finset A) (Y : SingleObj ((α : B) → Γ α)) :
    (obstructionCirclePair ρ B).obj Y = CirclePair.trivial.obj ((obstructionPair ρ B).obj Y) :=
  (rfl)

/-- The element `g` of `Γ_B` acts on the obstruction circle pair by the map of Tau Ceti's
obstruction pair. -/
-- Not `@[simp]`: the pointwise lemma below is the simp lemma, as for
-- `forget_map_deformationCirclePairFunctor_map`.
theorem forget_map_obstructionCirclePair_map (B : Finset A) (g : (α : B) → Γ α) :
    CirclePair.forget.map ((obstructionCirclePair ρ B).map (X := SingleObj.star _)
      (Y := SingleObj.star _) g) =
      (obstructionPair ρ B).map (X := SingleObj.star _) (Y := SingleObj.star _) g :=
  CirclePair.forget_map_trivial_map _

/-- The element `g` of `Γ_B` acts on the obstruction circle pair by the external direct sum of
the obstruction representations. -/
@[simp]
theorem forget_map_obstructionCirclePair_map_fst_apply (B : Finset A) (g : (α : B) → Γ α)
    (x : (α : B) → E α) :
    TopPair.Hom.fst (CirclePair.forget.map ((obstructionCirclePair ρ B).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g)) x =
      Representation.externalPi (fun α : B ↦ ρ α) g x := by
  rw [forget_map_obstructionCirclePair_map]
  exact Representation.complZeroPairAction_map_fst_apply _ g x

/-- The circle acts trivially on the obstruction circle pair. -/
@[simp]
lemma act_obstructionCirclePair_obj (B : Finset A) (Y : SingleObj ((α : B) → Γ α)) (z : Circle) :
    CirclePair.act ((obstructionCirclePair ρ B).obj Y) z = 𝟙 _ :=
  CirclePair.act_trivial_obj _ z

/-- **The obstruction circle pair is Tau Ceti's obstruction pair**: followed by
`CirclePair.forget`, the obstruction circle pair is Tau Ceti's obstruction pair
`TauCeti.ImplicitAtlas.obstructionPair ρ B`, by identities (`CirclePair.trivialCompForgetIso`). -/
def obstructionCirclePairForgetIso (B : Finset A) :
    obstructionCirclePair ρ B ⋙ CirclePair.forget ≅ obstructionPair ρ B :=
  -- The two functors agree by definition: `CirclePair.trivial` followed by `CirclePair.forget`
  -- sends a pair and a map of pairs to themselves.
  Iso.refl _

@[simp]
lemma obstructionCirclePairForgetIso_hom_app (B : Finset A) (Y : SingleObj ((α : B) → Γ α)) :
    (obstructionCirclePairForgetIso ρ B).hom.app Y = 𝟙 _ :=
  (rfl)

@[simp]
lemma obstructionCirclePairForgetIso_inv_app (B : Finset A) (Y : SingleObj ((α : B) → Γ α)) :
    (obstructionCirclePairForgetIso ρ B).inv.app Y = 𝟙 _ :=
  (rfl)

end ObstructionCirclePair

/-! ### The projection of the deformation circle pairs -/

section Projection

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜) [CompactSpace X]

/-- **The projection of a deformation circle pair to the obstruction circle pair.** For `I` and
`J ⊆ B`, the projection `(e, t, x) ↦ e` of the deformation space `D_(I,J,B)` to `E_B`, as a map of
circle pairs from the deformation circle pair of the preimage under `π : X → X/S¹` of the greatest
compact set of `X/S¹`, which is the whole space, to the obstruction circle pair, equivariant for
`Γ_B`. On pairs it is Tau Ceti's projection
`TauCeti.ImplicitAtlas.Core.deformationPairToObstructionPair`, after the restriction to Tau Ceti's
greatest compact set of `X`; it commutes with the circle since the circle does not change
`e`. -/
def deformationCirclePairToObstructionCirclePair (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒮.deformationCirclePairFunctor
        (MulAction.smul_preimage_orbitRel_mk
          ((⊤ : Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X))) : Set _)) I hJB ⟶
      obstructionCirclePair ρ B where
  app Y := CirclePair.homMkTrivial
    -- The pair underlying the deformation circle pair is Tau Ceti's deformation pair by
    -- definition (`deformationCirclePairForgetIso` is made of identities).
    ((𝒜.deformationPairRestriction I hJB (K := ((⊤ : Compacts (TopCat.of X)) : Set X))
        Set.subset_preimage_univ).app Y ≫ (𝒜.deformationPairToObstructionPair I hJB).app Y :
      CirclePair.forget.obj ((𝒮.deformationCirclePairFunctor
        (MulAction.smul_preimage_orbitRel_mk _) I hJB).obj Y) ⟶ (obstructionPair ρ B).obj Y)
    fun z ↦ TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun p ↦ by
      -- The value at a point of the composite of Tau Ceti's maps, typed as Tau Ceti's. This is
      -- `forget_map_deformationCirclePairToObstructionCirclePair_app_fst_apply`, which needs this
      -- definition.
      have h (q : 𝒜.deformationSpace I hJB) :
          TopPair.Hom.fst
            ((𝒜.deformationPairRestriction I hJB (K := ((⊤ : Compacts (TopCat.of X)) : Set X))
              (L := Quotient.mk (MulAction.orbitRel Circle X) ⁻¹'
                ((⊤ : Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X))) : Set _))
              Set.subset_preimage_univ).app Y ≫
              (𝒜.deformationPairToObstructionPair I hJB).app Y) q = q.val.1 :=
        -- The value of a composite is the value of the second map at that of the first, by
        -- definition; the types of the points differ by unfolding, so `rw` cannot see it.
        (congrArg (TopPair.Hom.fst ((𝒜.deformationPairToObstructionPair I hJB).app Y))
          (𝒜.deformationPairRestriction_app_fst_apply I hJB _ Y q)).trans
          (Core.deformationPairToObstructionPair_app_fst_apply I hJB Y q)
      refine (h _).trans (Eq.trans ?_ (h p).symm)
      -- The circle does not change the obstruction coordinate.
      have h' := congrArg Prod.fst (𝒮.val_deformationCircleAction_apply (I := I) (hJB := hJB) z p)
      exact (congrArg (fun q : 𝒜.deformationSpace I hJB ↦ q.val.1)
        (𝒮.act_deformationCirclePair_fst_apply (MulAction.smul_preimage_orbitRel_mk _) I hJB z
          p)).trans h'
  naturality x y g := CirclePair.forget.map_injective <| by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    -- The maps are typed across the two readings of the pairs, which agree by definition, so
    -- `rw` cannot rewrite them; `exact` checks the composites up to that identification.
    refine (Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·)
      (𝒮.forget_map_deformationCirclePairFunctor_map _ I hJB g)
      (CirclePair.forget_map_homMkTrivial _ _)).trans ?_)
    refine Eq.trans ?_ ((congrArg₂ (· ≫ ·) (CirclePair.forget_map_homMkTrivial _ _)
      (CirclePair.forget_map_trivial_map _)).symm.trans (Functor.map_comp _ _ _).symm)
    exact ((𝒜.deformationPairRestriction I hJB _).naturality_assoc g _).trans
      (congrArg _ ((𝒜.deformationPairToObstructionPair I hJB).naturality g))

/-- The projection of the deformation circle pairs to the obstruction circle pair is the
restriction of Tau Ceti's deformation pairs from the preimage of the greatest compact set of `X/S¹`
to the greatest compact set of `X`, followed by Tau Ceti's projection
`TauCeti.ImplicitAtlas.Core.deformationPairToObstructionPair`. -/
-- Not `@[simp]`: the pair underlying the right side is typed as Tau Ceti's, so that Tau Ceti's
-- pointwise lemmas no longer match after it. Rewrite with it, or use the pointwise lemma below.
theorem forget_map_deformationCirclePairToObstructionCirclePair_app (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α)) :
    CirclePair.forget.map ((𝒮.deformationCirclePairToObstructionCirclePair I hJB).app Y) =
      (𝒜.deformationPairRestriction I hJB (K := ((⊤ : Compacts (TopCat.of X)) : Set X))
        (L := Quotient.mk (MulAction.orbitRel Circle X) ⁻¹'
          ((⊤ : Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X))) : Set _))
        Set.subset_preimage_univ).app Y ≫ (𝒜.deformationPairToObstructionPair I hJB).app Y :=
  CirclePair.forget_map_homMkTrivial _ _

/-- The projection of the deformation circle pairs to the obstruction circle pair is
`(e, t, x) ↦ e` on `D_(I,J,B)`. -/
-- Not `@[simp]`: at the preimage of the greatest compact set of `X/S¹`, the type of a point of
-- `deformationCirclePairFunctor` matches `deformationSpace` only after unfolding, so `simp` does
-- not unify it with the left side. Use it with `rw` or `exact`.
theorem forget_map_deformationCirclePairToObstructionCirclePair_app_fst_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationSpace I hJB) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationCirclePairToObstructionCirclePair I hJB).app Y)) p = p.val.1 := by
  rw [forget_map_deformationCirclePairToObstructionCirclePair_app]
  -- As in `deformationCirclePairToObstructionCirclePair`, the points are typed across the two
  -- readings of the pair, so `rw` cannot see the value of the composite.
  exact (congrArg (TopPair.Hom.fst ((𝒜.deformationPairToObstructionPair I hJB).app Y))
    (𝒜.deformationPairRestriction_app_fst_apply I hJB _ Y p)).trans
    (Core.deformationPairToObstructionPair_app_fst_apply I hJB Y p)

/-- **The projection is Tau Ceti's projection**: read as pairs through
`deformationCirclePairForgetIso` and `obstructionCirclePairForgetIso`, the projection of the
deformation circle pairs to the obstruction circle pair is the restriction of Tau Ceti's
deformation pairs from the preimage of the greatest compact set of `X/S¹` to the greatest compact
set of `X`, which is the identity of `D_(I,J,B)`, followed by Tau Ceti's projection
`TauCeti.ImplicitAtlas.Core.deformationPairToObstructionPair`. -/
theorem deformationCirclePairToObstructionCirclePair_forgetIso (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    Functor.whiskerRight (𝒮.deformationCirclePairToObstructionCirclePair I hJB)
          CirclePair.forget ≫ (obstructionCirclePairForgetIso ρ B).hom =
      (𝒮.deformationCirclePairForgetIso (MulAction.smul_preimage_orbitRel_mk _) I hJB).hom ≫
        𝒜.deformationPairRestriction I hJB (K := ((⊤ : Compacts (TopCat.of X)) : Set X))
          (L := Quotient.mk (MulAction.orbitRel Circle X) ⁻¹'
            ((⊤ : Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X))) : Set _))
          Set.subset_preimage_univ ≫
        𝒜.deformationPairToObstructionPair I hJB := by
  ext Y : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    obstructionCirclePairForgetIso_hom_app, deformationCirclePairForgetIso_hom_app]
  -- As in `deformationCirclePairForgetIso`, the identities are typed across the two readings of
  -- the pairs, so `rw` cannot remove them.
  exact (Category.comp_id _).trans
    ((forget_map_deformationCirclePairToObstructionCirclePair_app _ _ _ _).trans
      (Category.id_comp _).symm)

/-- **The comparisons of deformation circle pairs commute with the projections to the obstruction
circle pair**: for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the comparison map does not change the obstruction
coordinate `e`, as for Tau Ceti's
`TauCeti.ImplicitAtlas.Core.deformationPairArrow_comp_deformationPairToObstructionPair`, whose
proof this one follows pointwise. -/
@[reassoc]
theorem deformationCirclePairArrow_comp_deformationCirclePairToObstructionCirclePair
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒮.deformationCirclePairArrow (MulAction.smul_preimage_orbitRel_mk _) hII' hI'J' hJ'J hJB ≫
        𝒮.deformationCirclePairToObstructionCirclePair I' (hJ'J.trans hJB) =
      𝒮.deformationCirclePairToObstructionCirclePair I hJB := by
  refine NatTrans.ext (funext fun Y ↦ CirclePair.forget.map_injective (TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ funext fun α ↦ ?_)))
  have h := 𝒮.forget_map_deformationCirclePairArrow_app_fst_apply
    (MulAction.smul_preimage_orbitRel_mk
      ((⊤ : Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X))) : Set _))
    hII' hI'J' hJ'J hJB Y p
  have h' := 𝒮.forget_map_deformationCirclePairToObstructionCirclePair_app_fst_apply I hJB Y p
  rw [NatTrans.comp_app, Functor.map_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, h,
    forget_map_deformationCirclePairToObstructionCirclePair_app_fst_apply, h']
  exact Core.val_deformationMap_fst_of_mem p 0 α α.property

end Projection

/-! ### The weighted traces on the equivariant partial complexes -/

section Trace

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜) [CompactSpace X] {B : Finset A}
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The equivariant trace on a partial virtual complex** `R_IJ(X/S¹) ⟶ T_B`, for
`I ⊆ J ⊆ B` (Pardon, Definition 8.4.2 and equation (4.2.12)): the pushforward of invariant
equivariant chains along the projection `(e, t, x) ↦ e` of the deformation circle pair of the
whole space to the obstruction circle pair
(`deformationCirclePairToObstructionCirclePair`), weighted by `|Γ_J|⁻¹ = ∏_(α ∈ J) |Γ_α|⁻¹`, as
Tau Ceti's `TauCeti.ImplicitAtlas.Core.partialVirtualTrace` is. The target `T_B` is the complex
of `Γ_B`-invariant equivariant chains of the obstruction circle pair, in the cochain degrees of
the partial complexes. Pardon pushes forward without the weight. -/
def partialVirtualTrace (I : Finset A) {J : Finset A} (hJB : J ⊆ B) :
    (𝒮.partialVirtualComplex I hJB k).obj (op ⊤) ⟶
      (partialVirtualChainsFunctor ρ k d B).obj (obstructionCirclePair ρ B) :=
  (↑(∏ α ∈ J, (hΓ α).unit)⁻¹ : k) •
    (partialVirtualChainsFunctor ρ k d B).map (𝒮.deformationCirclePairToObstructionCirclePair I hJB)

/-- The equivariant trace on a partial virtual complex is the pushforward along the projection to
the obstruction circle pair, weighted by `|Γ_J|⁻¹`. -/
theorem partialVirtualTrace_def (I : Finset A) {J : Finset A} (hJB : J ⊆ B) :
    𝒮.partialVirtualTrace k hΓ I hJB = (↑(∏ α ∈ J, (hΓ α).unit)⁻¹ : k) •
      (partialVirtualChainsFunctor ρ k d B).map
        (𝒮.deformationCirclePairToObstructionCirclePair I hJB) :=
  (rfl)

/-- **The equivariant traces form a cocone over the interval arrows.** For
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the interval arrow `R_IJ ⟶ R_I'J'`, weighted by `|Γ_(J ∖ J')|⁻¹`, at the
greatest compact set of `X/S¹`, followed by the trace `|Γ_J'|⁻¹ · pr_e*` on `R_I'J'`, is the trace
`|Γ_J|⁻¹ · pr_e*` on `R_IJ`: the comparisons of deformation circle pairs preserve the obstruction
coordinate, and `|Γ_J'| · |Γ_(J ∖ J')| = |Γ_J|`. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexArrow_app_comp_partialVirtualTrace {I I' J J' : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    (𝒮.partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J).app (op ⊤) ≫
        𝒮.partialVirtualTrace k hΓ I' (hJ'J.trans hJB) =
      𝒮.partialVirtualTrace k hΓ I hJB := by
  have h := congrArg (partialVirtualChainsFunctor ρ k d B).map
    (𝒮.deformationCirclePairArrow_comp_deformationCirclePairToObstructionCirclePair hII' hI'J'
      hJ'J hJB)
  rw [Functor.map_comp] at h
  -- The comparison followed by the trace of `R_I'J'` is the pushforward weighted by `|Γ_J'|⁻¹`.
  have h₁ : (𝒮.partialVirtualComplexMap hJB k hII' hI'J' hJ'J).app (op ⊤) ≫
      𝒮.partialVirtualTrace k hΓ I' (hJ'J.trans hJB) = (↑(∏ α ∈ J', (hΓ α).unit)⁻¹ : k) •
        (partialVirtualChainsFunctor ρ k d B).map
          (𝒮.deformationCirclePairToObstructionCirclePair I hJB) := by
    rw [partialVirtualComplexMap_app, partialVirtualTrace_def, ← h]
    exact Linear.comp_smul _ _ _ _ _ _
  -- The weights multiply: `|Γ_(J ∖ J')| · |Γ_J'| = |Γ_J|`.
  have hw : (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ * ↑(∏ α ∈ J', (hΓ α).unit)⁻¹ : k) =
      ↑(∏ α ∈ J, (hΓ α).unit)⁻¹ := by
    rw [← Units.val_mul, ← mul_inv, Finset.prod_sdiff hJ'J]
  rw [partialVirtualComplexArrow_def, NatTrans.app_smul, Linear.smul_comp, h₁,
    partialVirtualTrace_def, ← hw]
  exact smul_smul _ _ _

/-- **The equivariant and ordinary partial traces commute with the comparison.** For `I` and
`J ⊆ B`, the equivariant trace on `R_IJ` of the greatest compact set of `X/S¹`, followed by the
comparison of the chains `partialVirtualChainsComparison` at the obstruction circle pair, read in
Tau Ceti's invariant chains of the obstruction pair through `obstructionCirclePairForgetIso`, is
the partial comparison map `partialComparison` at that compact set, whose target is Tau Ceti's
`R_IJ` of its preimage `X`, followed by the restriction to Tau Ceti's greatest compact set of `X`
and Tau Ceti's trace `TauCeti.ImplicitAtlas.Core.partialVirtualTrace`. Both traces carry the
weight `|Γ_J|⁻¹`, and the projections agree by
`deformationCirclePairToObstructionCirclePair_forgetIso`. -/
@[reassoc]
theorem partialVirtualTrace_comp_partialVirtualChainsComparison_app (I : Finset A)
    {J : Finset A} (hJB : J ⊆ B) :
    𝒮.partialVirtualTrace k hΓ I hJB ≫
        (partialVirtualChainsComparison ρ k d B).app (obstructionCirclePair ρ B) ≫
        (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          (obstructionCirclePairForgetIso ρ B).hom =
      (𝒮.partialComparison I hJB k).app (op ⊤) ≫
        (𝒜.partialVirtualComplex k d I hJB).map
          (homOfLE (le_top : (⊤ : Compacts (TopCat.of X)) ≤ Compacts.properPreimage
            (TopCat.isProperMap_orbitRelQuotientMk Circle X) ⊤)).op ≫
        𝒜.partialVirtualTrace k hΓ d I hJB := by
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  have hπ := F.congr_map (𝒮.deformationCirclePairToObstructionCirclePair_forgetIso I hJB)
  rw [F.map_comp, F.map_comp, F.map_comp] at hπ
  -- The restriction from the preimage of `⊤` to Tau Ceti's `⊤` is induced by the restriction of
  -- the deformation pairs; the two sets are the whole space.
  have hr : (𝒜.partialVirtualComplex k d I hJB).map
      (homOfLE (le_top : (⊤ : Compacts (TopCat.of X)) ≤ Compacts.properPreimage
        (TopCat.isProperMap_orbitRelQuotientMk Circle X) ⊤)).op =
      F.map (𝒜.deformationPairRestriction I hJB (K := ((⊤ : Compacts (TopCat.of X)) : Set X))
        (L := Quotient.mk (MulAction.orbitRel Circle X) ⁻¹'
          ((⊤ : Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X))) : Set _))
        Set.subset_preimage_univ) :=
    Core.partialVirtualComplex_map _ _ _ _ _ _
  -- The complexes are typed across the readings of the pairs and of the pushforward at `⊤`,
  -- which agree by definition, so `rw` cannot rewrite the goal; the steps are chained instead.
  -- First the weights `|Γ_J|⁻¹` come out on both sides.
  refine ((congrArg (· ≫ _) (𝒮.partialVirtualTrace_def k hΓ I hJB)).trans
    (Linear.smul_comp _ _ _ _ _ _)).trans (Eq.trans (congrArg (_ • ·) ?_)
      ((congrArg (_ ≫ _ ≫ ·) (Core.partialVirtualTrace_def hΓ I hJB)).trans
        ((congrArg (_ ≫ ·) (Linear.comp_smul _ _ _ _ _ _)).trans
          (Linear.comp_smul _ _ _ _ _ _))).symm)
  -- Then the naturality of the comparison of the chains moves the projection to Tau Ceti's side.
  refine ((partialVirtualChainsComparison ρ k d B).naturality_assoc _ _).trans
    ((congrArg (_ ≫ ·) hπ).trans ?_)
  rw [partialComparison_app, deformationCirclePairPresheafForgetIso_hom_app]
  exact (congrArg (_ ≫ _ ≫ · ≫ _) hr.symm).trans (Category.assoc _ _ _).symm

/-! ### The equivariant global trace -/

variable (B) in
/-- **The cocone of equivariant traces** over the interval diagram of equivariant partial virtual
complexes of the greatest compact set of `X/S¹` in chain degrees: its point is `T_B` restricted
along `ComplexShape.embeddingUpIntLE (d + m_B + 1)`, `m_B = dim E_B`, and its leg at an interval
`I ⊆ J` is the trace `|Γ_J|⁻¹ · pr_e*` of `R_IJ` (`partialVirtualTrace`), restricted the same
way. -/
-- The body is exposed so that the point and the legs are definitionally the restricted traces:
-- the statement of `partialVirtualTraceCocone_ι_app` typechecks only then.
@[expose]
def partialVirtualTraceCocone :
    Cocone ((𝒮.partialVirtualChainDiagram B k hΓ).obj (op ⊤)) where
  pt := ((partialVirtualChainsFunctor ρ k d B).obj (obstructionCirclePair ρ B)).restriction
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1))
  ι.app x := HomologicalComplex.restrictionMap
    (𝒮.partialVirtualTrace k hΓ x.unop.fst.val x.unop.snd.property)
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1))
  -- The arrows of the diagram are the restrictions of the weighted interval arrows
  -- (`partialVirtualChainDiagram_obj_map`, `partialVirtualDiagram_map`), which the traces absorb.
  ι.naturality _ _ _ := ((HomologicalComplex.restrictionMap_comp ..).symm.trans
      (congrArg (HomologicalComplex.restrictionMap · _)
        (𝒮.partialVirtualComplexArrow_app_comp_partialVirtualTrace k hΓ _ _ _ _))).trans
    (Category.comp_id _).symm

/-- The leg of the cocone of equivariant traces at an interval `I ⊆ J` is the trace of `R_IJ` in
chain degrees. -/
@[simp]
theorem partialVirtualTraceCocone_ι_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒮.partialVirtualTraceCocone B k hΓ).ι.app x = HomologicalComplex.restrictionMap
      (𝒮.partialVirtualTrace k hΓ x.unop.fst.val x.unop.snd.property)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  (rfl)

variable (B) in
/-- **The equivariant global trace** `C_(S¹,vir)(X/S¹ rel ∂; B) ⟶ T_B` of a circle-equivariant
implicit atlas on a compact space (Pardon, Definition 8.4.2 and equation (4.2.12)): the chain map
from the relative equivariant virtual complex of the greatest compact set of `X/S¹` to the
`Γ_B`-invariant equivariant chains `T_B` of the obstruction circle pair, given on the partial
complex `R_II` of each one-vertex flag `(I)` by the trace `|Γ_I|⁻¹ · pr_e*`
(`partialVirtualTrace`), and zero on the longer flags. It is induced on the flag total by the
cocone of traces (`TauCeti.IntervalDiagram.totalDesc`) in chain degrees, extended to cochain
degrees and read in `T_B`, which vanishes above degree `d + m_B + 1`
(`isStrictlyLE_partialVirtualChainsFunctor_obj`), as Tau Ceti's
`TauCeti.ImplicitAtlas.Core.globalTrace` is. It differs from Pardon's map, which is the
unweighted pushforward on the one-vertex flags and is not a chain map once a group `Γ_α` is
nontrivial, by the weights `|Γ_I|⁻¹`. -/
def globalTrace :
    (𝒮.virtualComplex B k hΓ).obj (op ⊤) ⟶
      (partialVirtualChainsFunctor ρ k d B).obj (obstructionCirclePair ρ B) :=
  HomologicalComplex.extendMap (IntervalDiagram.totalDesc (𝒮.partialVirtualTraceCocone B k hΓ))
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) ≫
    (asIso (((partialVirtualChainsFunctor ρ k d B).obj (obstructionCirclePair ρ B)).πStupidTrunc
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)))).inv

variable (B) in
/-- The equivariant global trace is the extension to cochain degrees of the chain map induced on
the flag total by the cocone of traces, read in `T_B` through its isomorphism with the extension
of its restriction to chain degrees. -/
theorem globalTrace_def :
    𝒮.globalTrace B k hΓ =
      HomologicalComplex.extendMap (IntervalDiagram.totalDesc (𝒮.partialVirtualTraceCocone B k hΓ))
          (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) ≫
        (asIso (((partialVirtualChainsFunctor ρ k d B).obj
          (obstructionCirclePair ρ B)).πStupidTrunc
            (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)))).inv :=
  (rfl)

variable (B) in
/-- **The equivariant global trace on the top partial complex.** On the summand `R_BB` of the
one-vertex flag `(B)`, the equivariant global trace is the trace `|Γ_B|⁻¹ · pr_e*` of `R_BB`. -/
@[reassoc (attr := simp)]
theorem virtualComplexTopι_app_globalTrace :
    (𝒮.virtualComplexTopι B k hΓ).app (op ⊤) ≫ 𝒮.globalTrace B k hΓ =
      𝒮.partialVirtualTrace k hΓ B (subset_refl B) := by
  rw [virtualComplexTopι_app, globalTrace_def]
  -- On the top value the chain map induced by the cocone is its leg, the restricted trace.
  have h := congrArg (HomologicalComplex.extendMap · (ComplexShape.embeddingUpIntLE
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)))
    (IntervalDiagram.vertexι_totalDesc (𝒮.partialVirtualTraceCocone B k hΓ) ⊤)
  simp only [HomologicalComplex.extendMap_comp] at h
  -- `πStupidTrunc` is natural, so the extended restricted trace is the trace read in `T_B`.
  have hN := HomologicalComplex.πStupidTrunc_naturality
    (𝒮.partialVirtualTrace k hΓ B (subset_refl B))
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1))
  -- The intermediate complexes agree only up to unfolding the truncations and the diagram, so
  -- `rw` cannot reassociate; the two squares are pasted by unification instead.
  have hT := (asIso (((partialVirtualChainsFunctor ρ k d B).obj
    (obstructionCirclePair ρ B)).πStupidTrunc
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)))).hom_inv_id
  exact (Category.assoc _ _ _).trans ((_ ≫= ((Category.assoc _ _ _).symm.trans (h =≫ _))).trans
    ((Category.assoc _ _ _).symm.trans ((hN =≫ _).trans ((Category.assoc _ _ _).trans
      ((_ ≫= hT).trans (Category.comp_id _))))))

variable (B) in
/-- **The equivariant and ordinary global traces commute with the comparison** (Pardon,
Definition 8.4.2): the equivariant global trace of the greatest compact set of `X/S¹`, followed by
the comparison of the chains `partialVirtualChainsComparison` at the obstruction circle pair, read
in Tau Ceti's invariant chains of the obstruction pair through `obstructionCirclePairForgetIso`, is
the comparison map `comparison` at that compact set, whose target is Tau Ceti's virtual complex of
its preimage `X`, followed by the restriction to Tau Ceti's greatest compact set of `X` and Tau
Ceti's global trace `TauCeti.ImplicitAtlas.Core.globalTrace`. Both global traces carry the weights
`|Γ_I|⁻¹` on the one-vertex flags, which Pardon's traces do not.

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the commutative square of
the comparison map with the traces. -/
@[reassoc]
theorem comparison_globalTrace :
    𝒮.globalTrace B k hΓ ≫
        (partialVirtualChainsComparison ρ k d B).app (obstructionCirclePair ρ B) ≫
        (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          (obstructionCirclePairForgetIso ρ B).hom =
      (𝒮.comparison B k hΓ).app (op ⊤) ≫
        (𝒜.virtualComplex k hΓ d B).map
          (homOfLE (le_top : (⊤ : Compacts (TopCat.of X)) ≤ Compacts.properPreimage
            (TopCat.isProperMap_orbitRelQuotientMk Circle X) ⊤)).op ≫
        𝒜.globalTrace k hΓ d B := by
  -- The cocone of equivariant traces over the diagram of equivariant partial complexes at `⊤`.
  let c : Cocone (𝒮.partialVirtualDiagram B k hΓ ⋙ (evaluation _ _).obj (op ⊤)) :=
    { pt := (partialVirtualChainsFunctor ρ k d B).obj (obstructionCirclePair ρ B)
      ι :=
        { app x := 𝒮.partialVirtualTrace k hΓ x.unop.fst.val x.unop.snd.property
          naturality _ _ _ :=
            (𝒮.partialVirtualComplexArrow_app_comp_partialVirtualTrace k hΓ _ _ _ _).trans
              (Category.comp_id _).symm } }
  -- Tau Ceti's cocone of traces over the diagram of Tau Ceti's partial complexes at `⊤`.
  let c₀ : Cocone (𝒜.partialVirtualDiagram k hΓ d B ⋙ (evaluation _ _).obj (op ⊤)) :=
    { pt := (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
        (obstructionPair ρ B)
      ι :=
        { app x := 𝒜.partialVirtualTrace k hΓ d x.unop.fst.val x.unop.snd.property
          naturality _ _ _ :=
            (Core.partialVirtualComplexArrow_app_comp_partialVirtualTrace hΓ _ _ _ _).trans
              (Category.comp_id _).symm } }
  let h : (⊤ : Compacts (TopCat.of X)) ⟶ Compacts.properPreimage
      (TopCat.isProperMap_orbitRelQuotientMk Circle X) ⊤ := homOfLE le_top
  -- Precomposed with the restriction from the preimage of `⊤` to Tau Ceti's `⊤`.
  let c' := (Cocone.precompose
    (Functor.whiskerLeft (𝒜.partialVirtualDiagram k hΓ d B) ((evaluation _ _).map h.op))).obj c₀
  have : c'.pt.IsStrictlyLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
    inferInstanceAs (((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
      (obstructionPair ρ B)).IsStrictlySupported (ComplexShape.embeddingUpIntLE _))
  have : c'.pt.IsStrictlyLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) :=
    CochainComplex.isStrictlyLE_of_le _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) _ (by lia)
  have key := IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_comp
    (N := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) c
    (Functor.whiskerRight (𝒮.partialComparisonDiagram B k hΓ) ((evaluation _ _).obj (op ⊤))) c'
    ((partialVirtualChainsComparison ρ k d B).app (obstructionCirclePair ρ B) ≫
      (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
        (obstructionCirclePairForgetIso ρ B).hom)
    (fun x ↦ (𝒮.partialVirtualTrace_comp_partialVirtualChainsComparison_app k hΓ x.unop.fst.val
      x.unop.snd.property).trans (by
        rw [Functor.whiskerRight_app, evaluation_obj_map, partialComparisonDiagram_app]
        -- The leg of `c'` is, by definition of `Cocone.precompose`, the restriction followed by
        -- Tau Ceti's trace, typed through the value of the diagram at the preimage of `⊤`.
        rfl))
  -- Tau Ceti's global trace after the restriction is induced by the precomposed cocone.
  have hT : (𝒜.virtualComplex k hΓ d B).map h.op ≫ 𝒜.globalTrace k hΓ d B =
      HomologicalComplex.extendMap (IntervalDiagram.totalDesc
          (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).restrictionFunctor
            (ModuleCat.{u} k)).mapCocone c'))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≫
      inv (c'.pt.πStupidTrunc (ComplexShape.embeddingUpIntLE
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))) := by
    rw [Core.virtualComplex_map, Core.globalTrace_def, asIso_inv]
    refine (HomologicalComplex.extendMap_comp_assoc _ _ _ _).symm.trans ?_
    rw [IntervalDiagram.totalMap_totalDesc]
    -- The two cocones have the same point, and their legs agree by
    -- `HomologicalComplex.restrictionMap_comp`, which holds by definition; `congr` closes it so.
    congr 3
  rw [globalTrace_def, asIso_inv]
  refine (Category.assoc _ _ _).trans (key.trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _) (𝒮.comparison_app B k hΓ (op ⊤))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun t ↦ _ ≫ _ ≫ t) hT).symm
  exact congrArg₂ (· ≫ ·)
    (TopCat.KPresheaf.intervalDiagramTotalMap_app_eq_extendMap _ _ _).symm
    (congrArg (· ≫ _) (TopCat.KPresheaf.intervalDiagramTotalTruncIso_hom_app _ _ _ _).symm)

end Trace

end CircleEquivariantAtlas

end SymplecticGeometry

end
