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
# The obstruction circle pair and the projection of the deformation circle pairs onto it

Let `𝒮` be an `S¹`-equivariant structure on an implicit atlas with boundary `𝒜` on a compact
space `X`, and let `B` be a finite set of indices. The equivariant global trace of `𝒮` takes
values in the equivariant chains of the obstruction pair `(E_B, E_B ∖ 0)` of `B`, on which the
circle acts trivially (Pardon, Definition 8.4.2). This file builds that target and the map of
circle pairs that the trace pushes chains forward along.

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

open CategoryTheory TopologicalSpace TauCeti TauCeti.ImplicitAtlas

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

end CircleEquivariantAtlas

end SymplecticGeometry

end
