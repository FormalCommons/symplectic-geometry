/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceTwist
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Homology
import SymplecticGeometry.Algebra.Group.Pi.Finset
import SymplecticGeometry.CategoryTheory.Limits.Final
public import SymplecticGeometry.CategoryTheory.SingleObj

/-!
# `H⁰` of the partial slice complex

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring where each isotropy group `Γ_α` has invertible order, and `I ⊆ J ⊆ B`
finite sets of indices. Write `Y_IJ = regLocusSlice hIJ`, `L_K ⊆ Y_IJ` for the points over a
compact set `K ⊆ X` (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceZeroSupportHom`),
`o_I = k ⊗ o(E_I)`, `a = d + dim E_I` and `n = d + dim E_B`. This file identifies the cohomology
in degree `0` of the partial slice complex
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplex` with the K-presheaf
`K ↦ (Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨)^(Γ_J)`, the `Γ_J`-invariants of the local homology of the
slice along `L_K`, which is the module of sections over `L_K` of the orientation sheaf of `Y_IJ`
relative to its boundary, twisted by the dual orientation line of `E_I`.

* **The action of `Γ_J`.** `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceLocalHomology` is the
  K-presheaf `K ↦ Hₐ(Y_IJ, Y_IJ ∖ L_K; k)` with the action of `Γ_J` on `Y_IJ` through
  `regLocusAct J`; each `L_K` is invariant, since every element of `Γ_J` is the restriction of one
  of `Γ_B`
  (`TauCeti.ImplicitAtlasWithBoundary.preimage_regLocusAct_deformationSliceZeroSupportHom_subset`).
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomology` is its tensor product with
  `o_I^∨`, on which `Γ_J` acts through `Γ_J → Γ_I`. Pulled back along the restriction
  `Γ_B → Γ_J`, it is `TauCeti.ImplicitAtlasWithBoundary.deformationSliceTwistedLocalHomology`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceTwistedLocalHomologyIso`).
* **The isomorphism.**
  `TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplexHomologyZeroIso` is the composite
  of the cohomology of invariant chains as invariant homology
  (`TauCeti.ImplicitAtlas.invariantChainsFunctorHomologyIso`, with the orders of `Γ_α` units
  of `k`), the limit of the slice isomorphism of representations of `Γ_B`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyActionIso`, built from the
  cross product with the orientation line of `E_(B ∖ I)` and the Koszul-signed splitting
  `o_B ≅ o_(B ∖ I) ⊗ o_I`), and the comparison of the `Γ_B`-invariants of the pulled-back action
  with the `Γ_J`-invariants, as the restriction `Γ_B → Γ_J` is surjective
  (`Finset.initial_toFunctor_restrict₂MonoidHom`, Mathlib's
  `CategoryTheory.Functor.Initial.limitIso`).
  `TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplexHomologyZeroIso_hom_app` gives its
  components, and
  `extendHomologyIso_inv_comp_partialVirtualSliceComplexHomologyZeroIso_hom_app_comp_π`
  describes it on sections: followed by the projection to `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`, it is
  the map induced on `H_n` by the inclusion of the invariant chains of the pair on the slice,
  followed by the component of the slice isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3
  (Lemma 4.3.2, the local description of the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Opposite Set Module TopologicalSpace

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- The action of `h ∈ Γ_J` on `Y_IJ` keeps the complement of each `L_K` in itself: `h` is the
restriction of some `g ∈ Γ_B`, and
`preimage_restrictHomeomorph_deformationSliceZeroSupportHom_subset` applies to `g`. -/
theorem preimage_regLocusAct_deformationSliceZeroSupportHom_subset {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (h : (α : J) → Γ α) (K : Compacts (TopCat.of X)) :
    (𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) h ⁻¹'
        𝒜.deformationSliceZeroSupportHom hIJ hJB K ⊆
      𝒜.deformationSliceZeroSupportHom hIJ hJB K := by
  obtain ⟨g, rfl⟩ := Finset.surjective_restrict₂MonoidHom Γ hJB h
  rw [Finset.coe_restrict₂MonoidHom]
  exact 𝒜.preimage_restrictHomeomorph_deformationSliceZeroSupportHom_subset hIJ hJB g K

/-- **The local homology of the slice as representations of `Γ_J`**: the K-presheaf
`K ↦ Hₐ(Y_IJ, Y_IJ ∖ L_K; k)` on which `h ∈ Γ_J` acts by the map induced by its action on
`Y_IJ`, and whose restrictions are induced by the identity of `Y_IJ`. -/
-- The body is exposed so that its values and maps are definitionally the local homology groups
-- and the maps between them, as for `deformationSliceZeroLocalHomology`: the comparison
-- `deformationSliceTwistedLocalHomologyIso` with its pullback to `Γ_B` typechecks only then.
@[expose]
def regLocusSliceLocalHomology {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (a : ℕ) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : J) → Γ α) ⥤ ModuleCat.{w} k) where
  obj K :=
    { obj _ :=
        localHomology (𝟙_ (ModuleCat.{w} k)) (𝒜.deformationSliceZeroSupportHom hIJ hJB K.unop) a
      map h := localHomologyMap (𝟙_ (ModuleCat.{w} k))
        ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          h).toContinuousMap
        (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h K.unop) a
      map_id _ := localHomologyMap_eq_id _ (by
        rw [SingleObj.id_as_one, map_one, Homeomorph.ofClass_one]) _ a
      map_comp g h := (localHomologyMap_congr _ (by
          rw [SingleObj.comp_as_mul, map_mul, Homeomorph.ofClass_mul])
          _ a).trans (localHomologyMap_comp ..).symm }
  map {K L} f :=
    { app _ := localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
        ((𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone (leOfHom f.unop)) a
      naturality _ _ g := (localHomologyMap_comp_localHomologyRestriction _ _ _
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB g K.unop)
          a).trans
        (localHomologyRestriction_comp_localHomologyMap _ _ _
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB g L.unop)
          a).symm }
  map_id K := by
    ext : 2
    exact localHomologyRestriction_refl _ _ a
  map_comp f g := by
    ext : 2
    exact (localHomologyRestriction_comp _
      ((𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone (leOfHom g.unop))
      ((𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone (leOfHom f.unop)) a).symm

/-- The value of `regLocusSliceLocalHomology` at a compact set `K` is the local homology
`Hₐ(Y_IJ, Y_IJ ∖ L_K; k)`. -/
@[simp]
theorem regLocusSliceLocalHomology_obj_obj {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceLocalHomology k hIJ hJB a).obj K).obj Y =
      localHomology (𝟙_ (ModuleCat.{w} k)) (𝒜.deformationSliceZeroSupportHom hIJ hJB K.unop) a :=
  (rfl)

/-- An element `h ∈ Γ_J` acts on `Hₐ(Y_IJ, Y_IJ ∖ L_K; k)` by the map induced by its action on
`Y_IJ`. -/
theorem regLocusSliceLocalHomology_obj_map {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (h : (α : J) → Γ α) :
    ((𝒜.regLocusSliceLocalHomology k hIJ hJB a).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h =
      localHomologyMap (𝟙_ (ModuleCat.{w} k))
        ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          h).toContinuousMap
        (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h K.unop) a :=
  (rfl)

/-- The restrictions of `regLocusSliceLocalHomology` are the restrictions of local homology
along `L_L ⊆ L_K`. -/
theorem regLocusSliceLocalHomology_map_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceLocalHomology k hIJ hJB a).map f).app Y =
      localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
        ((𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone (leOfHom f.unop)) a :=
  (rfl)

/-- **The twisted local homology of the slice as representations of `Γ_J`**: the K-presheaf
`K ↦ Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`, the tensor product of `regLocusSliceLocalHomology` with
the dual orientation line `o_I^∨ = (k ⊗ o(E_I))^∨`, on which `Γ_J` acts through `Γ_J → Γ_I`. -/
-- The body is exposed for the same reason as that of `regLocusSliceLocalHomology`.
@[expose]
def regLocusSliceTwistedLocalHomology {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (a : ℕ) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : J) → Γ α) ⥤ ModuleCat.{w} k) :=
  𝒜.regLocusSliceLocalHomology k hIJ hJB a ⋙ tensorRight (SingleObj.mapHom _ _
    (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I)

theorem regLocusSliceTwistedLocalHomology_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) :
    𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a =
      𝒜.regLocusSliceLocalHomology k hIJ hJB a ⋙ tensorRight (SingleObj.mapHom _ _
        (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I) :=
  (rfl)

/-- The value of `regLocusSliceTwistedLocalHomology` at a compact set `K` is the tensor product
`Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`. -/
@[simp]
theorem regLocusSliceTwistedLocalHomology_obj_obj {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K).obj Y =
      localHomology (𝟙_ (ModuleCat.{w} k)) (𝒜.deformationSliceZeroSupportHom hIJ hJB K.unop) a ⊗
        (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) :=
  (rfl)

/-- An element `h ∈ Γ_J` acts on `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨` by the tensor product of the
map induced by its action on `Y_IJ` with the action of its image in `Γ_I`. -/
theorem regLocusSliceTwistedLocalHomology_obj_map {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (h : (α : J) → Γ α) :
    ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h =
      localHomologyMap (𝟙_ (ModuleCat.{w} k))
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            h).toContinuousMap
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h K.unop)
          a ⊗ₘ
        (partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
          (Finset.restrict₂ hIJ h) := by
  rw [← Finset.coe_restrict₂MonoidHom Γ hIJ]
  rfl

/-- The restrictions of `regLocusSliceTwistedLocalHomology` are the restrictions of local
homology along `L_L ⊆ L_K`, tensored with the identity of `o_I^∨`. -/
theorem regLocusSliceTwistedLocalHomology_map_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L)
    (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).map f).app Y =
      localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
        ((𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone (leOfHom f.unop)) a ▷
          (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) :=
  (rfl)

/-- **The twisted local homology of the slice, pulled back from `Γ_J` to `Γ_B`.** The action of
`Γ_B` on `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨` of `deformationSliceTwistedLocalHomology` is the
action of `Γ_J` of `regLocusSliceTwistedLocalHomology` pulled back along the restriction
`Γ_B → Γ_J`, naturally in `K`; the components are identities. -/
def deformationSliceTwistedLocalHomologyIso {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) :
    𝒜.deformationSliceTwistedLocalHomology k hIJ hJB a ≅
      𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a ⋙
        (Functor.whiskeringLeft _ _ _).obj (Finset.restrict₂MonoidHom Γ hJB).toFunctor :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} g ↦ by
      obtain rfl : x = SingleObj.star _ := rfl
      obtain rfl : y = SingleObj.star _ := rfl
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine (deformationSliceTwistedLocalHomology_obj_map ..).trans (Eq.trans ?_
        (regLocusSliceTwistedLocalHomology_obj_map 𝒜 k hIJ hJB a K
          (Finset.restrict₂MonoidHom Γ hJB g)).symm)
      -- the restriction of `g` to `Γ_I` factors through its restriction to `Γ_J`
      simp only [Finset.coe_restrict₂MonoidHom]
      rfl))
    (fun f ↦ by
      ext Y : 2
      exact (Category.comp_id _).trans ((deformationSliceTwistedLocalHomology_map_app ..).trans
        ((regLocusSliceTwistedLocalHomology_map_app ..).symm.trans (Category.id_comp _).symm)))

/-- The components of `deformationSliceTwistedLocalHomologyIso` are identities. -/
theorem deformationSliceTwistedLocalHomologyIso_hom_app_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSliceTwistedLocalHomologyIso k hIJ hJB a).hom.app K).app Y = 𝟙 _ :=
  (rfl)

/-- **`H⁰` of the partial slice complex.** Let `𝒜` be an implicit atlas with boundary of virtual
dimension `d` on a Hausdorff space `X`, `k` a commutative ring where each isotropy group `Γ_α`
has invertible order, and `I ⊆ J ⊆ B`. For natural numbers `a = d + dim E_I` and
`n = d + dim E_B`, the cohomology in degree `0` of the partial slice complex
`partialVirtualSliceComplex` is isomorphic, as a K-presheaf on `X`, to
`K ↦ (Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨)^(Γ_J)`, the limit of the action of `Γ_J` of
`regLocusSliceTwistedLocalHomology`. Here `Y_IJ` is the slice `regLocusSlice hIJ`, `L_K` the
points of `Y_IJ` over `K` and `o_I = k ⊗ o(E_I)`. -/
def partialVirtualSliceComplexHomologyZeroIso [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.partialVirtualSliceComplex k hIJ hJB ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅
      𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a ⋙ lim :=
  haveI := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
  Functor.isoWhiskerLeft (𝒜.deformationSlicePairPresheaf hIJ hJB)
      (invariantChainsFunctorHomologyIso ρ hΓ B _ (i := n) (q := 0) (by
        rw [ComplexShape.embeddingUpIntLE_f, hn, finrank_pi_fintype, Nat.cast_sum,
          Finset.sum_coe_sort B (fun α ↦ (finrank ℝ (E α) : ℤ)), sub_self])) ≪≫
    Functor.isoWhiskerRight (𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn ≪≫
      𝒜.deformationSliceTwistedLocalHomologyIso k hIJ hJB a) lim ≪≫
    Functor.isoWhiskerLeft _ (Functor.Initial.limIso (Finset.restrict₂MonoidHom Γ hJB).toFunctor)

/-- The component of `partialVirtualSliceComplexHomologyZeroIso` at a compact set `K`: the
cohomology of the invariant chains as invariant homology (`invariantChainsFunctorHomologyIso`),
then the map of invariants induced by the slice isomorphism
`deformationSliceLocalHomologyActionIso`, then the comparison of `Γ_B`-invariants with
`Γ_J`-invariants (`CategoryTheory.Functor.Initial.limitIso`). -/
-- Stated in the types of the right side: the source and the target of the left side are its
-- source and target only after unfolding `partialVirtualSliceComplex` and `lim`.
theorem partialVirtualSliceComplexHomologyZeroIso_hom_app [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α))
    (hq : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 0)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    haveI := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
    Eq (α := (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⋙
          HomologicalComplex.homologyFunctor _ _ 0).obj
            ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) ⟶
        limit ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K))
      ((𝒜.partialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K)
      ((invariantChainsFunctorHomologyIso ρ hΓ B _ hq).hom.app
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) ≫
        limMap (((𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn).hom.app K) ≫
          (𝒜.deformationSliceTwistedLocalHomologyIso k hIJ hJB a).hom.app K) ≫
        (Functor.Initial.limitIso (Finset.restrict₂MonoidHom Γ hJB).toFunctor
          ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K)).hom) :=
  (rfl)

/-- **`partialVirtualSliceComplexHomologyZeroIso` on sections.** At a compact set `K`, once
`H⁰` of the partial slice complex is identified with `H_n` of the invariant chains of the pair on
the slice (`HomologicalComplex.extendHomologyIso`), the isomorphism followed by the projection of
the `Γ_J`-invariants to `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨` is the map induced on `H_n` by the
inclusion of the invariant chains, followed by the component at `K` of the slice isomorphism
`deformationSliceLocalHomologyActionIso`. -/
theorem extendHomologyIso_inv_comp_partialVirtualSliceComplexHomologyZeroIso_hom_app_comp_π
    [T2Space X] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α))
    (hq : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 0)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K))).extendHomologyIso
            (ComplexShape.embeddingUpIntLE _) hq).inv ≫
        (𝒜.partialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K ≫
          limit.π ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K) (SingleObj.star _) =
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) n ≫
        ((𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn).hom.app K).app
          (SingleObj.star _) := by
  have := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
  -- the composite with the projection, read in the types of
  -- `partialVirtualSliceComplexHomologyZeroIso_hom_app`
  have h : Eq (α := (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⋙
        HomologicalComplex.homologyFunctor _ _ 0).obj
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) ⟶
        ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K).obj (SingleObj.star _))
      ((𝒜.partialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K ≫
        limit.π ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K) (SingleObj.star _))
      ((invariantChainsFunctorHomologyIso ρ hΓ B _ hq).hom.app
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) ≫
        limit.π (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) ⋙
            HomologicalComplex.homologyFunctor _ _ n) (SingleObj.star _) ≫
        ((𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn).hom.app K).app
          (SingleObj.star _)) := by
    refine (congrArg (fun (f : (invariantChainsFunctor ρ k B
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⋙ HomologicalComplex.homologyFunctor _ _ 0).obj
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) ⟶
          limit ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K)) ↦
        f ≫ limit.π ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K) (SingleObj.star _))
      (𝒜.partialVirtualSliceComplexHomologyZeroIso_hom_app k hΓ hIJ hJB ha hn hq K)).trans ?_
    rw [Category.assoc, Category.assoc]
    -- the object of `SingleObj Γ_J` is the image of that of `SingleObj Γ_B`, and the functor
    -- `(G ⋙ whiskeringLeft _ _ _ F).obj K` is `F ⋙ G.obj K`
    erw [Functor.Initial.limitIso_hom_π (Finset.restrict₂MonoidHom Γ hJB).toFunctor _
      (SingleObj.star _)]
    erw [limMap_π]
    rw [NatTrans.comp_app, deformationSliceTwistedLocalHomologyIso_hom_app_app]
    -- the identity is that of `deformationSliceTwistedLocalHomology`, whose values are those of
    -- the pullback of `regLocusSliceTwistedLocalHomology` to `Γ_B`
    erw [Category.comp_id]
    -- the two sides differ only in how the objects of `limit.π` are written
    rfl
  exact (congrArg (_ ≫ ·) h).trans
    (extendHomologyIso_inv_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π_assoc ρ hΓ B _ hq
      _ _)

end TauCeti.ImplicitAtlasWithBoundary

end
