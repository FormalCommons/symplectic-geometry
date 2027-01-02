/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.SignedDifferential
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.Total

/-!
# The stratified virtual complex with Pardon's signs

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite poset
`S` with dimension function `dim`, with orientation data `o` over a commutative ring `k`, and let
`B` be a finite set of indices. The stratified virtual complex `stratifiedVirtualComplex o hΓ B`
of `Topology/ImplicitAtlas/CellLike/Complex/Total.lean` has ungraded lines, so its differential
is, on the piece of `s`, the differential of the piece plus the stratum maps
`stratumVirtualComplexMap`, with no further sign (`stratifiedVirtualComplexι_d`). This file
compares it with the sign convention of Pardon [Pardon2016], Definition 6.2.2.

**The sign.** In Pardon's convention the line `o_s` of a stratum sits to the right of the
cochains and the coboundary `o_s → o_t` is odd, so by the Koszul rule the stratum term from a
cochain `c ⊗ x` of degree `q` of the piece of `s` is `(-1) ^ q` times the map induced by the
inclusion of closed strata, applied to `c`, tensored with the coboundary applied to `x`. The
library's stratum map carries the sign `(-1) ^ (q - dim s)` in degree `q`, that of Tau Ceti's
reindexing `virtualComplexReindexIso` (see the module docstring of
`Topology/ImplicitAtlas/CellLike/Complex/Basic.lean`), and otherwise the same map. So Pardon's
stratum term on the piece of `s` is `(-1) ^ dim s` times the library's. Since the column of index
`p` of the stratified double complex holds the strata of dimension `p`, Pardon's complex is the
total complex of the double complex whose horizontal differential out of column `p` is
`(-1) ^ p` times `stratifiedVirtualColumnD`. Multiplying
the column of index `p` by `(-1) ^ (p (p - 1) / 2)` is an isomorphism between the two double
complexes, so between their totals: on the piece of `s` the isomorphism is the multiplication by
`(-1) ^ (dim s (dim s - 1) / 2)`, in every degree
(`ιTotal_stratifiedVirtualComplexIsoKoszul_hom_app_f`).

* `stratifiedVirtualDoubleComplexKoszul o hΓ B` and its total
  `stratifiedVirtualComplexKoszul o hΓ B`: the stratified double complex and the stratified
  virtual complex with Pardon's signs.
* `stratifiedVirtualDoubleComplexIsoKoszul o hΓ B` and `stratifiedVirtualComplexIsoKoszul o hΓ B`:
  the isomorphisms of K-presheaves from the library's double complex and total complex to these,
  with the components `stratifiedVirtualDoubleComplexIsoKoszul_hom_app_f` and
  `stratifiedVirtualDoubleComplexIsoKoszul_inv_app_f` on the columns and
  `ιTotal_stratifiedVirtualComplexIsoKoszul_hom_app_f` on the terms of the total.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.2.2.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [PartialOrder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k] (o : σ.Orientation k)
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **The stratified double complex with Pardon's signs.** The K-presheaf on `X` of double
complexes with the columns `stratifiedVirtualColumn o hΓ B p` of the stratified double complex
and the horizontal differential `(-1) ^ p • stratifiedVirtualColumnD o hΓ B p` out of the column
of index `p`. On the piece of a stratum `s` of dimension `p` this sign turns the library's stratum
maps into the stratum terms of Pardon's convention, with odd coboundaries and the lines to the
right of the cochains; see the module docstring. -/
def stratifiedVirtualDoubleComplexKoszul :
    TopCat.KPresheaf
      (HomologicalComplex₂ (ModuleCat.{u} k) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
      (TopCat.of X) :=
  (CochainComplex.of (stratifiedVirtualColumn o hΓ B)
    (fun p ↦ p.negOnePow • stratifiedVirtualColumnD o hΓ B p)
    (CochainComplex.negOnePowSmulD_comp _ _
      (stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD o hΓ B))).asFunctor

/-- The stratified double complex with Pardon's signs is the functor given by the cochain complex
of K-presheaves with columns `stratifiedVirtualColumn` and differential
`(-1) ^ p • stratifiedVirtualColumnD o hΓ B p`. -/
theorem stratifiedVirtualDoubleComplexKoszul_def :
    stratifiedVirtualDoubleComplexKoszul o hΓ B =
      (CochainComplex.of (stratifiedVirtualColumn o hΓ B)
        (fun p ↦ p.negOnePow • stratifiedVirtualColumnD o hΓ B p)
        (CochainComplex.negOnePowSmulD_comp _ _
          (stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD o hΓ B))).asFunctor :=
  (rfl)

/-- **The stratified virtual complex with Pardon's signs.** The K-presheaf on `X` of cochain
complexes whose value on a compact set is the total complex of the stratified double complex with
Pardon's signs: on the piece of `s`, its differential is the differential of the piece plus
`(-1) ^ dim s` times the stratum maps, which are Pardon's Koszul signs [Pardon2016],
Definition 6.2.2; see the module docstring. -/
abbrev stratifiedVirtualComplexKoszul :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  (stratifiedVirtualDoubleComplexKoszul o hΓ B).totalComplex (ComplexShape.up ℤ)
/-- On a compact set `K`, the column of index `p` of the stratified double complex with Pardon's
signs is that of `stratifiedVirtualColumn o hΓ B p`, as for `stratifiedVirtualDoubleComplex`. -/
@[simp]
theorem stratifiedVirtualDoubleComplexKoszul_obj_X
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (p : ℤ) :
    ((stratifiedVirtualDoubleComplexKoszul o hΓ B).obj K).X p =
      (stratifiedVirtualColumn o hΓ B p).obj K :=
  (rfl)

/-- **The change of sign convention on the double complex.** The isomorphism of K-presheaves of
double complexes from the stratified double complex to the one with Pardon's signs that
multiplies the column of index `p` by `(-1) ^ (p (p - 1) / 2)`
(`CochainComplex.ofNegOnePowSmulIso`). -/
def stratifiedVirtualDoubleComplexIsoKoszul :
    stratifiedVirtualDoubleComplex o hΓ B ≅ stratifiedVirtualDoubleComplexKoszul o hΓ B :=
  eqToIso (show stratifiedVirtualDoubleComplex o hΓ B =
      HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj (CochainComplex.of _ _
        (stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD o hΓ B)) from
      stratifiedVirtualDoubleComplex_def o hΓ B) ≪≫
    HomologicalComplex.complexOfFunctorsToFunctorToComplex.mapIso
      (CochainComplex.ofNegOnePowSmulIso _ _ _) ≪≫
    eqToIso (show HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj (CochainComplex.of _ _
        (CochainComplex.negOnePowSmulD_comp _ _
          (stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD o hΓ B))) =
      stratifiedVirtualDoubleComplexKoszul o hΓ B from
      (stratifiedVirtualDoubleComplexKoszul_def o hΓ B).symm)

/-- On a compact set `K`, the isomorphism `stratifiedVirtualDoubleComplexIsoKoszul` is, on the
column of index `p`, the multiplication by `(-1) ^ (p (p - 1) / 2)`, once both columns are
identified with `stratifiedVirtualColumn o hΓ B p` at `K`. -/
@[simp]
theorem stratifiedVirtualDoubleComplexIsoKoszul_hom_app_f
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (p : ℤ) :
    ((stratifiedVirtualDoubleComplexIsoKoszul o hΓ B).hom.app K).f p =
      (p * (p - 1) / 2).negOnePow •
        eqToHom ((stratifiedVirtualDoubleComplex_obj_X o hΓ B K p).trans
          (stratifiedVirtualDoubleComplexKoszul_obj_X o hΓ B K p).symm) := by
  simp only [stratifiedVirtualDoubleComplexIsoKoszul, Iso.trans_hom, eqToIso.hom,
    NatTrans.comp_app, HomologicalComplex.comp_f, eqToHom_app, HomologicalComplex.eqToHom_f,
    Functor.mapIso_hom, HomologicalComplex.complexOfFunctorsToFunctorToComplex_map_app_f,
    CochainComplex.ofNegOnePowSmulIso_hom_f, NatTrans.app_zsmul, NatTrans.id_app,
    Units.smul_def]
  -- by unification: the columns of the two double complexes are those of
  -- `stratifiedVirtualColumn` only after unfolding, so `rw` and `simp` do not see the composites
  exact (congrArg _ (Preadditive.zsmul_comp _ _ _)).trans ((Preadditive.comp_zsmul _ _ _).trans
    (congrArg _ ((congrArg _ (Category.id_comp _)).trans (eqToHom_trans _ _))))

/-- On a compact set `K`, the inverse of `stratifiedVirtualDoubleComplexIsoKoszul` is, on the
column of index `p`, the multiplication by `(-1) ^ (p (p - 1) / 2)`, once both columns are
identified with `stratifiedVirtualColumn o hΓ B p` at `K`. -/
@[simp]
theorem stratifiedVirtualDoubleComplexIsoKoszul_inv_app_f
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (p : ℤ) :
    ((stratifiedVirtualDoubleComplexIsoKoszul o hΓ B).inv.app K).f p =
      (p * (p - 1) / 2).negOnePow • eqToHom
        ((stratifiedVirtualDoubleComplexKoszul_obj_X o hΓ B K p).trans
          (stratifiedVirtualDoubleComplex_obj_X o hΓ B K p).symm) := by
  simp only [stratifiedVirtualDoubleComplexIsoKoszul, Iso.trans_inv, eqToIso.inv,
    NatTrans.comp_app, HomologicalComplex.comp_f, eqToHom_app, HomologicalComplex.eqToHom_f,
    Functor.mapIso_inv, HomologicalComplex.complexOfFunctorsToFunctorToComplex_map_app_f,
    CochainComplex.ofNegOnePowSmulIso_inv_f, NatTrans.app_zsmul, NatTrans.id_app,
    Units.smul_def, Category.assoc]
  -- by unification: the columns of the two double complexes are those of
  -- `stratifiedVirtualColumn` only after unfolding, so `rw` and `simp` do not see the composites
  exact (congrArg _ (Preadditive.zsmul_comp _ _ _)).trans ((Preadditive.comp_zsmul _ _ _).trans
    (congrArg _ ((congrArg _ (Category.id_comp _)).trans (eqToHom_trans _ _))))

/-- **The change of sign convention.** The isomorphism of K-presheaves of cochain complexes from
the stratified virtual complex to the one with Pardon's signs, induced on total complexes by
`stratifiedVirtualDoubleComplexIsoKoszul`: on the piece of `s`, in every degree, it is the
multiplication by `(-1) ^ (dim s (dim s - 1) / 2)`. So the two sign conventions give isomorphic
stratified virtual complexes. -/
def stratifiedVirtualComplexIsoKoszul :
    stratifiedVirtualComplex o hΓ B ≅ stratifiedVirtualComplexKoszul o hΓ B where
  hom := NatTrans.totalComplex _ (stratifiedVirtualDoubleComplexIsoKoszul o hΓ B).hom
  inv := NatTrans.totalComplex _ (stratifiedVirtualDoubleComplexIsoKoszul o hΓ B).inv
  hom_inv_id := by rw [← NatTrans.totalComplex_comp, Iso.hom_inv_id, NatTrans.totalComplex_id]
  inv_hom_id := by rw [← NatTrans.totalComplex_comp, Iso.inv_hom_id, NatTrans.totalComplex_id]

/-- The isomorphism `stratifiedVirtualComplexIsoKoszul` is the map of total complexes induced by
`stratifiedVirtualDoubleComplexIsoKoszul`. -/
theorem stratifiedVirtualComplexIsoKoszul_hom :
    (stratifiedVirtualComplexIsoKoszul o hΓ B).hom =
      NatTrans.totalComplex _ (stratifiedVirtualDoubleComplexIsoKoszul o hΓ B).hom :=
  (rfl)


/-- **The change of sign convention on the terms.** On a compact set `K`, the isomorphism
`stratifiedVirtualComplexIsoKoszul` is, on the term of the column of index `p` in degree `j`, the
multiplication by `(-1) ^ (p (p - 1) / 2)`. So on the piece of a stratum `s`, in every degree, it
is the multiplication by `(-1) ^ (dim s (dim s - 1) / 2)`. -/
@[reassoc]
theorem ιTotal_stratifiedVirtualComplexIsoKoszul_hom_app_f
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (p j q : ℤ) (h : p + j = q) :
    ((stratifiedVirtualDoubleComplex o hΓ B).obj K).ιTotal (ComplexShape.up ℤ) p j q
        (by simpa using h) ≫ ((stratifiedVirtualComplexIsoKoszul o hΓ B).hom.app K).f q =
      (p * (p - 1) / 2).negOnePow •
        ((eqToHom ((stratifiedVirtualDoubleComplex_obj_X o hΓ B K p).trans
          (stratifiedVirtualDoubleComplexKoszul_obj_X o hΓ B K p).symm)).f j ≫
          ((stratifiedVirtualDoubleComplexKoszul o hΓ B).obj K).ιTotal (ComplexShape.up ℤ) p j q
            (by simpa using h)) := by
  rw [stratifiedVirtualComplexIsoKoszul_hom]
  -- `ιTotal_map` by unification: the total complex is `Functor.totalComplex` at `K`, which `rw`
  -- does not unfold
  refine (HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _).trans ?_
  rw [stratifiedVirtualDoubleComplexIsoKoszul_hom_app_f,
    HomologicalComplex.units_smul_f_apply, Linear.units_smul_comp]

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
