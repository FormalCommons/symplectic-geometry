/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Functor
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.Basic
import SymplecticGeometry.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import SymplecticGeometry.CategoryTheory.Preadditive.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# The stratified double complex

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite poset
`S` with dimension function `dim`, with orientation data `o` over a commutative ring `k`, and let
`B` be a finite set of indices. This file assembles the pieces `stratumVirtualComplex o hΓ B s`
of the strata and the stratum maps `stratumVirtualComplexMap` of
`Topology/ImplicitAtlas/CellLike/Complex/Basic.lean` into a double complex, following Pardon
[Pardon2016], Definition 6.2.2.

* `stratifiedVirtualColumn o hΓ B p`: the column of index `p`, the biproduct in the category of
  K-presheaves of cochain complexes of the pieces of the strata of dimension `p`, each shifted by
  `p` (Mathlib's shift).
* `stratifiedVirtualColumnD o hΓ B p`: the horizontal differential from the column of index `p`
  to that of index `p + 1`, whose components are the shifts of the stratum maps
  (`ι_stratifiedVirtualColumnD_π_of_lt`, `ι_stratifiedVirtualColumnD_π_of_not_lt`).
* `stratifiedVirtualDoubleComplex o hΓ B`: the K-presheaf on `X` of double complexes with these
  columns and differentials, built with `CochainComplex.of` in the category of K-presheaves of
  cochain complexes and `HomologicalComplex.asFunctor`. It has the type of the input of Tau Ceti's
  `TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`.

The square of `stratifiedVirtualColumnD` vanishes
(`stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD`): its component from the piece of `s`
to that of `u` is the shift by `p` of the sum of `stratumVirtualComplexMap_comp`, followed by
identifications of shifts (`shiftFunctorAdd'`) that do not depend on the stratum in between. The
proof has the structure of
`SymplecticGeometry.stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnD`
(`AlgebraicTopology/Singular/StratifiedChains/Along.lean`). On a compact set, the column of index
`p` is the biproduct of the shifted pieces at that set (`stratifiedVirtualDoubleComplexXIso`,
with its components `stratifiedVirtualDoubleComplexXIso_hom_π` and
`ι_stratifiedVirtualDoubleComplexXIso_inv`), and it vanishes when no stratum has dimension `p`
(`isZero_stratifiedVirtualDoubleComplex_obj_X`). This identification is natural in the compact
set: it turns the restriction maps of the double complex into the biproduct of those of the
shifted pieces (`stratifiedVirtualDoubleComplexXIso_hom_naturality` and its inverse form), by the
naturality of evaluation on a biproduct of functors
(`CategoryTheory.Functor.evaluation_mapBiproduct_hom_naturality`). On a
locally compact Hausdorff space, every column is a homotopy K-sheaf
(`isHomotopyKSheaf_stratifiedVirtualColumn`), as a finite biproduct of shifts of pieces.

The signs follow the conventions of `Topology/ImplicitAtlas/CellLike/Complex/Basic.lean`: the
shift by `p` of a column and the total complex's sign cancel, the horizontal differential carries
no sign, and the lines carry no parity, so Pardon's Koszul signs are those of the stratum maps.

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
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k] (o : σ.Orientation k)
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### The columns and their differential -/


/-- **The column of index `p` of the stratified double complex.** The K-presheaf of cochain
complexes on `X` that is the finite biproduct, over the strata `s` with `dim s = p`, of the piece
of `s` shifted by `p` (Mathlib's shift). The term of degree `q` of the piece of `s` is thus in
degree `q - p` of the column, and in total degree `q` of the double complex. -/
abbrev stratifiedVirtualColumn (p : ℤ) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  ⨁ fun s : {s : S // dim s = p} ↦
    stratumVirtualComplex o hΓ B s.val ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p

/-- **The horizontal differential of the stratified double complex**, from the column of index
`p` to that of index `p + 1`. Its component from the piece of `s` to that of `t` is, for `s < t`,
the shift by `p` of the stratum map `stratumVirtualComplexMap`, followed by the identification of
the shift by `1` and then by `p` with the shift by `p + 1` (`shiftFunctorAdd'`), and zero
otherwise (`ι_stratifiedVirtualColumnD_π_of_lt`, `ι_stratifiedVirtualColumnD_π_of_not_lt`). -/
def stratifiedVirtualColumnD (p : ℤ) :
    stratifiedVirtualColumn o hΓ B p ⟶ stratifiedVirtualColumn o hΓ B (p + 1) :=
  -- Mathlib's `biproduct.matrix` asks for the index type of the target to be in `Type`, and `S`
  -- is in any universe, so the matrix is written with `biproduct.desc` and `biproduct.lift`.
  open scoped Classical in
  biproduct.desc fun (s : {s : S // dim s = p}) ↦
    biproduct.lift fun (t : {t : S // dim t = p + 1}) ↦
      if hst : s.val < t.val then
        Functor.whiskerRight
            (stratumVirtualComplexMap o hΓ B hst (by rw [s.property, t.property]))
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) ≫
          Functor.whiskerLeft (stratumVirtualComplex o hΓ B t.val)
            (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1) (by ring)).inv
      else 0

/-- The horizontal differential is the matrix, written with `biproduct.desc` and
`biproduct.lift`, of the shifted stratum maps followed by `shiftFunctorAdd'` for `s < t`, and of
zero otherwise. -/
theorem stratifiedVirtualColumnD_def (p : ℤ) :
    stratifiedVirtualColumnD o hΓ B p =
      open scoped Classical in
      biproduct.desc fun (s : {s : S // dim s = p}) ↦
        biproduct.lift fun (t : {t : S // dim t = p + 1}) ↦
          if hst : s.val < t.val then
            Functor.whiskerRight
                (stratumVirtualComplexMap o hΓ B hst (by rw [s.property, t.property]))
                (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) ≫
              Functor.whiskerLeft (stratumVirtualComplex o hΓ B t.val)
                (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1) (by ring)).inv
          else 0 :=
  (rfl)

/-- The component of `stratifiedVirtualColumnD` from the piece of `s` to that of `t > s` is the
shift by `p` of the stratum map followed by `shiftFunctorAdd'`. -/
@[reassoc]
theorem ι_stratifiedVirtualColumnD_π_of_lt (p : ℤ) (s : {s : S // dim s = p})
    (t : {t : S // dim t = p + 1}) (hst : s.val < t.val) :
    biproduct.ι _ s ≫ stratifiedVirtualColumnD o hΓ B p ≫ biproduct.π _ t =
      Functor.whiskerRight
          (stratumVirtualComplexMap o hΓ B hst (by rw [s.property, t.property]))
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) ≫
        Functor.whiskerLeft (stratumVirtualComplex o hΓ B t.val)
          (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1) (by ring)).inv := by
  rw [stratifiedVirtualColumnD, biproduct.ι_desc_assoc, biproduct.lift_π]
  simp only [hst, ↓reduceDIte]

/-- The component of `stratifiedVirtualColumnD` from the piece of `s` to that of `t` vanishes
unless `s < t`. -/
@[reassoc]
theorem ι_stratifiedVirtualColumnD_π_of_not_lt (p : ℤ) (s : {s : S // dim s = p})
    (t : {t : S // dim t = p + 1}) (hst : ¬s.val < t.val) :
    biproduct.ι _ s ≫ stratifiedVirtualColumnD o hΓ B p ≫ biproduct.π _ t = 0 := by
  rw [stratifiedVirtualColumnD, biproduct.ι_desc_assoc, biproduct.lift_π]
  simp only [hst, ↓reduceDIte]

/-- **The components of the horizontal differential.** The component of
`stratifiedVirtualColumnD` from the piece of `s` to that of `t` is, for `s < t`, the shift by `p`
of the stratum map followed by `shiftFunctorAdd'`, and zero otherwise. The case split is by any
decidability instance of `<` on the strata. -/
@[reassoc]
theorem ι_stratifiedVirtualColumnD_π [DecidableRel (α := S) (· < ·)] (p : ℤ)
    (s : {s : S // dim s = p}) (t : {t : S // dim t = p + 1}) :
    biproduct.ι _ s ≫ stratifiedVirtualColumnD o hΓ B p ≫ biproduct.π _ t =
      if hst : s.val < t.val then
        Functor.whiskerRight
            (stratumVirtualComplexMap o hΓ B hst (by rw [s.property, t.property]))
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) ≫
          Functor.whiskerLeft (stratumVirtualComplex o hΓ B t.val)
            (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1) (by ring)).inv
      else 0 := by
  split_ifs with hst
  · exact ι_stratifiedVirtualColumnD_π_of_lt o hΓ B p s t hst
  · exact ι_stratifiedVirtualColumnD_π_of_not_lt o hΓ B p s t hst

include hΓ in
/-- **The columns are homotopy K-sheaves.** If `X` is Hausdorff and locally compact, the column
of index `p` of the stratified double complex is a homotopy K-sheaf: it is a finite biproduct of
shifts of pieces, which are homotopy K-sheaves (`isHomotopyKSheaf_stratumVirtualComplex`). -/
theorem isHomotopyKSheaf_stratifiedVirtualColumn [T2Space X] [LocallyCompactSpace X] (p : ℤ) :
    (stratifiedVirtualColumn o hΓ B p).IsHomotopyKSheaf :=
  TopCat.KPresheaf.isHomotopyKSheaf_of_isColimit_cofan (biproduct.isColimit _) fun s ↦
    (isHomotopyKSheaf_stratumVirtualComplex o hΓ B s.val).comp_shiftFunctor p

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

/-! ### The stratified double complex -/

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

/-- **The square of the horizontal differential vanishes.** The component from the piece of `s` to
that of `u` of the composite of two horizontal differentials is the shift by `p` of the sum that
`stratumVirtualComplexMap_comp` shows to vanish, followed by identifications of shifts that do not
depend on the stratum in between. -/
theorem stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD (p : ℤ) :
    stratifiedVirtualColumnD o hΓ B p ≫ stratifiedVirtualColumnD o hΓ B (p + 1) = 0 := by
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun s ↦ biproduct.hom_ext _ _ fun u ↦ ?_
  simp only [comp_zero, zero_comp, Category.assoc]
  rw [biproduct.ι_comp_comp_π_eq_sum]
  simp only [Category.assoc]
  let G (n : ℤ) (s : {s : S // dim s = n}) :=
    stratumVirtualComplex o hΓ B s.val ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) n
  -- the composite through the piece of `t`, as the shift of a composite of stratum maps
  have hι : ∀ t, biproduct.ι _ s ≫ stratifiedVirtualColumnD o hΓ B p ≫
      biproduct.π (G (p + 1)) t ≫
      biproduct.ι (G (p + 1)) t ≫ stratifiedVirtualColumnD o hΓ B (p + 1) ≫ biproduct.π _ u =
      Functor.whiskerRight
        (if h : s.val < t.val ∧ t.val < u.val then
          stratumVirtualComplexMap o hΓ B h.1 (by rw [s.property, t.property]) ≫
            Functor.whiskerRight
              (stratumVirtualComplexMap o hΓ B h.2 (by rw [t.property, u.property]))
              (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))
        else 0) (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) ≫
        Functor.whiskerLeft (stratumVirtualComplex o hΓ B u.val ⋙
            shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))
          (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1) (by ring)).inv ≫
        Functor.whiskerLeft (stratumVirtualComplex o hΓ B u.val)
          (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 (p + 1) (p + 1 + 1)
            (by ring)).inv := by
    intro t
    dsimp only [G]
    by_cases hst : s.val < t.val
    · by_cases htu : t.val < u.val
      · rw [ι_stratifiedVirtualColumnD_π_of_lt_assoc o hΓ B p s t hst,
          ι_stratifiedVirtualColumnD_π_of_lt o hΓ B (p + 1) t u htu]
        simp only [hst, htu, and_self, ↓reduceDIte, Functor.whiskerRight_comp, Category.assoc]
        rw [Functor.whiskerLeft_comp_whiskerRight_assoc]
        -- the two sides differ by the whiskering by `shiftFunctor 1` and then `shiftFunctor p`
        -- against the whiskering by their composite, equal up to associators, which are identities
        rfl
      · rw [ι_stratifiedVirtualColumnD_π_of_not_lt o hΓ B (p + 1) t u htu]
        simp [htu]
    · rw [ι_stratifiedVirtualColumnD_π_of_not_lt_assoc o hΓ B p s t hst]
      simp [hst]
  refine (Finset.sum_congr rfl fun t _ ↦ hι t).trans ?_
  rw [← Preadditive.sum_comp]
  convert zero_comp
  simp only [← Functor.whiskeringRight_obj_map]
  refine (Functor.map_sum _ _ _).symm.trans ((congrArg _ ?_).trans (Functor.map_zero _ _ _))
  have hcomp := stratumVirtualComplexMap_comp o hΓ B (s := s.val) (u := u.val)
    (by rw [s.property, u.property]; ring)
  rw [finsum_eq_sum_of_fintype] at hcomp
  refine Eq.trans ?_ hcomp
  -- the strata between `s` and `u` of dimension `p + 1`, among those of dimension `p + 1`
  let e : {t : S // s.val < t ∧ t < u.val ∧ dim t = dim s.val + 1} →
      {t : S // dim t = p + 1} :=
    fun t ↦ ⟨t.val, by rw [t.property.2.2, s.property]⟩
  have he : Function.Injective e := fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
  symm
  apply Fintype.sum_of_injective e he
  · intro t ht
    rw [dite_eq_right_iff]
    exact fun h ↦ absurd ⟨⟨t.val, h.1, h.2, by rw [t.property, s.property]⟩, rfl⟩ ht
  · intro t
    simp only [e, t.property.1, t.property.2.1, and_self, ↓reduceDIte,
      Functor.whiskeringRight_obj_map]

/-- **The stratified double complex.** The K-presheaf on `X` of double complexes whose column of
index `p` is `stratifiedVirtualColumn o hΓ B p`, the sum of the pieces of the strata of dimension
`p` shifted by `p`, and whose horizontal differential is `stratifiedVirtualColumnD`, given by the
stratum maps. Its total complex has in degree `q` the sum, over all strata, of the terms of
degree `q` of their pieces. This is the double complex of Pardon [Pardon2016], Definition 6.2.2,
with ungraded lines, whose Koszul signs the stratum maps carry; see the module docstring. -/
def stratifiedVirtualDoubleComplex :
    TopCat.KPresheaf
      (HomologicalComplex₂ (ModuleCat.{u} k) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
      (TopCat.of X) :=
  (CochainComplex.of (stratifiedVirtualColumn o hΓ B) (stratifiedVirtualColumnD o hΓ B)
    (stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD o hΓ B)).asFunctor

/-- The stratified double complex is the functor given by the cochain complex of K-presheaves
with columns `stratifiedVirtualColumn` and differential `stratifiedVirtualColumnD`. -/
theorem stratifiedVirtualDoubleComplex_def :
    stratifiedVirtualDoubleComplex o hΓ B =
      (CochainComplex.of (stratifiedVirtualColumn o hΓ B) (stratifiedVirtualColumnD o hΓ B)
        (stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD o hΓ B)).asFunctor :=
  (rfl)

/-- The column of index `p` of the stratified double complex, as a K-presheaf of cochain
complexes, is `stratifiedVirtualColumn o hΓ B p`. -/
theorem stratifiedVirtualDoubleComplex_comp_eval (p : ℤ) :
    stratifiedVirtualDoubleComplex o hΓ B ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) p =
      stratifiedVirtualColumn o hΓ B p :=
  (rfl)

/-- On a compact set `K`, the column of index `p` of the stratified double complex is that of
`stratifiedVirtualColumn o hΓ B p`. -/
@[simp]
theorem stratifiedVirtualDoubleComplex_obj_X (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ)
    (p : ℤ) :
    ((stratifiedVirtualDoubleComplex o hΓ B).obj K).X p =
      (stratifiedVirtualColumn o hΓ B p).obj K :=
  (rfl)

/-- On a compact set `K`, the horizontal differential of the stratified double complex from the
column of index `p` to that of index `p + 1` is `stratifiedVirtualColumnD` at `K`, once the
columns are identified by `stratifiedVirtualDoubleComplex_obj_X`. -/
@[simp]
theorem stratifiedVirtualDoubleComplex_obj_d (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ)
    (p : ℤ) :
    ((stratifiedVirtualDoubleComplex o hΓ B).obj K).d p (p + 1) =
      eqToHom (stratifiedVirtualDoubleComplex_obj_X o hΓ B K p) ≫
        (stratifiedVirtualColumnD o hΓ B p).app K ≫
          eqToHom (stratifiedVirtualDoubleComplex_obj_X o hΓ B K (p + 1)).symm := by
  -- the two `eqToHom` are identities by unfolding `stratifiedVirtualDoubleComplex`, so this is
  -- `CochainComplex.of_d` at `K`
  exact (congrArg (NatTrans.app · K) (CochainComplex.of_d _ _ p)).trans (Category.id_comp _).symm
    |>.trans (congrArg _ (Category.comp_id _).symm)

/-- **The columns of the stratified double complex on a compact set.** On a compact set `K`, the
column of index `p` is the biproduct, over the strata `s` with `dim s = p`, of the pieces of `s`
at `K` shifted by `p`: evaluation at `K` preserves biproducts. -/
def stratifiedVirtualDoubleComplexXIso (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ)
    (p : ℤ) :
    ((stratifiedVirtualDoubleComplex o hΓ B).obj K).X p ≅
      ⨁ fun s : {s : S // dim s = p} ↦ ((stratumVirtualComplex o hΓ B s.val).obj K)⟦p⟧ :=
  eqToIso (stratifiedVirtualDoubleComplex_obj_X o hΓ B K p) ≪≫
    ((evaluation _ _).obj K).mapBiproduct _

/-- The identification of a column on a compact set with the biproduct is that of
`stratifiedVirtualDoubleComplex_obj_X` followed by the commutation of the evaluation at `K` with
the biproduct (`Functor.mapBiproduct`). -/
theorem stratifiedVirtualDoubleComplexXIso_def
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (p : ℤ) :
    stratifiedVirtualDoubleComplexXIso o hΓ B K p =
      eqToIso (stratifiedVirtualDoubleComplex_obj_X o hΓ B K p) ≪≫
        ((evaluation _ _).obj K).mapBiproduct _ :=
  (rfl)

/-- The component of `stratifiedVirtualDoubleComplexXIso` at the stratum `s` is the projection
of the column onto the shifted piece of `s`, evaluated at `K`. -/
@[reassoc (attr := simp)]
theorem stratifiedVirtualDoubleComplexXIso_hom_π
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (p : ℤ) (s : {s : S // dim s = p}) :
    (stratifiedVirtualDoubleComplexXIso o hΓ B K p).hom ≫ biproduct.π _ s =
      eqToHom (stratifiedVirtualDoubleComplex_obj_X o hΓ B K p) ≫
        (biproduct.π (fun s : {s : S // dim s = p} ↦ stratumVirtualComplex o hΓ B s.val ⋙
          shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) s).app K := by
  rw [stratifiedVirtualDoubleComplexXIso_def, Iso.trans_hom, eqToIso.hom, Functor.mapBiproduct_hom,
    Category.assoc]
  exact congrArg (_ ≫ ·) (biproduct.lift_π _ _)

/-- The inclusion of the shifted piece of `s` into the biproduct, followed by the inverse of
`stratifiedVirtualDoubleComplexXIso`, is the inclusion of that piece into the column, evaluated
at `K`. -/
@[reassoc (attr := simp)]
theorem ι_stratifiedVirtualDoubleComplexXIso_inv
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (p : ℤ) (s : {s : S // dim s = p}) :
    biproduct.ι _ s ≫ (stratifiedVirtualDoubleComplexXIso o hΓ B K p).inv =
      (biproduct.ι (fun s : {s : S // dim s = p} ↦ stratumVirtualComplex o hΓ B s.val ⋙
          shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) s).app K ≫
        eqToHom (stratifiedVirtualDoubleComplex_obj_X o hΓ B K p).symm := by
  rw [stratifiedVirtualDoubleComplexXIso_def, Iso.trans_inv, eqToIso.inv, Functor.mapBiproduct_inv]
  exact biproduct.ι_desc_assoc _ _ _

/-- For a map `f : K ⟶ K'` of compact sets (an inclusion `K' ⊆ K`), the restriction of the
stratified double complex on the column of index `p` is that of `stratifiedVirtualColumn o hΓ B p`,
once the columns are identified by `stratifiedVirtualDoubleComplex_obj_X`. -/
theorem stratifiedVirtualDoubleComplex_map_f
    {K K' : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ K') (p : ℤ) :
    ((stratifiedVirtualDoubleComplex o hΓ B).map f).f p =
      eqToHom (stratifiedVirtualDoubleComplex_obj_X o hΓ B K p) ≫
        (stratifiedVirtualColumn o hΓ B p).map f ≫
          eqToHom (stratifiedVirtualDoubleComplex_obj_X o hΓ B K' p).symm := by
  -- the two `eqToHom` are identities by unfolding `stratifiedVirtualDoubleComplex`, and the map of
  -- `HomologicalComplex.asFunctor` in degree `p` is the map of the column
  exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)

/-- **Naturality of the columns on compact sets.** For a map `f : K ⟶ K'` of compact sets, the
identification `stratifiedVirtualDoubleComplexXIso` of the column of index `p` with the biproduct
of the shifted pieces turns the restriction of the stratified double complex into the biproduct
of the restrictions of the shifted pieces. -/
@[reassoc (attr := simp)]
theorem stratifiedVirtualDoubleComplexXIso_hom_naturality
    {K K' : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ K') (p : ℤ) :
    ((stratifiedVirtualDoubleComplex o hΓ B).map f).f p ≫
        (stratifiedVirtualDoubleComplexXIso o hΓ B K' p).hom =
      (stratifiedVirtualDoubleComplexXIso o hΓ B K p).hom ≫
        biproduct.map fun s : {s : S // dim s = p} ↦
          ((stratumVirtualComplex o hΓ B s.val).map f)⟦p⟧' := by
  rw [stratifiedVirtualDoubleComplex_map_f, stratifiedVirtualDoubleComplexXIso_def,
    stratifiedVirtualDoubleComplexXIso_def, Iso.trans_hom, Iso.trans_hom, eqToIso.hom,
    eqToIso.hom, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Functor.evaluation_mapBiproduct_hom_naturality]
  -- the two sides differ only in how the summands are written: evaluated at `K` and `K'`, or
  -- as the shifted pieces at `K` and `K'`, and the map of a composite of functors
  rfl

/-- **Naturality of the columns on compact sets**, for the inverse of
`stratifiedVirtualDoubleComplexXIso`: the biproduct of the restrictions of the shifted pieces,
followed by the inverse at `K'`, is the inverse at `K` followed by the restriction of the
stratified double complex. -/
@[reassoc (attr := simp)]
theorem stratifiedVirtualDoubleComplexXIso_inv_naturality
    {K K' : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ K') (p : ℤ) :
    (biproduct.map fun s : {s : S // dim s = p} ↦
        ((stratumVirtualComplex o hΓ B s.val).map f)⟦p⟧') ≫
        (stratifiedVirtualDoubleComplexXIso o hΓ B K' p).inv =
      (stratifiedVirtualDoubleComplexXIso o hΓ B K p).inv ≫
        ((stratifiedVirtualDoubleComplex o hΓ B).map f).f p := by
  rw [Iso.comp_inv_eq, Category.assoc, stratifiedVirtualDoubleComplexXIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- **The columns of index without strata vanish.** If no stratum has dimension `p`, then the
column of index `p` of the stratified double complex is zero on every compact set. -/
theorem isZero_stratifiedVirtualDoubleComplex_obj_X {p : ℤ} (hp : ∀ s, dim s ≠ p)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    IsZero (((stratifiedVirtualDoubleComplex o hΓ B).obj K).X p) := by
  rw [stratifiedVirtualDoubleComplex_obj_X]
  have : IsEmpty {s : S // dim s = p} := ⟨fun s ↦ hp s.val s.property⟩
  exact (TauCeti.isZero_biproduct_of_isEmpty _).obj K

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
