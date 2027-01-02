/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.Double
public import TauCeti.Algebra.Homology.TotalComplex.Functor
import SymplecticGeometry.Algebra.Homology.TotalComplex.Biproduct
import SymplecticGeometry.CategoryTheory.Preadditive.Biproducts

/-!
# The stratified virtual complex

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite poset
`S` with dimension function `dim`, with orientation data `o` over a commutative ring `k`, and let
`B` be a finite set of indices. This file defines the stratified virtual complex of Pardon
[Pardon2016], Definition 6.2.2, as the total complex of the stratified double complex
`stratifiedVirtualDoubleComplex o hΓ B` of `Topology/ImplicitAtlas/CellLike/Complex/Double.lean`,
and describes it piece by piece.

* `stratifiedVirtualComplex o hΓ B`: the K-presheaf on `X` of cochain complexes
  `K ↦ Tot (stratifiedVirtualDoubleComplex o hΓ B K)`, in the form
  (`CategoryTheory.Functor.totalComplex`) that Tau Ceti's
  `TopCat.KPresheaf.isHomotopyKSheaf_totalComplex` concludes about.
* `stratifiedVirtualComplexι o hΓ B K s q`: on a compact set `K`, the inclusion of the term of
  degree `q` of the piece `stratumVirtualComplex o hΓ B s` into degree `q` of the total. It goes
  through the term of degree `q - dim s` of the column of index `dim s`, which holds the piece of
  `s` shifted by `dim s`; `stratifiedVirtualComplexι_eq` writes it through any column index `p`
  with `dim s = p`.
* `stratifiedVirtualComplex_hom_ext`: morphisms out of a degree of the total agree when they agree
  on each piece, from `HomologicalComplex₂.total.hom_ext_of_iso_biproduct`.
* `stratifiedVirtualComplexXIso o hΓ B K q`: degree `q` of the total on `K` is the biproduct over
  all strata `s` of the terms of degree `q` of the pieces: each stratum sits in the column of
  index `dim s`, and the columns of the other indices vanish
  (`isZero_stratifiedVirtualDoubleComplex_obj_X`).
* `stratifiedVirtualComplexι_naturality` and `stratifiedVirtualComplexXIso_hom_naturality`: the
  inclusions of the pieces and the identification of the degrees commute with the restriction
  maps to a smaller compact set, those of the total on one side and those of the pieces on the
  other. A morphism of K-presheaves out of the stratified virtual complex is checked through
  these. They are `simp` lemmas, with the restriction of the total written as `simp` writes it,
  `HomologicalComplex₂.total.map` of that of the double complex (`Functor.totalComplex_map`),
  and those of the pieces left as `(stratumVirtualComplex o hΓ B s).map f`.
* `stratifiedVirtualComplexι_D₂` and `stratifiedVirtualComplexι_D₁`: on the piece of `s`, the
  vertical part of the differential is the differential of the piece, and the horizontal part is
  the sum of the stratum maps `stratumVirtualComplexMap` to the strata `t > s` with
  `dim t = dim s + 1`; `stratifiedVirtualComplexι_d` adds them up.
* `isHomotopyKSheaf_stratifiedVirtualComplex`: on a locally compact Hausdorff space, the
  stratified virtual complex is a homotopy K-sheaf, by Tau Ceti's
  `TopCat.KPresheaf.isHomotopyKSheaf_totalComplex` (Pardon's Lemma A.2.11), since its columns
  are homotopy K-sheaves and vanish outside the finite range of `dim`.

So the differential carries no sign: the sign `(-1) ^ dim s` that the shift by `dim s` puts on the
differential of the piece cancels the sign `ComplexShape.ε₂` of Mathlib's total complex, and the
horizontal differential has sign `ComplexShape.ε₁ = 1`. This is the description of Pardon's
Definition 6.2.2. The lines here have no parity, but the stratum maps carry Pardon's Koszul signs
(see the module docstring of `Topology/ImplicitAtlas/CellLike/Complex/Basic.lean`). The statements
and proofs follow `SymplecticGeometry.stratifiedChainsAlongι`,
`SymplecticGeometry.stratifiedChainsAlong_hom_ext`, `SymplecticGeometry.stratifiedChainsAlongι_D₂`
and `SymplecticGeometry.stratifiedChainsAlongι_D₁`
(`AlgebraicTopology/Singular/StratifiedChains/Along.lean`), for the stratified chains of a
manifold.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.2.2
  and Lemma A.2.11.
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

/-- **The stratified virtual complex.** The K-presheaf on `X` of cochain complexes whose value on
a compact set `K` is the total complex of the stratified double complex at `K`. On `K`, its
degree `q` is the sum over all strata `s` of the terms of degree `q` of the pieces
`stratumVirtualComplex o hΓ B s` (`stratifiedVirtualComplexXIso`), and its differential is the
differential of each piece plus the stratum maps `stratumVirtualComplexMap` from `s` to the
strata `t > s` with `dim t = dim s + 1` (`stratifiedVirtualComplexι_d`). This is the stratified
virtual complex of Pardon [Pardon2016], Definition 6.2.2, with ungraded lines; its signs are
Pardon's Koszul signs, which the stratum maps carry.

Milestone: *Implicit atlas with cell-like stratification* (`M6EWJ`, `6DN98@1`), the stratified
complex. -/
abbrev stratifiedVirtualComplex :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  (stratifiedVirtualDoubleComplex o hΓ B).totalComplex (ComplexShape.up ℤ)

variable (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ)

/-- The inclusion of the degree-`q` term of the piece of the stratum `s` into degree `q` of the
stratified virtual complex, on a compact set `K`. It goes through the term of degree `q - dim s`
of the piece shifted by `dim s`, in the column of index `dim s` of the stratified double
complex. -/
def stratifiedVirtualComplexι (s : S) (q : ℤ) :
    ((stratumVirtualComplex o hΓ B s).obj K).X q ⟶
      ((stratifiedVirtualComplex o hΓ B).obj K).X q :=
  (CochainComplex.shiftFunctorObjXIso _ (dim s) (q - dim s) q (by ring)).inv ≫
    (biproduct.ι (fun t : {t : S // dim t = dim s} ↦
      ((stratumVirtualComplex o hΓ B t.val).obj K)⟦dim s⟧) ⟨s, rfl⟩).f (q - dim s) ≫
    (stratifiedVirtualDoubleComplexXIso o hΓ B K (dim s)).inv.f (q - dim s) ≫
    ((stratifiedVirtualDoubleComplex o hΓ B).obj K).ιTotal (ComplexShape.up ℤ) (dim s)
      (q - dim s) q (by simp)

/-- The inclusion of the piece of `s` into the stratified virtual complex, written through the
term of degree `j` of the column of index `p`, for any `p` and `j` with `dim s = p` and
`p + j = q`. -/
theorem stratifiedVirtualComplexι_eq (s : S) {p j q : ℤ} (hs : dim s = p) (h : p + j = q) :
    stratifiedVirtualComplexι o hΓ B K s q =
      (CochainComplex.shiftFunctorObjXIso _ p j q (by omega)).inv ≫
        (biproduct.ι (fun t : {t : S // dim t = p} ↦
          ((stratumVirtualComplex o hΓ B t.val).obj K)⟦p⟧) ⟨s, hs⟩).f j ≫
        (stratifiedVirtualDoubleComplexXIso o hΓ B K p).inv.f j ≫
        ((stratifiedVirtualDoubleComplex o hΓ B).obj K).ιTotal (ComplexShape.up ℤ) p j q
          (by simpa using h) := by
  subst hs
  obtain rfl : j = q - dim s := by omega
  rfl

/-- `stratifiedVirtualComplexι_eq`, followed by a morphism out of degree `q` of the stratified
virtual complex. -/
theorem stratifiedVirtualComplexι_eq_assoc (s : S) {p j q : ℤ} (hs : dim s = p) (h : p + j = q)
    {M : ModuleCat.{u} k} (f : ((stratifiedVirtualComplex o hΓ B).obj K).X q ⟶ M) :
    stratifiedVirtualComplexι o hΓ B K s q ≫ f =
      (CochainComplex.shiftFunctorObjXIso _ p j q (by omega)).inv ≫
        (biproduct.ι (fun t : {t : S // dim t = p} ↦
          ((stratumVirtualComplex o hΓ B t.val).obj K)⟦p⟧) ⟨s, hs⟩).f j ≫
        (stratifiedVirtualDoubleComplexXIso o hΓ B K p).inv.f j ≫
        ((stratifiedVirtualDoubleComplex o hΓ B).obj K).ιTotal (ComplexShape.up ℤ) p j q
          (by simpa using h) ≫ f := by
  subst hs
  obtain rfl : j = q - dim s := by omega
  -- `simp only [Category.assoc]` fails: `f` starts at degree `q` of `stratifiedVirtualComplex`,
  -- `ιTotal` ends at the same degree written as `total`, and only unification identifies them
  exact (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
    congrArg (_ ≫ ·) (Category.assoc _ _ _)

/-- **Morphisms out of the stratified virtual complex.** Morphisms out of degree `q` of the
stratified virtual complex on a compact set agree when they agree on the degree-`q` term of the
piece of every stratum. -/
theorem stratifiedVirtualComplex_hom_ext {q : ℤ} {M : ModuleCat.{u} k}
    {f g : ((stratifiedVirtualComplex o hΓ B).obj K).X q ⟶ M}
    (H : ∀ s : S, stratifiedVirtualComplexι o hΓ B K s q ≫ f =
      stratifiedVirtualComplexι o hΓ B K s q ≫ g) :
    f = g :=
  HomologicalComplex₂.total.hom_ext_of_iso_biproduct _ _
    (stratifiedVirtualDoubleComplexXIso o hΓ B K) fun p j hpj t ↦ by
      have h := H t.val
      rw [stratifiedVirtualComplexι_eq_assoc o hΓ B K t.val t.property (by simpa using hpj),
        stratifiedVirtualComplexι_eq_assoc o hΓ B K t.val t.property (by simpa using hpj)] at h
      simpa only [Iso.cancel_iso_inv_left] using h

/-- The inclusion of the piece of `s`, followed by the morphism out of the total complex that is
the inclusion of the summand of `s` on its piece: a step of `stratifiedVirtualComplexXIso`. -/
private theorem stratifiedVirtualComplexι_totalDescOfIsoBiproduct (s : S) (q : ℤ) :
    stratifiedVirtualComplexι o hΓ B K s q ≫
        HomologicalComplex₂.totalDescOfIsoBiproduct _ _
          (stratifiedVirtualDoubleComplexXIso o hΓ B K) (fun p j hpj t ↦
            (CochainComplex.shiftFunctorObjXIso _ p j q (by simp at hpj; omega)).hom ≫
              biproduct.ι (fun s : S ↦ ((stratumVirtualComplex o hΓ B s).obj K).X q) t.val) =
      biproduct.ι (fun s : S ↦ ((stratumVirtualComplex o hΓ B s).obj K).X q) s := by
  have h := HomologicalComplex₂.ι_totalDescOfIsoBiproduct (n := q) _ (ComplexShape.up ℤ)
    (stratifiedVirtualDoubleComplexXIso o hΓ B K) (fun p j hpj t ↦
      (CochainComplex.shiftFunctorObjXIso _ p j q (by simp at hpj; omega)).hom ≫
        biproduct.ι (fun s : S ↦ ((stratumVirtualComplex o hΓ B s).obj K).X q) t.val)
    (dim s) (q - dim s) (by simp) ⟨s, rfl⟩
  refine (stratifiedVirtualComplexι_eq_assoc o hΓ B K s rfl (j := q - dim s) (by ring) _).trans ?_
  rw [h, Iso.inv_hom_id_assoc]

/-- **The degrees of the stratified virtual complex.** On a compact set `K`, degree `q` of the
stratified virtual complex is the biproduct, over all strata `s`, of the terms of degree `q` of
the pieces of `s` at `K`. Its inverse is given by the inclusions `stratifiedVirtualComplexι`. -/
def stratifiedVirtualComplexXIso (q : ℤ) :
    ((stratifiedVirtualComplex o hΓ B).obj K).X q ≅
      ⨁ fun s : S ↦ ((stratumVirtualComplex o hΓ B s).obj K).X q where
  hom := HomologicalComplex₂.totalDescOfIsoBiproduct _ _
    (stratifiedVirtualDoubleComplexXIso o hΓ B K) fun p j hpj t ↦
      (CochainComplex.shiftFunctorObjXIso _ p j q (by simp at hpj; omega)).hom ≫
        biproduct.ι (fun s : S ↦ ((stratumVirtualComplex o hΓ B s).obj K).X q) t.val
  inv := biproduct.desc fun s ↦ stratifiedVirtualComplexι o hΓ B K s q
  -- `hom` and `inv` meet at the two forms of degree `q` of the total, which `rw` and `simp` do not
  -- identify: `Category.assoc` is applied by unification instead
  hom_inv_id := stratifiedVirtualComplex_hom_ext o hΓ B K fun s ↦
    (Category.assoc _ _ _).symm.trans (by
      rw [stratifiedVirtualComplexι_totalDescOfIsoBiproduct, biproduct.ι_desc, Category.comp_id])
  inv_hom_id := biproduct.hom_ext' _ _ fun s ↦
    (Category.assoc _ _ _).symm.trans (by
      rw [biproduct.ι_desc, Category.comp_id, stratifiedVirtualComplexι_totalDescOfIsoBiproduct])

/-- The inclusion of the piece of `s`, followed by `stratifiedVirtualComplexXIso`, is the
inclusion of the summand of `s` into the biproduct. -/
@[reassoc (attr := simp)]
theorem stratifiedVirtualComplexι_stratifiedVirtualComplexXIso_hom (s : S) (q : ℤ) :
    stratifiedVirtualComplexι o hΓ B K s q ≫ (stratifiedVirtualComplexXIso o hΓ B K q).hom =
      biproduct.ι (fun s : S ↦ ((stratumVirtualComplex o hΓ B s).obj K).X q) s :=
  stratifiedVirtualComplexι_totalDescOfIsoBiproduct o hΓ B K s q

/-- The inverse of `stratifiedVirtualComplexXIso` is, on the summand of `s`, the inclusion of the
piece of `s`. -/
@[reassoc (attr := simp)]
theorem ι_stratifiedVirtualComplexXIso_inv (s : S) (q : ℤ) :
    biproduct.ι (fun s : S ↦ ((stratumVirtualComplex o hΓ B s).obj K).X q) s ≫
        (stratifiedVirtualComplexXIso o hΓ B K q).inv =
      stratifiedVirtualComplexι o hΓ B K s q :=
  biproduct.ι_desc _ _

variable {K} in
/-- **Naturality of the inclusions of the pieces.** For a map `f : K ⟶ K'` of compact sets (an
inclusion `K' ⊆ K`), the inclusion of the degree-`q` term of the piece of `s` at `K`, followed by
the restriction of the stratified virtual complex, is the restriction of the piece followed by
its inclusion at `K'`.

The restriction of the stratified virtual complex is written `total.map` of that of the
stratified double complex, the form to which `simp` brings it (`Functor.totalComplex_map`), and
the composite is typed as a morphism into degree `q` of `stratifiedVirtualComplex o hΓ B` at
`K'`, as it is in a goal, so that `simp` can use the lemma. -/
@[simp]
theorem stratifiedVirtualComplexι_naturality {K' : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ}
    (f : K ⟶ K') (s : S) (q : ℤ) :
    (stratifiedVirtualComplexι o hΓ B K s q ≫
        (HomologicalComplex₂.total.map ((stratifiedVirtualDoubleComplex o hΓ B).map f)
          (ComplexShape.up ℤ)).f q :
        _ ⟶ ((stratifiedVirtualComplex o hΓ B).obj K').X q) =
      ((stratumVirtualComplex o hΓ B s).map f).f q ≫ stratifiedVirtualComplexι o hΓ B K' s q := by
  refine (stratifiedVirtualComplexι_eq_assoc o hΓ B K s rfl (j := q - dim s) (by ring) _).trans ?_
  -- the restriction of the stratified virtual complex is `total.map` of that of the double
  -- complex (`Functor.totalComplex_map`), which `rw` does not see on the total written as
  -- `stratifiedVirtualComplex`: `ιTotal_map` is applied by unification instead
  refine (congrArg (_ ≫ _ ≫ _ ≫ ·) (HomologicalComplex₂.ιTotal_map _ _
    ((stratifiedVirtualDoubleComplex o hΓ B).map f) _ (dim s) (q - dim s) q
      (by simp))).trans ?_
  rw [stratifiedVirtualComplexι_eq o hΓ B K' s rfl (j := q - dim s) (by ring),
    ← HomologicalComplex.comp_f_assoc (stratifiedVirtualDoubleComplexXIso o hΓ B K (dim s)).inv,
    ← stratifiedVirtualDoubleComplexXIso_inv_naturality, HomologicalComplex.comp_f_assoc,
    ← HomologicalComplex.comp_f_assoc (biproduct.ι _ _), biproduct.ι_map,
    HomologicalComplex.comp_f_assoc]
  simp only [CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorObjXIso,
    ← HomologicalComplex.XIsoOfEq_inv_naturality_assoc]
  -- the two sides differ only in the implicit target of `≫`, degree `q` of the total written as
  -- `total` or as `stratifiedVirtualComplex`, which agree by unfolding `Functor.totalComplex`
  rfl

variable {K} in
/-- `stratifiedVirtualComplexι_naturality`, followed by a morphism out of degree `q` of the
stratified virtual complex at `K'`. It is stated by hand rather than by `reassoc`, so that the
middle object of the composite with the restriction is degree `q` of
`stratifiedVirtualComplex o hΓ B` at `K'`, as it is in a goal. -/
@[simp]
theorem stratifiedVirtualComplexι_naturality_assoc
    {K' : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ K') (s : S) (q : ℤ)
    {M : ModuleCat.{u} k} (h : ((stratifiedVirtualComplex o hΓ B).obj K').X q ⟶ M) :
    stratifiedVirtualComplexι o hΓ B K s q ≫
        CategoryStruct.comp (Y := ((stratifiedVirtualComplex o hΓ B).obj K').X q)
          ((HomologicalComplex₂.total.map ((stratifiedVirtualDoubleComplex o hΓ B).map f)
            (ComplexShape.up ℤ)).f q) h =
      ((stratumVirtualComplex o hΓ B s).map f).f q ≫
        stratifiedVirtualComplexι o hΓ B K' s q ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ h) (stratifiedVirtualComplexι_naturality o hΓ B f s q)).trans
      (Category.assoc _ _ _)

variable {K} in
/-- **Naturality of the degrees of the stratified virtual complex.** For a map `f : K ⟶ K'` of
compact sets, the identification `stratifiedVirtualComplexXIso` of degree `q` with the biproduct
of the degree-`q` terms of the pieces turns the restriction of the stratified virtual complex
into the biproduct of the restrictions of the pieces. The restriction is written as in
`stratifiedVirtualComplexι_naturality`, between degree `q` of
`stratifiedVirtualComplex o hΓ B` at `K` and at `K'`. -/
@[simp]
theorem stratifiedVirtualComplexXIso_hom_naturality
    {K' : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ K') (q : ℤ) :
    CategoryStruct.comp (X := ((stratifiedVirtualComplex o hΓ B).obj K).X q)
        (Y := ((stratifiedVirtualComplex o hΓ B).obj K').X q)
        ((HomologicalComplex₂.total.map ((stratifiedVirtualDoubleComplex o hΓ B).map f)
          (ComplexShape.up ℤ)).f q) (stratifiedVirtualComplexXIso o hΓ B K' q).hom =
      (stratifiedVirtualComplexXIso o hΓ B K q).hom ≫
        biproduct.map fun s : S ↦ ((stratumVirtualComplex o hΓ B s).map f).f q :=
  stratifiedVirtualComplex_hom_ext o hΓ B K fun s ↦ by simp

variable {K} in
/-- `stratifiedVirtualComplexXIso_hom_naturality`, followed by a morphism out of the biproduct
of the degree-`q` terms of the pieces at `K'`, stated by hand for the reason given at
`stratifiedVirtualComplexι_naturality_assoc`. -/
@[simp]
theorem stratifiedVirtualComplexXIso_hom_naturality_assoc
    {K' : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ K') (q : ℤ) {M : ModuleCat.{u} k}
    (h : (⨁ fun s : S ↦ ((stratumVirtualComplex o hΓ B s).obj K').X q) ⟶ M) :
    CategoryStruct.comp (X := ((stratifiedVirtualComplex o hΓ B).obj K).X q)
        (Y := ((stratifiedVirtualComplex o hΓ B).obj K').X q)
        ((HomologicalComplex₂.total.map ((stratifiedVirtualDoubleComplex o hΓ B).map f)
          (ComplexShape.up ℤ)).f q) ((stratifiedVirtualComplexXIso o hΓ B K' q).hom ≫ h) =
      (stratifiedVirtualComplexXIso o hΓ B K q).hom ≫
        (biproduct.map fun s : S ↦ ((stratumVirtualComplex o hΓ B s).map f).f q) ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ h) (stratifiedVirtualComplexXIso_hom_naturality o hΓ B f q)).trans
      (Category.assoc _ _ _)

variable {K} in
/-- **Naturality of the degrees of the stratified virtual complex**, for the inverse of
`stratifiedVirtualComplexXIso`: the biproduct of the restrictions of the pieces, followed by the
inverse at `K'`, is the inverse at `K` followed by the restriction of the stratified virtual
complex, written as in `stratifiedVirtualComplexι_naturality`. -/
@[reassoc (attr := simp)]
theorem stratifiedVirtualComplexXIso_inv_naturality
    {K' : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ K') (q : ℤ) :
    (biproduct.map fun s : S ↦ ((stratumVirtualComplex o hΓ B s).map f).f q) ≫
        (stratifiedVirtualComplexXIso o hΓ B K' q).inv =
      CategoryStruct.comp (Y := ((stratifiedVirtualComplex o hΓ B).obj K).X q)
        (Z := ((stratifiedVirtualComplex o hΓ B).obj K').X q)
        (stratifiedVirtualComplexXIso o hΓ B K q).inv
        ((HomologicalComplex₂.total.map ((stratifiedVirtualDoubleComplex o hΓ B).map f)
          (ComplexShape.up ℤ)).f q) := by
  refine biproduct.hom_ext' _ _ fun s ↦ ?_
  rw [biproduct.ι_map_assoc, ι_stratifiedVirtualComplexXIso_inv]
  exact (stratifiedVirtualComplexι_naturality o hΓ B f s q).symm.trans
    (ι_stratifiedVirtualComplexXIso_inv_assoc o hΓ B K s q _).symm

/-- **The vertical part of the differential on a piece.** On the degree-`q` term of the piece of
`s`, the part of the differential of the stratified virtual complex that comes from the columns
is the differential of the piece, with no sign: the sign `(-1) ^ dim s` of the shift by `dim s`
cancels that of Mathlib's total complex. Both sides are morphisms into degree `q + 1` of the
total complex of the stratified double complex, the target of `D₂`. -/
@[reassoc]
theorem stratifiedVirtualComplexι_D₂ (s : S) (q : ℤ) :
    stratifiedVirtualComplexι o hΓ B K s q ≫
        ((stratifiedVirtualDoubleComplex o hΓ B).obj K).D₂ (ComplexShape.up ℤ) q (q + 1) =
      (((stratumVirtualComplex o hΓ B s).obj K).d q (q + 1) ≫
        stratifiedVirtualComplexι o hΓ B K s (q + 1) :
        _ ⟶ (((stratifiedVirtualDoubleComplex o hΓ B).obj K).total
          (ComplexShape.up ℤ)).X (q + 1)) := by
  refine (stratifiedVirtualComplexι_eq_assoc o hΓ B K s rfl (j := q - dim s) (by ring) _).trans ?_
  rw [stratifiedVirtualComplexι_eq o hΓ B K s (q := q + 1) rfl (j := q - dim s + 1) (by ring),
    HomologicalComplex₂.ι_D₂, HomologicalComplex₂.d₂_eq _ _ _
      (by simp : (ComplexShape.up ℤ).Rel (q - dim s) (q - dim s + 1)) _ (by simp; ring)]
  simp [CochainComplex.shiftFunctorObjXIso, CochainComplex.shiftFunctor_obj_d', smul_smul,
    HomologicalComplex.d_comp_XIsoOfEq_inv_assoc]

/-- **The horizontal part of the differential on a piece.** On the degree-`q` term of the piece
of `s`, the part of the differential of the stratified virtual complex that comes from the
horizontal differential of the stratified double complex is the sum, with no sign, of the stratum
maps to the strata `t > s` with `dim t = dim s + 1`. Both sides are morphisms into degree
`q + 1` of the total complex of the stratified double complex, the target of `D₁`. -/
@[reassoc]
theorem stratifiedVirtualComplexι_D₁ [Fintype S] (s : S) (q : ℤ) :
    stratifiedVirtualComplexι o hΓ B K s q ≫
        ((stratifiedVirtualDoubleComplex o hΓ B).obj K).D₁ (ComplexShape.up ℤ) q (q + 1) =
      open scoped Classical in
      ∑ t : {t : S // dim t = dim s + 1},
        ((if hst : s < t.val then
          ((stratumVirtualComplexMap o hΓ B hst t.property).app K).f q ≫
            (CochainComplex.shiftFunctorObjXIso _ 1 q (q + 1) rfl).hom
        else 0) ≫ stratifiedVirtualComplexι o hΓ B K t.val (q + 1) :
          _ ⟶ (((stratifiedVirtualDoubleComplex o hΓ B).obj K).total
            (ComplexShape.up ℤ)).X (q + 1)) := by
  classical
  refine (stratifiedVirtualComplexι_eq_assoc o hΓ B K s rfl (j := q - dim s) (by ring) _).trans ?_
  have hε : (ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (dim s, q - dim s) =
      1 := by simp
  -- the horizontal part is the horizontal differential of the double complex, with sign `ε₁ = 1`
  rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.d₁_eq _ _
    (by simp : (ComplexShape.up ℤ).Rel (dim s) (dim s + 1)) _ _ (by simp; ring), hε, one_smul]
  -- on the summand of `s`, the horizontal differential is `stratifiedVirtualColumnD` at `K`
  rw [← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f_assoc, Category.assoc,
    ι_stratifiedVirtualDoubleComplexXIso_inv_assoc, stratifiedVirtualDoubleComplex_obj_d,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← NatTrans.comp_app_assoc]
  -- split `stratifiedVirtualColumnD` into its components, one for each stratum `t` of
  -- dimension `dim s + 1`, by writing it as its composite with `𝟙` of the target biproduct
  rw [← Category.comp_id (stratifiedVirtualColumnD o hΓ B (dim s)),
    biproduct.comp_eq_sum (stratifiedVirtualColumnD o hΓ B (dim s))]
  simp only [Category.comp_id, Category.assoc, Preadditive.comp_sum, NatTrans.app_sum,
    Preadditive.sum_comp, HomologicalComplex.sum_f]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  -- the component of `t` is the stratum map from `s` to `t` if `s < t`, and zero otherwise
  rw [ι_stratifiedVirtualColumnD_π_assoc, stratifiedVirtualComplexι_eq o hΓ B K t.val t.property
    (j := q - dim s) (by ring), ← HomologicalComplex.comp_f_assoc (biproduct.ι _ _),
    ι_stratifiedVirtualDoubleComplexXIso_inv]
  split_ifs with hst
  · -- the shifts by `dim s` and by `1` of the stratum map, and the identifications of degrees
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f, Category.assoc,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, CochainComplex.shiftFunctor_map_f',
      CochainComplex.shiftFunctorAdd'_inv_app_f', CochainComplex.shiftFunctorObjXIso]
    rw [← HomologicalComplex.XIsoOfEq_inv_naturality_assoc]
    simp only [Functor.comp_obj, CochainComplex.XIsoOfEq_shift,
      HomologicalComplex.XIsoOfEq_inv_comp_XIsoOfEq_hom_assoc,
      HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_inv_assoc]
  · simp

/-- **The differential on a piece.** On a compact set `K`, the differential of the stratified
virtual complex on the degree-`q` term of the piece of `s` is the differential of the piece plus
the sum, with no signs, of the stratum maps to the strata `t > s` with `dim t = dim s + 1`. -/
@[reassoc]
theorem stratifiedVirtualComplexι_d [Fintype S] (s : S) (q : ℤ) :
    stratifiedVirtualComplexι o hΓ B K s q ≫
        ((stratifiedVirtualComplex o hΓ B).obj K).d q (q + 1) =
      ((stratumVirtualComplex o hΓ B s).obj K).d q (q + 1) ≫
          stratifiedVirtualComplexι o hΓ B K s (q + 1) +
        open scoped Classical in
        ∑ t : {t : S // dim t = dim s + 1},
          (if hst : s < t.val then
            ((stratumVirtualComplexMap o hΓ B hst t.property).app K).f q ≫
              (CochainComplex.shiftFunctorObjXIso _ 1 q (q + 1) rfl).hom
          else 0) ≫ stratifiedVirtualComplexι o hΓ B K t.val (q + 1) := by
  rw [show ((stratifiedVirtualComplex o hΓ B).obj K).d q (q + 1) = _ from
    HomologicalComplex₂.total_d _ _ _ _]
  exact (Preadditive.comp_add _ _ _ _ _ _).trans <| (congrArg₂ (· + ·)
    (stratifiedVirtualComplexι_D₁ o hΓ B K s q) (stratifiedVirtualComplexι_D₂ o hΓ B K s q)).trans
    (add_comm _ _)

include hΓ in
/-- **The stratified virtual complex is a homotopy K-sheaf.** On a locally compact Hausdorff
space `X`, the stratified virtual complex is a homotopy K-sheaf. It follows from Pardon's
Lemma A.2.11 (`TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`) [Pardon2016], since the columns
of the stratified double complex are homotopy K-sheaves
(`isHomotopyKSheaf_stratifiedVirtualColumn`), and they vanish outside the finite range of `dim`
(`isZero_stratifiedVirtualDoubleComplex_obj_X`). -/
theorem isHomotopyKSheaf_stratifiedVirtualComplex [T2Space X] [LocallyCompactSpace X] :
    (stratifiedVirtualComplex o hΓ B).IsHomotopyKSheaf := by
  obtain ⟨a, ha⟩ := (Set.finite_range dim).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range dim).bddAbove
  refine TopCat.KPresheaf.isHomotopyKSheaf_totalComplex _ a b (fun K p hp ↦
    isZero_stratifiedVirtualDoubleComplex_obj_X o hΓ B (fun s hs ↦ ?_) K) fun p _ _ ↦ ?_
  · have := ha ⟨s, rfl⟩
    have := hb ⟨s, rfl⟩
    omega
  · rw [stratifiedVirtualDoubleComplex_comp_eval]
    exact isHomotopyKSheaf_stratifiedVirtualColumn o hΓ B p

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
