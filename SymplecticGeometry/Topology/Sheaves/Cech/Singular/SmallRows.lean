/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.ExtraCodegeneracy
public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# Exactness of the small-coaugmented rows of the twisted Čech–singular double complex

This file shows that each row of the double complex of
`SymplecticGeometry.Topology.Sheaves.Cech.Singular.Basic`, coaugmented by the cochains on
simplices small for the family of opens, is exact. From this it deduces that the augmentation into
the total complex is a quasi-isomorphism when the family covers the space.

## Main results

* `SymplecticGeometry.quasiIso_rowCoaugmentation_cechSingularSmallCoaugmentation L U q`: for any
  family `U`, with no covering hypothesis, the row of singular degree `q` coaugmented by the small
  `q`-cochains is exact: Tau Ceti's `HomologicalComplex₂.rowCoaugmentation` of
  `cechSingularSmallCoaugmentation` is a quasi-isomorphism. It is in fact a homotopy equivalence,
  `cechSingularSmallRowHomotopyEquiv`, given by Tau Ceti's
  `CategoryTheory.CosimplicialObject.Augmented.ExtraCodegeneracy.homotopyEquiv` for the extra
  codegeneracy `cechSingularSmallAugmentedRowExtraCodegeneracy` of the augmented row
  `cechSingularSmallAugmentedRow`. That extra codegeneracy chooses for every small simplex a
  member of `U` containing it (`cechSingularSmallIndex`) and puts its index in front of each tuple;
  its components are written through values of cochains on simplices of `Y`
  (`TauCeti.LocalCoefficientSystem.restrictCochainComplexValue`).
* `SymplecticGeometry.quasiIso_cechSingularAugmentation L U hU`: when `U` covers `Y`, the
  augmentation `cechSingularAugmentation L U` is a quasi-isomorphism. Tau Ceti's
  `HomologicalComplex₂.quasiIso_totalCoaugmentation` turns the exact rows into a
  quasi-isomorphism from the small cochains to the total complex, and the small-cochain theorem
  `TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmallOfFamily` gives the rest through
  the factorization of `cechSingularCoaugmentation`.

## Implementation notes

The exactness of the coaugmented rows dualizes Tau Ceti's argument for chains with constant
coefficients: `TauCeti.TopCat.openCoverSmallAugmentedSingularNerveExtraDegeneracy` (an extra
degeneracy of the singular simplices of the Čech nerve over the small simplices, which also chooses
a member of the family for each small simplex) and
`TauCeti.TopCat.openCoverSmallSingularAugmentationRowHomotopyEquiv` (the homotopy equivalence of a
row that it gives), in `AlgebraicTopology/Singular/Cech/SmallChains.lean`. Here the extra
codegeneracy is not the image of one under a functor, since its components choose an index for
each simplex separately; it is built from values on simplices and checked on them. The augmented
row is the cosimplicial module of `cechSingularCosimplicial` in degree `q`, while
`cechSingularExtraCodegeneracy` and `cechSingularSmallRetraction` act on the terms of the double
complex, so the extra codegeneracy reads them through `cechSingularBicomplexRowIso`.

The proof of `quasiIso_cechSingularAugmentation` follows Tau Ceti's
`TauCeti.TopCat.quasiIso_openCoverSingularTotalAugmentation`
(`AlgebraicTopology/Singular/Cech/QuasiIso.lean`) on the cochain side: exact rows over the small
(co)chains, then the small (co)chain theorem.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H, for cohomology with
  local coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti TauCeti.TopCat
open scoped Simplicial

universe u v w

namespace SymplecticGeometry

open LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R Y)
variable {ι : Type v} (U : ι → Opens Y)

section SmallRows

/-! ### Exactness of the rows coaugmented by the small cochains -/

/-- A member of the family `U` that contains the image of a `U`-small simplex, chosen once and for
all. -/
noncomputable def cechSingularSmallIndex {q : ℕ}
    (σ : (Y.smallSingularSubcomplex (fun i ↦ (U i : Set Y)) : SSet) _⦋q⦌) : ι :=
  ((TopCat.mem_smallSingularSubcomplex_iff Y _ σ.val).1 σ.property).choose

omit [Ring R] in
/-- The image of a `U`-small simplex lies in the member `U (cechSingularSmallIndex U σ)`. -/
lemma range_subset_cechSingularSmallIndex {q : ℕ}
    (σ : (Y.smallSingularSubcomplex (fun i ↦ (U i : Set Y)) : SSet) _⦋q⦌) :
    Set.range (Y.toSSetObjEquiv _ σ.val) ⊆ U (cechSingularSmallIndex U σ) :=
  ((TopCat.mem_smallSingularSubcomplex_iff Y _ σ.val).1 σ.property).choose_spec

omit [Ring R] in
/-- A simplex `τ` of `U (a 0) ∩ ⋯ ∩ U (a p)` also comes from the intersection for the tuple
`cechSingularSmallIndex U τ, a 0, …, a p`. -/
lemma exists_toSSet_map_subtypeVal_app_eq_cons_cechSingularSmallIndex {p q : ℕ}
    (a : Fin (p + 1) → ι)
    (τ : (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))) _⦋q⦌) :
    ∃ τ', (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      (openCoverTupleIntersection U (Fin.cons (cechSingularSmallIndex U
        ⟨_, TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex Y (fun i ↦ (U i : Set Y))
          (openCoverTupleIntersection_subset U a 0) τ⟩) a : Fin (p + 2) → ι))))).app _ τ' =
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).app _ τ := by
  refine (TopCat.mem_range_toSSet_subtypeVal_iff _ _ _).2 fun x hx ↦
    (mem_openCoverTupleIntersection U _ x).2 fun k ↦ Fin.cases ?_ (fun m ↦ ?_) k
  · exact range_subset_cechSingularSmallIndex U _ hx
  · exact (mem_openCoverTupleIntersection U a x).1
      ((TopCat.mem_range_toSSet_subtypeVal_iff _ _ _).1 ⟨τ, rfl⟩ hx) m

omit [Ring R] in
/-- A `U`-small simplex `σ` comes from the intersection for the tuple of length one
`cechSingularSmallIndex U σ`. -/
lemma exists_toSSet_map_subtypeVal_app_eq_cechSingularSmallIndex {q : ℕ}
    (σ : (Y.smallSingularSubcomplex (fun i ↦ (U i : Set Y)) : SSet) _⦋q⦌) :
    ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      (openCoverTupleIntersection U (fun _ : Fin 1 ↦ cechSingularSmallIndex U σ))))).app _ τ =
        σ.val :=
  (TopCat.mem_range_toSSet_subtypeVal_iff _ _ _).2 fun x hx ↦
    (mem_openCoverTupleIntersection U _ x).2 fun _ ↦ range_subset_cechSingularSmallIndex U σ hx

/-- The extra codegeneracy of the row of singular degree `q`, from Čech degree `p + 1` to `p`: the
component at a tuple `a` of its value on `x` takes, on a simplex `τ` of
`U (a 0) ∩ ⋯ ∩ U (a p)`, the value on `τ` of the component of `x` at the tuple that starts with
the index `cechSingularSmallIndex` of the image of `τ` in `Y`, followed by `a 0, …, a p`. -/
noncomputable def cechSingularExtraCodegeneracy (p q : ℕ) :
    ((cechSingularBicomplex L U).X (p + 1)).X q ⟶ ((cechSingularBicomplex L U).X p).X q :=
  cechSingularBicomplexXLift L U p q fun a ↦
    (ModuleCat.ofHom (LinearMap.pi fun τ ↦
      restrictCochainComplexValue L _ _
          (exists_toSSet_map_subtypeVal_app_eq_cons_cechSingularSmallIndex U a τ) ∘ₗ
        ((cechSingularBicomplexπ L U (p + 1) _).f q).hom) :
        _ ⟶ cochainsAt ((LocalCoefficientSystem.pullback
          (X := TopCat.of (openCoverTupleIntersection U a)) (ContinuousMap.subtypeVal _)).obj L)
            ⦋q⦌) ≫
      (cochainComplexXIso _ q).inv

/-- The retraction of the coaugmentation by the small cochains in singular degree `q`: the value
of its image of `x` on a small simplex `σ` is the value of the component of `x` at the tuple
`cechSingularSmallIndex U σ` on `σ`. -/
noncomputable def cechSingularSmallRetraction (q : ℕ) :
    ((cechSingularBicomplex L U).X 0).X q ⟶
      (smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X q :=
  ModuleCat.ofHom (LinearMap.pi fun σ ↦
      restrictCochainComplexValue L _ _
          (exists_toSSet_map_subtypeVal_app_eq_cechSingularSmallIndex U σ) ∘ₗ
        ((cechSingularBicomplexπ L U 0 _).f q).hom) ≫
    (smallCochainComplexOfFamilyXIso L _ q).inv

/-- The value of the extra codegeneracy on a simplex `τ`, at the tuple `a`. -/
-- `@[simp↓]`: Tau Ceti's `pullback_obj_obj` rewrites the fibre in the type of the left side first,
-- and the left side then no longer matches.
@[simp↓]
lemma cochainComplexEval_cechSingularExtraCodegeneracy (p q : ℕ)
    (x : ((cechSingularBicomplex L U).X (p + 1)).X q) (a : Fin (p + 1) → ι)
    (τ : (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))) _⦋q⦌) :
    cochainComplexEval _ q τ
        ((cechSingularBicomplexπ L U p a).f q (cechSingularExtraCodegeneracy L U p q x)) =
      restrictCochainComplexValue L _ _
        (exists_toSSet_map_subtypeVal_app_eq_cons_cechSingularSmallIndex U a τ)
        ((cechSingularBicomplexπ L U (p + 1) _).f q x) := by
  rw [cechSingularExtraCodegeneracy, cechSingularBicomplexXLift_π_apply, ModuleCat.comp_apply,
    cochainComplexXIso_inv_eval]
  rfl

/-- The value of the retraction on a small simplex `σ`. -/
@[simp]
lemma smallCochainComplexOfFamilyEval_cechSingularSmallRetraction (q : ℕ)
    (x : ((cechSingularBicomplex L U).X 0).X q)
    (σ : (Y.smallSingularSubcomplex (fun i ↦ (U i : Set Y)) : SSet) _⦋q⦌) :
    smallCochainComplexOfFamilyEval L _ q σ (cechSingularSmallRetraction L U q x) =
      restrictCochainComplexValue L _ _
        (exists_toSSet_map_subtypeVal_app_eq_cechSingularSmallIndex U σ)
        ((cechSingularBicomplexπ L U 0 _).f q x) := by
  rw [cechSingularSmallRetraction, ModuleCat.comp_apply, smallCochainComplexOfFamilyXIso_inv_eval]
  rfl

/-- `cochainComplexEval_cechSingularExtraCodegeneracy` for a simplex of `Y` that is only
propositionally the image of `τ`. -/
private lemma cochainComplexEval_cechSingularExtraCodegeneracy_of_eq (p q : ℕ)
    (x : ((cechSingularBicomplex L U).X (p + 1)).X q) (a : Fin (p + 1) → ι)
    (τ : (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))) _⦋q⦌)
    {σ : (TopCat.toSSet.obj Y) _⦋q⦌}
    (hσm : σ ∈ (Y.smallSingularSubcomplex (fun i ↦ (U i : Set Y))).obj _)
    (hσ : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).app _ τ = σ)
    (h : ∃ τ', (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      (openCoverTupleIntersection U (Fin.cons (cechSingularSmallIndex U ⟨σ, hσm⟩) a :
        Fin (p + 2) → ι))))).app _ τ' = σ) :
    cochainComplexEval _ q τ
        ((cechSingularBicomplexπ L U p a).f q (cechSingularExtraCodegeneracy L U p q x)) =
      eqToHom (congrArg (fun σ ↦ L.obj (initialVertex σ)) hσ.symm)
        (restrictCochainComplexValue L _ _ h ((cechSingularBicomplexπ L U (p + 1) _).f q x)) := by
  subst hσ
  exact (cochainComplexEval_cechSingularExtraCodegeneracy L U p q x a τ).trans
    (eq_of_heq (TauCeti.eqToHom_apply_heq _ _)).symm

/-- The value of the component at `b` of an element of a column, on a simplex of `Y`, depends only
on the tuple `b`. -/
lemma restrictCochainComplexValue_cechSingularBicomplexπ_congr {p q : ℕ}
    {b b' : Fin (p + 1) → ι} (e : b = b') (σ : (TopCat.toSSet.obj Y) _⦋q⦌)
    (hb : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      (openCoverTupleIntersection U b)))).app _ τ = σ)
    (hb' : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      (openCoverTupleIntersection U b')))).app _ τ = σ)
    (x : ((cechSingularBicomplex L U).X p).X q) :
    restrictCochainComplexValue L _ σ hb ((cechSingularBicomplexπ L U p b).f q x) =
      restrictCochainComplexValue L _ σ hb' ((cechSingularBicomplexπ L U p b').f q x) := by
  subst e
  rfl

/-- Values of a small cochain on two small simplices with the same underlying simplex,
transported to the same fibre. -/
private lemma eqToHom_smallCochainComplexOfFamilyEval {q : ℕ}
    {σ₁ σ₂ : (Y.smallSingularSubcomplex (fun i ↦ (U i : Set Y)) : SSet) _⦋q⦌}
    (e : σ₁.val = σ₂.val) (h : L.obj (initialVertex σ₁.val) = L.obj (initialVertex σ₂.val))
    (c : (smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X q) :
    eqToHom h (smallCochainComplexOfFamilyEval L _ q σ₁ c) =
      smallCochainComplexOfFamilyEval L _ q σ₂ c := by
  obtain ⟨σ₁, h₁⟩ := σ₁
  obtain ⟨σ₂, h₂⟩ := σ₂
  subst e
  exact eq_of_heq (TauCeti.eqToHom_apply_heq _ _)

/-- The restriction of a small cochain to a subset `S` of a member of `U` has, on a small simplex
coming from `S`, the value of the small cochain. -/
@[simp]
lemma restrictCochainComplexValue_smallCochainComplexOfFamilyToSubset {S : Set Y} {i : ι}
    (h : S ⊆ U i) {q : ℕ} (σ : (Y.smallSingularSubcomplex (fun i ↦ (U i : Set Y)) : SSet) _⦋q⦌)
    (hσ : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))).app _ τ = σ.val)
    (c : (smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X q) :
    restrictCochainComplexValue L S σ.val hσ
        ((smallCochainComplexOfFamilyToSubset L (fun i ↦ (U i : Set Y)) h).f q c) =
      smallCochainComplexOfFamilyEval L _ q σ c := by
  obtain ⟨τ, hτ⟩ := hσ
  rw [restrictCochainComplexValue_eq L S _ _ τ hτ,
    cochainComplexEval_smallCochainComplexOfFamilyToSubset]
  exact eqToHom_smallCochainComplexOfFamilyEval L U (σ₁ := ⟨_,
    TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex Y (fun i ↦ (U i : Set Y)) h τ⟩)
    hτ _ c

/-- The cosimplicial maps on elements: the component at `b` of the image of `x` under `α` is the
restriction of the component of `x` at `b ∘ α`. -/
lemma cechSingularCosimplicial_map_f_π_apply {m n : SimplexCategory} (α : m ⟶ n) (q : ℕ)
    (b : Fin (n.len + 1) → ι) (x : ((cechSingularCosimplicial L U).obj m).X q) :
    (Pi.π (fun a : Fin (n.len + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a))
        b).f q (((cechSingularCosimplicial L U).map α).f q x) =
      (subsetCochainComplexPullback L
          (openCoverTupleIntersection_subset_comp U b α.toOrderHom)).f q
        ((Pi.π (fun a : Fin (m.len + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) (b ∘ α.toOrderHom)).f q x) :=
  congrArg (fun f : (cechSingularCosimplicial L U).obj m ⟶
      restrictCochainComplex L (openCoverTupleIntersection U b) ↦ f.f q x)
    (cechSingularCosimplicial_map_π L U α b)

/-- The coaugmentation by the small cochains on elements, at the tuple `a`. -/
lemma cechSingularBicomplexπ_f_cechSingularSmallCoaugmentation_f_apply (a : Fin 1 → ι) (q : ℕ)
    (c : (smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X q) :
    (cechSingularBicomplexπ L U 0 a).f q ((cechSingularSmallCoaugmentation L U).f q c) =
      (smallCochainComplexOfFamilyToSubset L (fun i ↦ (U i : Set Y))
        (openCoverTupleIntersection_subset U a 0)).f q c :=
  congrArg (fun f : _ ⟶ restrictCochainComplex L (openCoverTupleIntersection U a) ↦ f.f q c)
    (cechSingularSmallCoaugmentation_π L U a)

/-- The value on a simplex of `Y` of the component at `b` of an element of a term of
`cechSingularCosimplicial` depends only on the tuple `b`: the cosimplicial counterpart of
`restrictCochainComplexValue_cechSingularBicomplexπ_congr`. -/
lemma restrictCochainComplexValue_pi_π_congr {p q : ℕ}
    {b b' : Fin (p + 1) → ι} (e : b = b') (σ : (TopCat.toSSet.obj Y) _⦋q⦌)
    (hb : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      (openCoverTupleIntersection U b)))).app _ τ = σ)
    (hb' : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      (openCoverTupleIntersection U b')))).app _ τ = σ)
    (x : ((cechSingularCosimplicial L U).obj ⦋p⦌).X q) :
    restrictCochainComplexValue L _ σ hb ((Pi.π (fun a : Fin (p + 1) → ι ↦
        restrictCochainComplex L (openCoverTupleIntersection U a)) b).f q x) =
      restrictCochainComplexValue L _ σ hb' ((Pi.π (fun a : Fin (p + 1) → ι ↦
        restrictCochainComplex L (openCoverTupleIntersection U a)) b').f q x) := by
  subst e
  rfl

/-- The coaugmentation by the small cochains, followed by a cosimplicial map `g` out of `⦋0⦌`, on
elements: the component at `b` is the restriction of the small cochain to the intersection of
`b`, which lies in `U (b (g 0))`. -/
private lemma pi_π_f_cechSingularCosimplicial_map_f_cechSingularSmallCoaugmentation_f_apply
    (q : ℕ) {i : SimplexCategory} (g : ⦋0⦌ ⟶ i) (b : Fin (i.len + 1) → ι)
    (c : (smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X q) :
    (Pi.π (fun a : Fin (i.len + 1) → ι ↦
        restrictCochainComplex L (openCoverTupleIntersection U a)) b).f q
        (((cechSingularCosimplicial L U).map g).f q ((cechSingularBicomplexRowIso L U q).hom.f 0
          ((cechSingularSmallCoaugmentation L U).f q c))) =
      (smallCochainComplexOfFamilyToSubset L (fun i ↦ (U i : Set Y))
        (openCoverTupleIntersection_subset U b (g.toOrderHom 0))).f q c := by
  refine (cechSingularCosimplicial_map_f_π_apply L U g q b _).trans ?_
  refine (congrArg _ ((cechSingularBicomplexRowIso_hom_f_pi_π_f_apply L U q 0 _ _).trans
    (cechSingularBicomplexπ_f_cechSingularSmallCoaugmentation_f_apply L U _ q c))).trans ?_
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    smallCochainComplexOfFamilyToSubset_comp_subsetCochainComplexPullback]

/-- The row of the double complex in singular degree `q`, as a cosimplicial module, augmented by
the small `q`-cochains through the coaugmentation `cechSingularSmallCoaugmentation`, read in the
cosimplicial module through `cechSingularBicomplexRowIso`. -/
noncomputable def cechSingularSmallAugmentedRow (q : ℕ) :
    CosimplicialObject.Augmented (ModuleCat.{max v w} R) :=
  CosimplicialObject.augment (cechSingularCosimplicial L U ⋙ HomologicalComplex.eval _ _ q)
    ((smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X q)
    ((cechSingularSmallCoaugmentation L U).f q ≫ (cechSingularBicomplexRowIso L U q).hom.f 0)
    (fun _ g₁ g₂ ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦
      cechSingularCosimplicial_obj_X_ext L U fun b ↦
        (pi_π_f_cechSingularCosimplicial_map_f_cechSingularSmallCoaugmentation_f_apply
          L U q g₁ b c).trans
        ((congrArg (fun f : _ ⟶ restrictCochainComplex L (openCoverTupleIntersection U b) ↦ f.f q c)
          (smallCochainComplexOfFamilyToSubset_congr _ _ _ _)).trans
        (pi_π_f_cechSingularCosimplicial_map_f_cechSingularSmallCoaugmentation_f_apply
          L U q g₂ b c).symm)))

/-- The augmentation of `cechSingularSmallAugmentedRow` is the coaugmentation by the small
cochains in degree `q`, followed by `cechSingularBicomplexRowIso`. -/
-- Private: its two sides have the same type only once `cechSingularSmallAugmentedRow` is
-- unfolded, and a public statement cannot see the body of that definition, which is not
-- exposed, so this statement cannot be public.
private lemma cechSingularSmallAugmentedRow_hom_app_zero (q : ℕ) :
    (cechSingularSmallAugmentedRow L U q).hom.app ⦋0⦌ =
      (cechSingularSmallCoaugmentation L U).f q ≫ (cechSingularBicomplexRowIso L U q).hom.f 0 :=
  CosimplicialObject.augment_hom_zero _ _ _ _

/-- The retraction is a left inverse of the coaugmentation by the small cochains. -/
@[reassoc (attr := simp)]
lemma cechSingularSmallCoaugmentation_f_comp_cechSingularSmallRetraction (q : ℕ) :
    (cechSingularSmallCoaugmentation L U).f q ≫ cechSingularSmallRetraction L U q = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ smallCochainComplexOfFamily_ext _ _ fun σ ↦ ?_)
  refine (smallCochainComplexOfFamilyEval_cechSingularSmallRetraction L U q _ σ).trans ?_
  refine (congrArg (restrictCochainComplexValue L _ _ _)
    (cechSingularBicomplexπ_f_cechSingularSmallCoaugmentation_f_apply L U _ q c)).trans ?_
  exact restrictCochainComplexValue_smallCochainComplexOfFamilyToSubset L U _ σ _ c

private lemma cons_comp_δ_zero {n : ℕ} (j : ι) (a : Fin (n + 1) → ι) :
    (Fin.cons j a : Fin (n + 2) → ι) ∘ (SimplexCategory.δ (n := n) 0).toOrderHom = a :=
  Fin.cons_comp_succ j a

private lemma cons_comp_δ_one (j : ι) (a : Fin 1 → ι) :
    (Fin.cons j a : Fin 2 → ι) ∘ (SimplexCategory.δ (n := 0) 1).toOrderHom = fun _ ↦ j := by
  funext k
  fin_cases k
  rfl

private lemma cons_comp_δ_succ {n : ℕ} (j : ι) (a : Fin (n + 2) → ι) (i : Fin (n + 2)) :
    (Fin.cons j a : Fin (n + 3) → ι) ∘ (SimplexCategory.δ i.succ).toOrderHom =
      Fin.cons j (a ∘ (SimplexCategory.δ i).toOrderHom) :=
  Fin.cons_comp_succ_succAbove j a i

private lemma cons_comp_σ_succ {n : ℕ} (j : ι) (a : Fin (n + 1) → ι) (i : Fin (n + 1)) :
    (Fin.cons j a : Fin (n + 2) → ι) ∘ (SimplexCategory.σ i.succ).toOrderHom =
      Fin.cons j (a ∘ (SimplexCategory.σ i).toOrderHom) := by
  funext k
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · simp [SimplexCategory.σ]
  · simp [SimplexCategory.σ, Fin.succ_predAbove_succ]

/-- The extra codegeneracy, read in the cosimplicial module through
`cechSingularBicomplexRowIso`, is a retraction of the zeroth coface. -/
private lemma δ_zero_comp_cechSingularExtraCodegeneracy (n q : ℕ) :
    ((cechSingularCosimplicial L U).map (SimplexCategory.δ (n := n) 0)).f q ≫
      (cechSingularBicomplexRowIso L U q).inv.f (n + 1) ≫ cechSingularExtraCodegeneracy L U n q ≫
        (cechSingularBicomplexRowIso L U q).hom.f n = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ cechSingularCosimplicial_obj_X_ext L U
    fun a ↦ cochainComplex_ext _ fun τ ↦ ?_)
  have h := exists_toSSet_map_subtypeVal_app_eq_cons_cechSingularSmallIndex U a τ
  -- The terms of the row are the columns of the double complex only up to
  -- `cechSingularBicomplexRowIso`, so the steps are composed as terms.
  refine (congrArg (cochainComplexEval _ q τ)
    (cechSingularBicomplexRowIso_hom_f_pi_π_f_apply L U q n a _)).trans ?_
  refine (cochainComplexEval_cechSingularExtraCodegeneracy L U n q _ a τ).trans ?_
  refine (congrArg (restrictCochainComplexValue L _ _ h)
    ((cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f_apply L U q (n + 1) _ _).trans
      (cechSingularCosimplicial_map_f_π_apply L U (SimplexCategory.δ 0) q _ x))).trans ?_
  refine (restrictCochainComplexValue_subsetCochainComplexPullback L _ _ h _).trans ?_
  refine (restrictCochainComplexValue_pi_π_congr L U (cons_comp_δ_zero _ a) _ _
    ⟨τ, rfl⟩ x).trans ?_
  exact restrictCochainComplexValue_toSSet_map_app L _ τ _

/-- The extra codegeneracy, read in the cosimplicial module through
`cechSingularBicomplexRowIso`, commutes with the cosimplicial maps of `α' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌`
and `α : ⦋m⦌ ⟶ ⦋n⦌` when composing with `α'` fixes the first entry of each tuple and acts on the
rest as `α`. The cofaces `δ (i + 1)`, `δ i` and the codegeneracies `σ (i + 1)`, `σ i` are such
pairs. -/
private lemma map_comp_cechSingularExtraCodegeneracy (q : ℕ) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (α' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (hα : ∀ (j : ι) (a : Fin (n + 1) → ι),
      (Fin.cons j a : Fin (n + 2) → ι) ∘ α'.toOrderHom = Fin.cons j (a ∘ α.toOrderHom)) :
    ((cechSingularCosimplicial L U).map α').f q ≫
      ((cechSingularBicomplexRowIso L U q).inv.f (n + 1) ≫
        cechSingularExtraCodegeneracy L U n q ≫ (cechSingularBicomplexRowIso L U q).hom.f n) =
    ((cechSingularBicomplexRowIso L U q).inv.f (m + 1) ≫
        cechSingularExtraCodegeneracy L U m q ≫ (cechSingularBicomplexRowIso L U q).hom.f m) ≫
      ((cechSingularCosimplicial L U).map α).f q := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ cechSingularCosimplicial_obj_X_ext L U
    fun a ↦ cochainComplex_ext _ fun τ ↦ ?_)
  have h := exists_toSSet_map_subtypeVal_app_eq_cons_cechSingularSmallIndex U a τ
  have h₁ := TopCat.exists_toSSet_map_subtypeVal_app_eq_of_subset
    (openCoverTupleIntersection_subset_comp U _ α'.toOrderHom) h
  have h₂ : ∃ τ', (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      (openCoverTupleIntersection U (Fin.cons (cechSingularSmallIndex U
        ⟨_, TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex Y (fun i ↦ (U i : Set Y))
          (openCoverTupleIntersection_subset U a 0) τ⟩)
        (a ∘ ⇑α.toOrderHom) : Fin (m + 2) → ι))))).app _ τ' =
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).app _ τ := by
    rw [← hα]
    exact h₁
  -- As in `δ_zero_comp_cechSingularExtraCodegeneracy`, the steps are composed as terms.
  refine (congrArg (cochainComplexEval _ q τ)
    (cechSingularBicomplexRowIso_hom_f_pi_π_f_apply L U q n a _)).trans ?_
  refine (cochainComplexEval_cechSingularExtraCodegeneracy L U n q _ a τ).trans ?_
  refine (congrArg (restrictCochainComplexValue L _ _ h)
    ((cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f_apply L U q (n + 1) _ _).trans
      (cechSingularCosimplicial_map_f_π_apply L U α' q _ x))).trans ?_
  refine (restrictCochainComplexValue_subsetCochainComplexPullback L _ _ h _).trans ?_
  refine (restrictCochainComplexValue_pi_π_congr L U (hα _ a) _ h₁ h₂ x).trans ?_
  refine (congrArg (restrictCochainComplexValue L _ _ h₂)
    (cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f_apply L U q (m + 1) _ x)).symm.trans
    ?_
  symm
  refine (congrArg (cochainComplexEval _ q τ)
    ((cechSingularCosimplicial_map_f_π_apply L U α q a _).trans (congrArg _
      (cechSingularBicomplexRowIso_hom_f_pi_π_f_apply L U q m _ _)))).trans ?_
  refine (subsetCochainComplexPullback_eval L
    (openCoverTupleIntersection_subset_comp U a α.toOrderHom) q
    ((cechSingularBicomplexπ L U _ (a ∘ α.toOrderHom)).f q
      (cechSingularExtraCodegeneracy L U _ q _)) τ).trans ?_
  refine (cochainComplexEval_cechSingularExtraCodegeneracy_of_eq L U m q _
    (a ∘ α.toOrderHom) _ _
    (TopCat.toSSet_map_subtypeVal_app_toSSet_map_inclusion_app _ τ) h₂).trans ?_
  exact eq_of_heq (TauCeti.eqToHom_apply_heq _ _)

/-- In Čech degree zero, the first coface followed by the extra codegeneracy, read in the
cosimplicial module through `cechSingularBicomplexRowIso`, is the retraction followed by the
coaugmentation. -/
private lemma δ_one_comp_cechSingularExtraCodegeneracy (q : ℕ) :
    ((cechSingularCosimplicial L U).map (SimplexCategory.δ (n := 0) 1)).f q ≫
      (cechSingularBicomplexRowIso L U q).inv.f 1 ≫ cechSingularExtraCodegeneracy L U 0 q ≫
        (cechSingularBicomplexRowIso L U q).hom.f 0 =
    ((cechSingularBicomplexRowIso L U q).inv.f 0 ≫ cechSingularSmallRetraction L U q) ≫
      (cechSingularSmallCoaugmentation L U).f q ≫ (cechSingularBicomplexRowIso L U q).hom.f 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ cechSingularCosimplicial_obj_X_ext L U
    fun a ↦ cochainComplex_ext _ fun τ ↦ ?_)
  have h := exists_toSSet_map_subtypeVal_app_eq_cons_cechSingularSmallIndex U a τ
  -- As in `δ_zero_comp_cechSingularExtraCodegeneracy`, the steps are composed as terms.
  refine (congrArg (cochainComplexEval _ q τ)
    (cechSingularBicomplexRowIso_hom_f_pi_π_f_apply L U q 0 a _)).trans ?_
  refine (cochainComplexEval_cechSingularExtraCodegeneracy L U 0 q _ a τ).trans ?_
  refine (congrArg (restrictCochainComplexValue L _ _ h)
    ((cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f_apply L U q (0 + 1) _ _).trans
      (cechSingularCosimplicial_map_f_π_apply L U (SimplexCategory.δ 1) q _ x))).trans ?_
  refine (restrictCochainComplexValue_subsetCochainComplexPullback L _ _ h _).trans ?_
  refine (restrictCochainComplexValue_pi_π_congr L U (cons_comp_δ_one _ a) _ _
    (exists_toSSet_map_subtypeVal_app_eq_cechSingularSmallIndex U ⟨_,
      TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex Y (fun i ↦ (U i : Set Y))
        (openCoverTupleIntersection_subset U a 0) τ⟩) x).trans ?_
  refine (congrArg (restrictCochainComplexValue L _ _ _)
    (cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f_apply L U q 0 _ x)).symm.trans ?_
  symm
  refine (congrArg (cochainComplexEval _ q τ)
    (cechSingularBicomplexRowIso_hom_f_pi_π_f_apply L U q 0 a _)).trans ?_
  exact (cochainComplexEval_cechSingularSmallCoaugmentation L U a q _ τ).trans
    (smallCochainComplexOfFamilyEval_cechSingularSmallRetraction L U q _ _)

/-- The extra codegeneracy of the row of singular degree `q`, augmented by the small cochains. It
inserts, in front of each tuple, the index `cechSingularSmallIndex U τ` of the simplex `τ` on
which a cochain is evaluated. -/
noncomputable def cechSingularSmallAugmentedRowExtraCodegeneracy (q : ℕ) :
    CosimplicialObject.Augmented.ExtraCodegeneracy (cechSingularSmallAugmentedRow L U q) where
  s' := (cechSingularBicomplexRowIso L U q).inv.f 0 ≫ cechSingularSmallRetraction L U q
  s n := (cechSingularBicomplexRowIso L U q).inv.f (n + 1) ≫
    cechSingularExtraCodegeneracy L U n q ≫ (cechSingularBicomplexRowIso L U q).hom.f n
  ε_comp_s' := (congrArg (· ≫ _) (cechSingularSmallAugmentedRow_hom_app_zero L U q)).trans
    ((Category.assoc _ _ _).trans ((congrArg ((cechSingularSmallCoaugmentation L U).f q ≫ ·)
      (HomologicalComplex.hom_inv_id_f_assoc (cechSingularBicomplexRowIso L U q) 0
        (cechSingularSmallRetraction L U q))).trans
      (cechSingularSmallCoaugmentation_f_comp_cechSingularSmallRetraction L U q)))
  δ₁_comp_s₀ := (δ_one_comp_cechSingularExtraCodegeneracy L U q).trans
    (congrArg (_ ≫ ·) (cechSingularSmallAugmentedRow_hom_app_zero L U q).symm)
  δ₀_comp_s n := δ_zero_comp_cechSingularExtraCodegeneracy L U n q
  δ_comp_s _ i := map_comp_cechSingularExtraCodegeneracy L U q (SimplexCategory.δ i)
    (SimplexCategory.δ i.succ) (cons_comp_δ_succ · · i)
  σ_comp_s _ i := map_comp_cechSingularExtraCodegeneracy L U q (SimplexCategory.σ i)
    (SimplexCategory.σ i.succ) (cons_comp_σ_succ · · i)

/-- The row of the double complex in singular degree `q` is homotopy equivalent to the small
`q`-cochains, placed in degree zero, through the coaugmentation
(`cechSingularSmallRowHomotopyEquiv_hom`). No covering hypothesis is needed. -/
noncomputable def cechSingularSmallRowHomotopyEquiv (q : ℕ) :
    HomotopyEquiv ((CochainComplex.single₀ _).obj
        ((smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X q))
      (((HomologicalComplex.eval _ _ q).mapHomologicalComplex _).obj (cechSingularBicomplex L U)) :=
  (cechSingularSmallAugmentedRowExtraCodegeneracy L U q).homotopyEquiv.trans
    (HomotopyEquiv.ofIso (cechSingularBicomplexRowIso L U q).symm)

/-- The homotopy equivalence of a row is the coaugmentation of that row by the small cochains. -/
lemma cechSingularSmallRowHomotopyEquiv_hom (q : ℕ) :
    (cechSingularSmallRowHomotopyEquiv L U q).hom =
      (cechSingularBicomplex L U).rowCoaugmentation (cechSingularSmallCoaugmentation L U)
        (cechSingularSmallCoaugmentation_d L U) q := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [HomologicalComplex₂.rowCoaugmentation_f_zero]
  -- `rw` fails on the components of augmented cosimplicial objects (see the implementation notes
  -- of Tau Ceti's `TauCeti/AlgebraicTopology/ExtraCodegeneracy.lean`), so the component
  -- equations are composed as terms.
  refine (HomologicalComplex.comp_f _ _ 0).trans ((congrArg (· ≫ _)
    ((congrArg (fun f ↦ HomologicalComplex.Hom.f f 0)
      (CosimplicialObject.Augmented.ExtraCodegeneracy.homotopyEquiv_hom _)).trans
      ((AlgebraicTopology.AlternatingCofaceMapComplex.ε_app_f_zero _).trans
        (cechSingularSmallAugmentedRow_hom_app_zero L U q)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (HomologicalComplex.hom_inv_id_f (cechSingularBicomplexRowIso L U q) 0)).trans
    (Category.comp_id _))

/-- **The rows coaugmented by the small cochains are exact.** For every family `U` of opens, with
no covering hypothesis, and every singular degree `q`, the coaugmentation of the row of degree `q`
of the double complex by the small `q`-cochains is a quasi-isomorphism. -/
theorem quasiIso_rowCoaugmentation_cechSingularSmallCoaugmentation (q : ℕ) :
    QuasiIso ((cechSingularBicomplex L U).rowCoaugmentation (cechSingularSmallCoaugmentation L U)
      (cechSingularSmallCoaugmentation_d L U) q) := by
  rw [← cechSingularSmallRowHomotopyEquiv_hom]
  infer_instance

end SmallRows

section QuasiIso

/-! ### The augmentation is a quasi-isomorphism -/

/-- **The Čech–singular augmentation is a quasi-isomorphism.** For a family `U` of opens that
covers `Y`, the augmentation `cechSingularAugmentation L U` from the singular cochains of `Y` with
values in `L` into the total complex of the twisted Čech–singular double complex is a
quasi-isomorphism. The fibres of `L` lie in a universe at least that of `R` and of `Y`, as the
small-cochain theorem `TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmallOfFamily`
requires. -/
theorem quasiIso_cechSingularAugmentation (L : LocalCoefficientSystem.{u, v, max u v w} R Y)
    (U : ι → Opens Y)
    (hU : ⋃ i, (U i : Set Y) = Set.univ) : QuasiIso (cechSingularAugmentation L U) := by
  have := quasiIso_cochainComplexToSmallOfFamily L (fun i ↦ (U i : Set Y))
    (fun i ↦ (U i).isOpen) hU
  have := HomologicalComplex₂.quasiIso_totalCoaugmentation _ _
    (cechSingularSmallCoaugmentation_d L U)
    (quasiIso_rowCoaugmentation_cechSingularSmallCoaugmentation L U)
  have h : cechSingularAugmentation L U = cochainComplexToSmallOfFamily L (fun i ↦ (U i : Set Y)) ≫
      (cechSingularBicomplex L U).totalCoaugmentation (cechSingularSmallCoaugmentation L U)
        (cechSingularSmallCoaugmentation_d L U) := by
    simp only [HomologicalComplex₂.comp_totalCoaugmentation,
      cochainComplexToSmallOfFamily_comp_cechSingularSmallCoaugmentation,
      cechSingularAugmentation_eq]
  rw [h]
  infer_instance

end QuasiIso

end SymplecticGeometry
