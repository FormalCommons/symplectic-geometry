/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.FilteredSpace.Step
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
import TauCeti.Algebra.Homology.ComplexShape.Basic

/-!
# The chain complex of a filtration whose steps carry homology in one degree

Let `X : ℤ → Set Y` be an increasing family of subsets of a space `Y`. Its *step complex*
(`TauCeti.filteredSpaceChainComplex`) has in degree `n` the relative singular homology
`Hₙ(X n, X (n - 1))` of the step in degree `n`, and its differential
`Hₙ₊₁(X (n + 1), X n) ⟶ Hₙ(X n, X (n - 1))` is the connecting morphism of the triple
`(X (n + 1), X n, X (n - 1))` (`TauCeti.filteredSpaceChainComplexD`). The filtration is indexed
as in the cochain complex `TauCeti.filteredSpaceCochainComplex` and in Tau Ceti's spectral
sequences of a filtered space. For the skeleta of a CW complex, with `X n` the `n`-skeleton, it is
the cellular chain complex; for the sublevels of a Morse function whose critical points are
ordered by index, it is the Morse–Milnor sublevel complex.

If the homology of every step is concentrated in its own degree, `Hₖ(X j, X (j - 1)) = 0` for
`k ≠ j`, then the homology of the step complex in degree `n` is the relative homology
`Hₙ(X (n + 1), X (-1))` (`TauCeti.filteredSpaceChainComplexHomologyIso`), and also
`Hₙ(X m, X (-1))` for every `m ≥ n + 1` (`TauCeti.filteredSpaceChainComplexHomologyIsoOfLE`). In
particular, when `X (-1) = ∅` and some `X b` is all of `Y`, the step complex computes the singular
homology of `Y` (`TauCeti.filteredSpaceChainComplexHomologyIsoSingularHomology`, described on the
cycles by `TauCeti.homologyπ_comp_filteredSpaceChainComplexHomologyIsoSingularHomology_hom`).

The proof adapts Tau Ceti's `TauCeti.cellularHomologyIso`, with the stages of the filtration in
place of the skeleta and the vanishing hypothesis in place of
`TauCeti.isZero_singularHomology_skeletonPair_of_ne`: the cycles in degree `n` are
`Hₙ(X n, X (-1))` (`TauCeti.filteredSpaceChainComplexCyclesIso`), and the homology is their
quotient by the image of the connecting morphism of the triple `(X (n + 1), X n, X (-1))`, which
the exact sequence of that triple identifies with `Hₙ(X (n + 1), X (-1))`. The pair
`(X (n + 1), X n)` of that triple is the step in degree `n + 1` only up to the equality
`X ((n + 1) - 1) = X n` (`TauCeti.filteredSpace_ofInclusion_succ`, shared with the cochain
complex, and `TauCeti.filteredSpaceChainGroupSuccIso`); the library's
`TopPair.singularHomologyπ_comp_eqToHom_ofInclusion` and Tau Ceti's
`TopPair.singularHomologyMap_comp_eqToHom_of_eq` move the transport along it past the maps of the
long exact sequences.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, Lemma 2.34 and the
  proof of Theorem 2.35.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], Section 7.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A] (R : A)
  {Y : TopCat.{w}} {X : ℤ → Set Y} (hX : Monotone X)

/-- The chain group of the step complex of a filtration in degree `n`: the relative singular
homology `Hₙ(X n, X (n - 1))` of the step in degree `n`. -/
abbrev filteredSpaceChainGroup (n : ℕ) : A :=
  (TopPair.ofInclusion (hX (by lia : (n : ℤ) - 1 ≤ n))).singularHomology R n

/-- The chain group `Hₙ₊₁(X (n + 1), X ((n + 1) - 1))` in degree `n + 1` is the homology of the
pair `(X (n + 1), X n)`: the transport along `X ((n + 1) - 1) = X n`. -/
abbrev filteredSpaceChainGroupSuccIso (n : ℕ) :
    filteredSpaceChainGroup R hX (n + 1) ≅
      (TopPair.ofInclusion (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularHomology R
        (n + 1) :=
  eqToIso (congrArg (TopPair.singularHomology · R (n + 1))
    (filteredSpace_ofInclusion_succ hX n).symm)

/-- The triple `(X (n + 1), X n, X (n - 1))` of three consecutive stages of a filtration. -/
abbrev filteredSpaceTriple (n : ℕ) : TopTriple.{w} :=
  TopTriple.ofInclusions (hX (by lia : (n : ℤ) - 1 ≤ n))
    (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))

/-- The triple `(X (n + 1), X n, X (-1))`: two consecutive stages of a filtration and its stage
`X (-1)`. -/
abbrev filteredSpaceBaseTriple (n : ℕ) : TopTriple.{w} :=
  TopTriple.ofInclusions (hX (by lia : (-1 : ℤ) ≤ n)) (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))

/-- The connecting morphism `Hₙ₊₁(X (n + 1), X n) ⟶ Hₙ(X n)` of the pair `(X (n + 1), X n)`. -/
abbrev filteredSpacePairδ (n : ℕ) :
    (TopPair.ofInclusion (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularHomology R (n + 1) ⟶
      (TopCat.toSSet.obj (TopCat.of (X n))).homology R n :=
  (TopPair.ofInclusion (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularHomologyδ R (n + 1) n

/-- The map `Hₙ(X n) ⟶ Hₙ(X n, X (n - 1))` to relative homology. -/
abbrev filteredSpacePairπ (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (X n))).homology R n ⟶ filteredSpaceChainGroup R hX n :=
  (TopPair.ofInclusion (hX (by lia : (n : ℤ) - 1 ≤ n))).singularHomologyπ R n

/-- The map `Hₙ₊₁(X (n + 1)) ⟶ Hₙ₊₁(X (n + 1), X n)` followed by the connecting morphism of that
pair is zero. -/
@[reassoc]
lemma filteredSpacePairπ_comp_filteredSpaceChainGroupSuccIso_hom_comp_filteredSpacePairδ
    (n : ℕ) :
    filteredSpacePairπ R hX (n + 1) ≫ (filteredSpaceChainGroupSuccIso R hX n).hom ≫
      filteredSpacePairδ R hX n = 0 := by
  rw [eqToIso.hom]
  exact (TopPair.singularHomologyπ_comp_eqToHom_ofInclusion_assoc R _ _ (congrArg X (by lia)) _ _
    ).trans
    (TopPair.singularHomologyπ_comp_singularHomologyδ _ R (n + 1) n)

/-- The differential `Hₙ₊₁(X (n + 1), X n) ⟶ Hₙ(X n, X (n - 1))` of the step complex of a
filtration: the connecting morphism of the triple `(X (n + 1), X n, X (n - 1))`, after the
identification of the chain group in degree `n + 1` with the homology of `(X (n + 1), X n)`. -/
def filteredSpaceChainComplexD (n : ℕ) :
    filteredSpaceChainGroup R hX (n + 1) ⟶ filteredSpaceChainGroup R hX n :=
  (filteredSpaceChainGroupSuccIso R hX n).hom ≫
    (filteredSpaceTriple hX n).singularHomologyδ R (n + 1) n

/-- The differential of the step complex is the connecting morphism of the triple
`(X (n + 1), X n, X (n - 1))`, after the identification of the chain group in degree `n + 1` with
the homology of `(X (n + 1), X n)`. -/
lemma filteredSpaceChainComplexD_def (n : ℕ) :
    filteredSpaceChainComplexD R hX n = (filteredSpaceChainGroupSuccIso R hX n).hom ≫
      (filteredSpaceTriple hX n).singularHomologyδ R (n + 1) n :=
  (rfl)

/-- The differential of the step complex is the connecting morphism of the pair
`(X (n + 1), X n)` followed by the map `Hₙ(X n) ⟶ Hₙ(X n, X (n - 1))`. -/
lemma filteredSpaceChainComplexD_eq_filteredSpacePairδ_comp (n : ℕ) :
    filteredSpaceChainComplexD R hX n = (filteredSpaceChainGroupSuccIso R hX n).hom ≫
      filteredSpacePairδ R hX n ≫ filteredSpacePairπ R hX n := by
  rw [filteredSpaceChainComplexD_def]
  exact congrArg (_ ≫ ·)
    ((filteredSpaceTriple hX n).singularHomologyδ_eq_comp_singularHomologyπ R (n + 1) n)

/-- Two consecutive differentials of the step complex compose to zero: each is the connecting
morphism of a pair followed by the map to relative homology, and the map
`Hₙ₊₁(X (n + 1)) ⟶ Hₙ₊₁(X (n + 1), X n)` followed by the connecting morphism of that pair is
zero. -/
@[reassoc (attr := simp)]
lemma filteredSpaceChainComplexD_comp_filteredSpaceChainComplexD (n : ℕ) :
    filteredSpaceChainComplexD R hX (n + 1) ≫ filteredSpaceChainComplexD R hX n = 0 := by
  simp only [filteredSpaceChainComplexD_eq_filteredSpacePairδ_comp, Category.assoc,
    filteredSpacePairπ_comp_filteredSpaceChainGroupSuccIso_hom_comp_filteredSpacePairδ_assoc,
    zero_comp, comp_zero]

/-- The step complex of a filtration `X : ℤ → Set Y` of a space by subsets: in degree `n` the
relative singular homology `Hₙ(X n, X (n - 1))`, with the connecting morphisms of the triples of
consecutive stages as differentials. -/
def filteredSpaceChainComplex : ChainComplex A ℕ :=
  ChainComplex.of (filteredSpaceChainGroup R hX) (filteredSpaceChainComplexD R hX)
    (filteredSpaceChainComplexD_comp_filteredSpaceChainComplexD R hX)

/-- The objects of the step complex are the relative homology groups of the steps. -/
@[simp]
lemma filteredSpaceChainComplex_X (n : ℕ) :
    (filteredSpaceChainComplex R hX).X n = filteredSpaceChainGroup R hX n := (rfl)

/-- The differentials of the step complex are the connecting morphisms of the triples of
consecutive stages, transported across `TauCeti.filteredSpaceChainComplex_X`. -/
@[simp]
lemma filteredSpaceChainComplex_d (n : ℕ) :
    (filteredSpaceChainComplex R hX).d (n + 1) n =
      eqToHom (filteredSpaceChainComplex_X R hX (n + 1)) ≫ filteredSpaceChainComplexD R hX n ≫
        eqToHom (filteredSpaceChainComplex_X R hX n).symm := by
  -- The object equations hold by definition, so both transports are identities; the body of
  -- `filteredSpaceChainComplex` is not exposed, so reducing its differential needs an `unfold`.
  have h : ∀ m : ℕ, filteredSpaceChainComplex_X R hX m = rfl := fun _ ↦ Subsingleton.elim _ _
  rw [h (n + 1), h n]
  unfold filteredSpaceChainComplex
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ChainComplex.of_d _ _ n

/-- The connecting morphism `Hₙ₊₁(X (n + 1), X n) ⟶ Hₙ(X n, X (-1))` of the triple
`(X (n + 1), X n, X (-1))`, after the identification of the chain group in degree `n + 1` with the
homology of `(X (n + 1), X n)`. -/
abbrev filteredSpaceBaseδ (n : ℕ) :
    filteredSpaceChainGroup R hX (n + 1) ⟶
      (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ n))).singularHomology R n :=
  (filteredSpaceChainGroupSuccIso R hX n).hom ≫
    (filteredSpaceBaseTriple hX n).singularHomologyδ R (n + 1) n

/-- The map `Hₙ(X n, X (-1)) ⟶ Hₙ(X n, X (n - 1))` induced by the identity of `X n`. -/
abbrev filteredSpaceCyclesι (n : ℕ) :
    (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ n))).singularHomology R n ⟶
      filteredSpaceChainGroup R hX n :=
  TopPair.singularHomologyMap (TopTriple.totalToOuter.app
    (TopTriple.ofInclusions (hX (by lia : (-1 : ℤ) ≤ n - 1)) (hX (by lia : (n : ℤ) - 1 ≤ n)))) R n

/-- The map `Hₙ(X i, X (-1)) ⟶ Hₙ(X j, X (-1))` induced by the inclusion of `X i` into `X j`, for
`-1 ≤ i ≤ j`. -/
abbrev filteredSpaceBaseMap {i j : ℤ} (hi : -1 ≤ i) (hij : i ≤ j) (n : ℕ) :
    (TopPair.ofInclusion (hX hi)).singularHomology R n ⟶
      (TopPair.ofInclusion (hX (hi.trans hij))).singularHomology R n :=
  TopPair.singularHomologyMap (TopTriple.innerToTotal.app (TopTriple.ofInclusions (hX hi) (hX hij)))
    R n

/-- The map `Hₙ(X n, X (-1)) ⟶ Hₙ(X (n + 1), X (-1))` induced by the inclusion of `X n`. -/
abbrev filteredSpaceBaseToSucc (n : ℕ) :
    (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ n))).singularHomology R n ⟶
      (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularHomology R n :=
  filteredSpaceBaseMap R hX (by lia) (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)) n

/-- The maps induced by the inclusions `X i ⊆ X j ⊆ X k` compose to the one induced by
`X i ⊆ X k`. -/
@[reassoc (attr := simp)]
lemma filteredSpaceBaseMap_comp_filteredSpaceBaseMap {i j k : ℤ} (hi : -1 ≤ i) (hij : i ≤ j)
    (hjk : j ≤ k) (n : ℕ) :
    filteredSpaceBaseMap R hX hi hij n ≫ filteredSpaceBaseMap R hX (hi.trans hij) hjk n =
      filteredSpaceBaseMap R hX hi (hij.trans hjk) n :=
  (TopPair.singularHomologyMap_comp ..).symm.trans <|
    -- Both composites of pair maps are inclusions, so they agree pointwise.
    congrArg (TopPair.singularHomologyMap · R n) (by ext : 2 <;> rfl)

/-- Under the identification of the chain group in degree `n + 1` with the homology of
`(X (n + 1), X n)`, the map `Hₙ₊₁(X (n + 1), X (-1)) ⟶ Hₙ₊₁(X (n + 1), X n)` is induced by the
identity of `X (n + 1)`. -/
-- The pairs of `TopPair.singularHomologyMap` are those of the left side, of which the triple's
-- total and outer pairs are unfoldings: `simp` needs the two sides' types to agree reducibly, both
-- to close the goal and to use the `_assoc` form inside a composite.
@[reassoc (attr := simp)]
lemma filteredSpaceCyclesι_comp_eqToHom (n : ℕ)
    (h : filteredSpaceChainGroup R hX (n + 1) =
      (TopPair.ofInclusion (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularHomology R
        (n + 1)) :
    filteredSpaceCyclesι R hX (n + 1) ≫ eqToHom h =
      TopPair.singularHomologyMap
        (P := TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))))
        (P' := TopPair.ofInclusion (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ))))
        (TopTriple.totalToOuter.app (filteredSpaceBaseTriple hX n)) R (n + 1) :=
  -- Both maps are induced by the identity of `X (n + 1)`, from the same pair
  -- `(X (n + 1), X (-1))`.
  (TopPair.singularHomologyMap_comp_eqToHom_of_eq R
    (h := hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))
    (h₁ := hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))) rfl rfl (congrArg X (by lia)) rfl
    (TopTriple.totalToOuter.app (TopTriple.ofInclusions
      (hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) - 1))
      (hX (by lia : ((n + 1 : ℕ) : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ)))))
    (TopTriple.totalToOuter.app (filteredSpaceBaseTriple hX n)) (fun _ ↦ rfl) (n + 1)).trans
    -- The identity is on the pair `TopPair.ofInclusion`, and the map that follows starts at the
    -- total pair of `filteredSpaceBaseTriple`, the same pair after unfolding `TopTriple.totalPair`.
    (by rw [eqToHom_refl]; exact Category.id_comp _)

/-- The differential of the step complex is the connecting morphism of the triple
`(X (n + 1), X n, X (-1))` followed by the map `Hₙ(X n, X (-1)) ⟶ Hₙ(X n, X (n - 1))`. -/
lemma filteredSpaceChainComplexD_eq_filteredSpaceBaseδ_comp (n : ℕ) :
    filteredSpaceChainComplexD R hX n =
      filteredSpaceBaseδ R hX n ≫ filteredSpaceCyclesι R hX n := by
  rw [filteredSpaceChainComplexD_def, Category.assoc]
  exact congrArg (_ ≫ ·)
    (TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter R
      (hX (by lia : (-1 : ℤ) ≤ n - 1)) (hX (by lia : (n : ℤ) - 1 ≤ n))
      (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ))) (n + 1) n).symm

section Concentrated

variable {R} {hX}
variable (hvan : ∀ (j : ℤ) (n : ℕ), (n : ℤ) ≠ j →
  IsZero ((TopPair.ofInclusion (hX (sub_le_self j zero_le_one))).singularHomology R n))
include hvan

/-- If the homology of every step `(X j, X (j - 1))` of a filtration is concentrated in degree
`j`, then so is the homology of every pair `(X j, X i)` with `i + 1 = j`. -/
theorem isZero_singularHomology_filteredSpace_of_add_one_eq {i j : ℤ} (hij : i + 1 = j) {k : ℕ}
    (hk : (k : ℤ) ≠ j) :
    IsZero ((TopPair.ofInclusion (hX (by lia : i ≤ j))).singularHomology R k) :=
  (TopPair.isZero_singularHomology_ofInclusion_congr R _ _ rfl (congrArg X (by lia)) k).1
    (hvan j k hk)

/-- **Vanishing below the stage**: if the homology of every step `(X j, X (j - 1))` of a filtration
is concentrated in degree `j`, then `Hₖ(X j, X (-1)) = 0` for `-1 ≤ j < k`. -/
theorem isZero_singularHomology_filteredSpace_neg_one_of_lt {j : ℤ} (hj : -1 ≤ j) {k : ℕ}
    (hjk : j < k) :
    IsZero ((TopPair.ofInclusion (hX hj)).singularHomology R k) := by
  induction j, hj using Int.leInduction with
  | base => exact TopPair.isZero_singularHomology_ofInclusion_self R (X (-1)) k
  | succ j hj ih =>
    exact (TopTriple.ofInclusions (hX hj) (hX (by lia : j ≤ j + 1))
      ).isZero_singularHomology_totalPair R k (ih (by lia))
        (isZero_singularHomology_filteredSpace_of_add_one_eq hvan rfl (by lia))

/-- **Vanishing above the stage**: if the homology of every step `(X j, X (j - 1))` of a filtration
is concentrated in degree `j`, then `Hₖ(X m, X j) = 0` for `k ≤ j ≤ m`. -/
theorem isZero_singularHomology_filteredSpace_of_le {j m : ℤ} (hjm : j ≤ m) {k : ℕ}
    (hkj : (k : ℤ) ≤ j) :
    IsZero ((TopPair.ofInclusion (hX hjm)).singularHomology R k) := by
  induction m, hjm using Int.leInduction with
  | base => exact TopPair.isZero_singularHomology_ofInclusion_self R (X j) k
  | succ m hjm ih =>
    exact (TopTriple.ofInclusions (hX hjm) (hX (by lia : m ≤ m + 1))
      ).isZero_singularHomology_totalPair R k ih
        (isZero_singularHomology_filteredSpace_of_add_one_eq hvan rfl (by lia))

/-- The map `Hₙ(X n, X (-1)) ⟶ Hₙ(X n, X (n - 1))` is a monomorphism, since its kernel is a
quotient of `Hₙ(X (n - 1), X (-1)) = 0`. -/
theorem mono_filteredSpaceCyclesι (n : ℕ) : Mono (filteredSpaceCyclesι R hX n) :=
  ((TopTriple.ofInclusions (hX (by lia : (-1 : ℤ) ≤ n - 1))
    (hX (by lia : (n : ℤ) - 1 ≤ n))).singularHomology_exact_total R n).mono_g
    ((isZero_singularHomology_filteredSpace_neg_one_of_lt hvan (by lia) (by lia)).eq_of_src _ _)

omit hvan in
/-- The map `Hₙ(X n, X (-1)) ⟶ Hₙ(X n, X (n - 1))`, read in the step complex. -/
private abbrev cyclesι (n : ℕ) :
    (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ n))).singularHomology R n ⟶
      (filteredSpaceChainComplex R hX).X n :=
  filteredSpaceCyclesι R hX n ≫ eqToHom (filteredSpaceChainComplex_X R hX n).symm

omit hvan in
/-- The differential of the step complex out of degree `n + 1` factors through the connecting
morphism of the triple `(X (n + 1), X n, X (-1))`. -/
private lemma filteredSpaceChainComplex_d_eq (n : ℕ) :
    (filteredSpaceChainComplex R hX).d (n + 1) n =
      eqToHom (filteredSpaceChainComplex_X R hX (n + 1)) ≫ filteredSpaceBaseδ R hX n ≫
        cyclesι n := by
  rw [filteredSpaceChainComplex_d, filteredSpaceChainComplexD_eq_filteredSpaceBaseδ_comp]
  simp only [cyclesι, Category.assoc]

omit hvan in
/-- The map `Hₙ(X n, X (-1)) ⟶ Hₙ(X n, X (n - 1))` followed by the outgoing differential is
zero. -/
private lemma cyclesι_comp_d (n : ℕ) :
    cyclesι (hX := hX) (R := R) n ≫ (filteredSpaceChainComplex R hX).d n (n - 1) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [cyclesι, Nat.add_one_sub_one, filteredSpaceChainComplex_d,
      filteredSpaceChainComplexD_eq_filteredSpaceBaseδ_comp, Category.assoc, eqToHom_trans_assoc,
      eqToIso.hom, filteredSpaceCyclesι_comp_eqToHom_assoc]
    exact ((filteredSpaceBaseTriple hX n).comp_singularHomologyδ_assoc R (n + 1) n rfl _).trans
      zero_comp

private lemma mono_cyclesι (n : ℕ) : Mono (cyclesι (hX := hX) (R := R) n) := by
  have := mono_filteredSpaceCyclesι hvan n
  infer_instance

/-- The sequence `Hₙ(X n, X (-1)) ⟶ Hₙ(X n, X (n - 1)) ⟶ Hₙ₋₁(X (n - 1), X (n - 2))` is exact. -/
private lemma cycles_exact (n : ℕ) :
    (ShortComplex.mk _ _ (cyclesι_comp_d (hX := hX) (R := R) n)).Exact := by
  cases n with
  | zero =>
    rw [ShortComplex.exact_iff_epi _ ((filteredSpaceChainComplex R hX).shape 0 0 (by simp))]
    -- In degree `0` the map is induced by the identity of the pair `(X 0, X (-1))`.
    have e : TopTriple.totalToOuter.app (TopTriple.ofInclusions
        (hX (by lia : (-1 : ℤ) ≤ ((0 : ℕ) : ℤ) - 1)) (hX (by lia : ((0 : ℕ) : ℤ) - 1 ≤ (0 : ℕ)))) =
        𝟙 (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ (0 : ℕ)))) := by
      ext : 2 <;> rfl
    have e' : filteredSpaceCyclesι R hX 0 = 𝟙 _ := by
      rw [filteredSpaceCyclesι]
      erw [e, TopPair.singularHomologyMap_id]
      rfl
    have : IsIso (filteredSpaceCyclesι R hX 0) := by
      rw [e']
      infer_instance
    exact inferInstanceAs (Epi (_ ≫ _))
  | succ n =>
    have := mono_cyclesι hvan n
    let φ :
        ShortComplex.mk _ _ ((filteredSpaceBaseTriple hX n).comp_singularHomologyδ R (n + 1) n) ⟶
          ShortComplex.mk _ _ (cyclesι_comp_d (hX := hX) (R := R) (n + 1)) :=
      { τ₁ := 𝟙 _
        τ₂ := (filteredSpaceChainGroupSuccIso R hX n).inv ≫
          eqToHom (filteredSpaceChainComplex_X R hX (n + 1)).symm
        τ₃ := cyclesι (hX := hX) (R := R) n
        comm₁₂ := by
          dsimp only
          refine (Category.id_comp _).trans (Eq.trans ?_
            (filteredSpaceCyclesι_comp_eqToHom_assoc R hX n
              (congrArg (TopPair.singularHomology · R (n + 1))
                (filteredSpace_ofInclusion_succ hX n).symm) _))
          simp only [cyclesι, eqToIso.inv, eqToHom_trans]
          rfl
        comm₂₃ := by
          simp [cyclesι, filteredSpaceChainComplexD_eq_filteredSpaceBaseδ_comp] }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (_ ≫ eqToHom _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (cyclesι (hX := hX) (R := R) n))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
      ((filteredSpaceBaseTriple hX n).singularHomology_exact_outer R (n + 1) n)

/-- `Hₙ(X n, X (-1))` is the kernel of the outgoing differential of the step complex. -/
private def cyclesIsKernel (n : ℕ) :
    IsLimit (KernelFork.ofι (cyclesι n) (cyclesι_comp_d (hX := hX) (R := R) n)) := by
  have := mono_cyclesι hvan n
  exact (cycles_exact hvan n).fIsKernel

/-- The map `Hₙ(X n, X (-1)) ⟶ Hₙ(X (n + 1), X (-1))` is an epimorphism: its cokernel embeds in
`Hₙ(X (n + 1), X n) = 0`. -/
private lemma epi_filteredSpaceBaseToSucc (n : ℕ) : Epi (filteredSpaceBaseToSucc R hX n) :=
  ((filteredSpaceBaseTriple hX n).singularHomology_exact_total R n).epi_f
    ((isZero_singularHomology_filteredSpace_of_add_one_eq hvan (i := n) (j := (n + 1 : ℕ))
      (by lia) (by lia)).eq_of_tgt _ _)

/-- The kernel lift of the incoming differential through `Hₙ(X n, X (-1))` is the connecting
morphism of the triple `(X (n + 1), X n, X (-1))`. -/
private lemma cycles_lift_eq (n : ℕ) :
    (cyclesIsKernel hvan n).lift
        (KernelFork.ofι ((filteredSpaceChainComplex R hX).d (n + 1) n)
          ((filteredSpaceChainComplex R hX).d_comp_d (n + 1) n (n - 1))) =
      (eqToHom (filteredSpaceChainComplex_X R hX (n + 1)) ≫
        (filteredSpaceChainGroupSuccIso R hX n).hom) ≫
        (filteredSpaceBaseTriple hX n).singularHomologyδ R (n + 1) n := by
  have := mono_cyclesι hvan n
  rw [← cancel_mono (cyclesι (hX := hX) (R := R) n), Category.assoc, Category.assoc,
    ← Category.assoc (filteredSpaceChainGroupSuccIso R hX n).hom, ← filteredSpaceChainComplex_d_eq]
  exact Fork.IsLimit.lift_ι _

/-- **The homology of the step complex as a left homology datum**: in degree `n` the cycles are
`Hₙ(X n, X (-1))`, and the homology is `Hₙ(X (n + 1), X (-1))`, the quotient of the cycles by the
image of the connecting morphism of the triple `(X (n + 1), X n, X (-1))`. -/
private def leftHomologyData (n : ℕ) :
    ((filteredSpaceChainComplex R hX).sc' (n + 1) n (n - 1)).LeftHomologyData where
  K := (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ n))).singularHomology R n
  H := (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularHomology R n
  i := cyclesι (hX := hX) (R := R) n
  wi := cyclesι_comp_d n
  hi := cyclesIsKernel hvan n
  π := filteredSpaceBaseToSucc R hX n
  wπ := by
    refine (congrArg (· ≫ _) (cycles_lift_eq hvan n)).trans ?_
    rw [Category.assoc]
    exact (congrArg (_ ≫ ·)
      ((filteredSpaceBaseTriple hX n).singularHomologyδ_comp R (n + 1) n)).trans comp_zero
  hπ := have : Epi (TopPair.singularHomologyMap
      (TopTriple.innerToTotal.app (filteredSpaceBaseTriple hX n)) R n) :=
      epi_filteredSpaceBaseToSucc hvan n
    isCokernelEpiComp
    ((filteredSpaceBaseTriple hX n).singularHomology_exact_inner R (n + 1) n).gIsCokernel
    (eqToHom (filteredSpaceChainComplex_X R hX (n + 1)) ≫
      (filteredSpaceChainGroupSuccIso R hX n).hom) (cycles_lift_eq hvan n)

/-- **The cycles of the step complex** of a filtration whose steps carry homology in one degree:
in degree `n` they are `Hₙ(X n, X (-1))`. -/
def filteredSpaceChainComplexCyclesIso (n : ℕ) :
    (filteredSpaceChainComplex R hX).cycles n ≅
      (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ n))).singularHomology R n :=
  (filteredSpaceChainComplex R hX).cyclesIsoSc' (n + 1) n (n - 1) (by simp)
    (ChainComplex.next_nat n) ≪≫
    (leftHomologyData hvan n).cyclesIso

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso`, the inclusion of the cycles into the chain
group `Hₙ(X n, X (n - 1))` is induced by the identity of `X n`. -/
@[reassoc (attr := simp)]
lemma filteredSpaceChainComplexCyclesIso_inv_comp_iCycles (n : ℕ) :
    (filteredSpaceChainComplexCyclesIso hvan n).inv ≫
        (filteredSpaceChainComplex R hX).iCycles n =
      filteredSpaceCyclesι R hX n ≫ eqToHom (filteredSpaceChainComplex_X R hX n).symm :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((filteredSpaceChainComplex R hX).cyclesIsoSc'_inv_iCycles _ _ _ _ _)).trans
      (leftHomologyData hvan n).cyclesIso_inv_comp_iCycles

/-- **The homology of the step complex** of a filtration `X : ℤ → Set Y` of a space by subsets,
when the homology of each step is concentrated in its own degree
(`Hₖ(X j, X (j - 1)) = 0` for `k ≠ j`): in degree `n` it is the relative singular homology
`Hₙ(X (n + 1), X (-1))`. -/
def filteredSpaceChainComplexHomologyIso (n : ℕ) :
    (filteredSpaceChainComplex R hX).homology n ≅
      (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularHomology R n :=
  (filteredSpaceChainComplex R hX).homologyIsoSc' (n + 1) n (n - 1) (by simp)
    (ChainComplex.next_nat n) ≪≫ (leftHomologyData hvan n).homologyIso

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso` and
`TauCeti.filteredSpaceChainComplexHomologyIso`, the projection from the cycles to the homology of
the step complex is induced by the inclusion of `X n` into `X (n + 1)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_filteredSpaceChainComplexHomologyIso_hom (n : ℕ) :
    (filteredSpaceChainComplex R hX).homologyπ n ≫
        (filteredSpaceChainComplexHomologyIso hvan n).hom =
      (filteredSpaceChainComplexCyclesIso hvan n).hom ≫ filteredSpaceBaseToSucc R hX n := by
  have h' := (filteredSpaceChainComplex R hX).π_homologyIsoSc'_hom_assoc (n + 1) n (n - 1) (by simp)
    (ChainComplex.next_nat n) (leftHomologyData hvan n).homologyIso.hom
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom] at h'
  exact h'.trans (Category.assoc _ _ _).symm

/-- **The homology of the step complex is the homology of any later stage**: if the homology of
each step of a filtration `X` is concentrated in its own degree, the homology of the step complex
in degree `n` is `Hₙ(X m, X (-1))` for every `m ≥ n + 1`, through
`TauCeti.filteredSpaceChainComplexHomologyIso` and the map induced by the inclusion of `X (n + 1)`
into `X m`. -/
def filteredSpaceChainComplexHomologyIsoOfLE (n : ℕ) {m : ℤ} (hm : (n : ℤ) + 1 ≤ m) :
    (filteredSpaceChainComplex R hX).homology n ≅
      (TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ m))).singularHomology R n :=
  have := (TopTriple.ofInclusions (hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))
    (hX (by lia : ((n + 1 : ℕ) : ℤ) ≤ m))).isIso_singularHomologyMap_innerToTotal_of_isZero R n
      (isZero_singularHomology_filteredSpace_of_le hvan (by lia : ((n + 1 : ℕ) : ℤ) ≤ m) (by lia))
      (isZero_singularHomology_filteredSpace_of_le hvan (by lia : ((n + 1 : ℕ) : ℤ) ≤ m) (by lia))
  -- Elaborated before the stated type, whose pairs `TopPair.ofInclusion` hide `this` from
  -- instance search.
  (filteredSpaceChainComplexHomologyIso hvan n ≪≫ asIso (TopPair.singularHomologyMap
    (TopTriple.innerToTotal.app (TopTriple.ofInclusions
      (hX (by lia : (-1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))) (hX (by lia : ((n + 1 : ℕ) : ℤ) ≤ m)))) R n) :)

/-- The isomorphism `TauCeti.filteredSpaceChainComplexHomologyIsoOfLE` is
`TauCeti.filteredSpaceChainComplexHomologyIso` followed by the map
`Hₙ(X (n + 1), X (-1)) ⟶ Hₙ(X m, X (-1))` induced by the inclusion of `X (n + 1)` into `X m`. -/
lemma filteredSpaceChainComplexHomologyIsoOfLE_hom (n : ℕ) {m : ℤ} (hm : (n : ℤ) + 1 ≤ m) :
    (filteredSpaceChainComplexHomologyIsoOfLE hvan n hm).hom =
      (filteredSpaceChainComplexHomologyIso hvan n).hom ≫
        filteredSpaceBaseMap R hX (by lia) (by lia : ((n + 1 : ℕ) : ℤ) ≤ m) n :=
  (rfl)

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso` and
`TauCeti.filteredSpaceChainComplexHomologyIsoOfLE`, the projection from the cycles to the homology
of the step complex is the map `Hₙ(X n, X (-1)) ⟶ Hₙ(X m, X (-1))` induced by the inclusion of
`X n` into `X m`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfLE_hom (n : ℕ) {m : ℤ}
    (hm : (n : ℤ) + 1 ≤ m) :
    (filteredSpaceChainComplex R hX).homologyπ n ≫
        (filteredSpaceChainComplexHomologyIsoOfLE hvan n hm).hom =
      (filteredSpaceChainComplexCyclesIso hvan n).hom ≫
        filteredSpaceBaseMap R hX (by lia) (by lia : (n : ℤ) ≤ m) n := by
  refine (congrArg (_ ≫ ·) (filteredSpaceChainComplexHomologyIsoOfLE_hom hvan n hm)).trans <|
    (homologyπ_comp_filteredSpaceChainComplexHomologyIso_hom_assoc hvan n _).trans <|
      congrArg (_ ≫ ·) (filteredSpaceBaseMap_comp_filteredSpaceBaseMap R hX _ _ _ n)

variable (h₀ : X (-1) = ∅) {b : ℤ} (hb : X b = Set.univ)
include h₀ hb

/-- **The step complex of a filtration whose steps carry homology in one degree computes the
homology of the space.** Let `X : ℤ → Set Y` be an increasing family of subsets of `Y` with
`X (-1) = ∅` and `X b = Y` for some `b`, such that each step `(X j, X (j - 1))` has relative
homology only in degree `j`. Then the homology of `TauCeti.filteredSpaceChainComplex`, the complex
of the groups `Hₙ(X n, X (n - 1))` with the connecting morphisms of triples as differentials, is
`Hₙ(Y)` in every degree `n`. It is `TauCeti.filteredSpaceChainComplexHomologyIsoOfLE` at a stage
`X m = Y`, followed by the inverse of the quotient map `Hₙ(Y) ⟶ Hₙ(Y, ∅)`. -/
def filteredSpaceChainComplexHomologyIsoSingularHomology (n : ℕ) :
    (filteredSpaceChainComplex R hX).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj Y :=
  have hm : X (max b (n + 1)) = Set.univ :=
    Set.eq_univ_of_univ_subset (hb ▸ hX (le_max_left b (n + 1)))
  have e : TopPair.ofInclusion (hX (by lia : (-1 : ℤ) ≤ max b (n + 1))) =
      TopPair.ofInclusion (Set.empty_subset (Set.univ : Set Y)) :=
    TopPair.ofInclusion_congr _ _ h₀ hm
  have : IsEmpty (TopPair.ofInclusion (Set.empty_subset (Set.univ : Set Y))).snd :=
    inferInstanceAs (IsEmpty (∅ : Set Y))
  have : IsIso
      ((TopPair.ofInclusion (Set.empty_subset (Set.univ : Set Y))).singularHomologyπ R n) :=
    inferInstance
  filteredSpaceChainComplexHomologyIsoOfLE hvan n (le_max_right b (n + 1)) ≪≫
    eqToIso (congrArg (TopPair.singularHomology · R n) e) ≪≫
    (asIso ((TopPair.ofInclusion (Set.empty_subset (Set.univ : Set Y))).singularHomologyπ R n)).symm
    ≪≫ ((AlgebraicTopology.singularHomologyFunctor A n).obj R).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ Y))

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso` and
`TauCeti.filteredSpaceChainComplexHomologyIsoSingularHomology`, the projection from the cycles to
the homology of the step complex, followed by the map `Hₙ(Y) ⟶ Hₙ(Set.univ, ∅)` (the identification
of `Y` with `Set.univ`, then the quotient map), is the map `Hₙ(X n, X (-1)) ⟶ Hₙ(X m, X (-1))`
induced by the inclusion of `X n` into the stage `X m = Set.univ`, `m = max b (n + 1)`, followed
by the transport along `(X m, X (-1)) = (Set.univ, ∅)`. -/
lemma homologyπ_comp_filteredSpaceChainComplexHomologyIsoSingularHomology_hom (n : ℕ) :
    (filteredSpaceChainComplex R hX).homologyπ n ≫
        (filteredSpaceChainComplexHomologyIsoSingularHomology hvan h₀ hb n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map
          (TopCat.isoOfHomeo (Homeomorph.Set.univ Y)).inv ≫
        (TopPair.ofInclusion (Set.empty_subset (Set.univ : Set Y))).singularHomologyπ R n =
      (filteredSpaceChainComplexCyclesIso hvan n).hom ≫
        filteredSpaceBaseMap R hX (by lia) (by lia : (n : ℤ) ≤ max b (n + 1)) n ≫
        eqToHom (congrArg (TopPair.singularHomology · R n) (TopPair.ofInclusion_congr _ _ h₀
          (Set.eq_univ_of_univ_subset (hb ▸ hX (le_max_left b (n + 1)))))) := by
  rw [filteredSpaceChainComplexHomologyIsoSingularHomology]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
  -- The two maps after `eqToHom` are the inverse of the last two factors of the definition,
  -- unfolded. `rw` and `simp` do not see this: the target of the quotient map is the homology of
  -- `(TopPair.ofInclusion _).fst`, and the source of the map induced by the homeomorphism is
  -- the same object only after unfolding `AlgebraicTopology.singularHomologyFunctor`.
  exact (homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfLE_hom_assoc hvan n _ _).trans
    ((congrArg (_ ≫ _ ≫ _ ≫ ·) (Iso.hom_inv_id _)).trans (by rw [Category.comp_id]))

/-- `homologyπ_comp_filteredSpaceChainComplexHomologyIsoSingularHomology_hom` followed by a further
morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma homologyπ_comp_filteredSpaceChainComplexHomologyIsoSingularHomology_hom_assoc (n : ℕ)
    {Z : _} (g' : _ ⟶ Z) :
    (filteredSpaceChainComplex R hX).homologyπ n ≫
        (filteredSpaceChainComplexHomologyIsoSingularHomology hvan h₀ hb n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map
          (TopCat.isoOfHomeo (Homeomorph.Set.univ Y)).inv ≫
        (TopPair.ofInclusion (Set.empty_subset (Set.univ : Set Y))).singularHomologyπ R n ≫ g' =
      (filteredSpaceChainComplexCyclesIso hvan n).hom ≫
        filteredSpaceBaseMap R hX (by lia) (by lia : (n : ℤ) ≤ max b (n + 1)) n ≫
        eqToHom (congrArg (TopPair.singularHomology · R n) (TopPair.ofInclusion_congr _ _ h₀
          (Set.eq_univ_of_univ_subset (hb ▸ hX (le_max_left b (n + 1)))))) ≫ g' :=
  ((Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
   (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
   Category.assoc _ _ _).symm.trans <|
    (eq_whisker
      (homologyπ_comp_filteredSpaceChainComplexHomologyIsoSingularHomology_hom ..) g').trans <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      Category.assoc _ _ _

end Concentrated

end TauCeti

end
