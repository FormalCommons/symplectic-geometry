/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic

/-!
# The chain complex of a filtration whose steps carry homology in one degree

Let `X 0 ⊆ X 1 ⊆ X 2 ⊆ ⋯` be an increasing sequence of subsets of a space `Y`. Its *step complex*
(`TauCeti.filteredSpaceChainComplex`) has in degree `n` the relative singular homology
`Hₙ(X (n + 1), X n)` of the `n`th step, and its differential
`Hₙ₊₁(X (n + 2), X (n + 1)) ⟶ Hₙ(X (n + 1), X n)` is the connecting morphism of the triple
`(X (n + 2), X (n + 1), X n)` (`TauCeti.filteredSpaceChainComplexD`). For the skeleta of a CW
complex, with `X n` the `(n - 1)`-skeleton, it is the cellular chain complex; for the sublevels of
a Morse function whose critical points are ordered by index, it is the Morse–Milnor sublevel
complex.

If the homology of every step is concentrated in its own degree, `Hₖ(X (n + 1), X n) = 0` for
`k ≠ n`, then the homology of the step complex in degree `n` is the relative homology
`Hₙ(X (n + 2), X 0)` (`TauCeti.filteredSpaceChainComplexHomologyIso`), and also `Hₙ(X m, X 0)` for
every `m ≥ n + 2` (`TauCeti.filteredSpaceChainComplexHomologyIsoOfLE`). In particular, when
`X 0 = ∅` and the filtration reaches all of `Y`, the step complex computes the singular homology
of `Y`.

The proof adapts Tau Ceti's `TauCeti.cellularHomologyIso`, with the stages of the filtration in
place of the skeleta and the vanishing hypothesis in place of
`TauCeti.isZero_singularHomology_skeletonPair_of_ne`: the cycles in degree `n` are
`Hₙ(X (n + 1), X 0)` (`TauCeti.filteredSpaceChainComplexCyclesIso`), and the homology is their
quotient by the image of the connecting morphism of the triple `(X (n + 2), X (n + 1), X 0)`, which
the exact sequence of that triple identifies with `Hₙ(X (n + 2), X 0)`.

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
  {Y : TopCat.{w}} {X : ℕ → Set Y} (hX : ∀ ⦃i j : ℕ⦄, i ≤ j → X i ⊆ X j)

/-- The chain group of the step complex of a filtration in degree `n`: the relative singular
homology `Hₙ(X (n + 1), X n)` of the `n`th step. -/
abbrev filteredSpaceChainGroup (n : ℕ) : A :=
  (TopPair.ofInclusion (hX n.le_succ)).singularHomology R n

/-- The triple `(X (n + 2), X (n + 1), X n)` of three consecutive stages of a filtration. -/
abbrev filteredSpaceTriple (n : ℕ) : TopTriple.{w} :=
  TopTriple.ofInclusions (hX n.le_succ) (hX (n + 1).le_succ)

/-- The triple `(X (n + 1), X n, X 0)`: two consecutive stages of a filtration and its first
stage. -/
abbrev filteredSpaceBaseTriple (n : ℕ) : TopTriple.{w} :=
  TopTriple.ofInclusions (hX (Nat.zero_le n)) (hX n.le_succ)

/-- The connecting morphism `Hₙ₊₁(X (n + 2), X (n + 1)) ⟶ Hₙ(X (n + 1))` of the pair
`(X (n + 2), X (n + 1))`. -/
abbrev filteredSpacePairδ (n : ℕ) :
    filteredSpaceChainGroup R hX (n + 1) ⟶
      (TopCat.toSSet.obj (TopCat.of (X (n + 1)))).homology R n :=
  (TopPair.ofInclusion (hX (n + 1).le_succ)).singularHomologyδ R (n + 1) n

/-- The map `Hₙ(X (n + 1)) ⟶ Hₙ(X (n + 1), X n)` to relative homology. -/
abbrev filteredSpacePairπ (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (X (n + 1)))).homology R n ⟶ filteredSpaceChainGroup R hX n :=
  (TopPair.ofInclusion (hX n.le_succ)).singularHomologyπ R n

/-- The map `Hₙ₊₁(X (n + 2)) ⟶ Hₙ₊₁(X (n + 2), X (n + 1))` followed by the connecting morphism of
that pair is zero. -/
@[reassoc (attr := simp)]
lemma filteredSpacePairπ_comp_filteredSpacePairδ (n : ℕ) :
    filteredSpacePairπ R hX (n + 1) ≫ filteredSpacePairδ R hX n = 0 :=
  (TopPair.ofInclusion (hX (n + 1).le_succ)).singularHomologyπ_comp_singularHomologyδ R (n + 1) n

/-- The differential `Hₙ₊₁(X (n + 2), X (n + 1)) ⟶ Hₙ(X (n + 1), X n)` of the step complex of a
filtration: the connecting morphism of the triple `(X (n + 2), X (n + 1), X n)`. -/
def filteredSpaceChainComplexD (n : ℕ) :
    filteredSpaceChainGroup R hX (n + 1) ⟶ filteredSpaceChainGroup R hX n :=
  filteredSpacePairδ R hX n ≫ filteredSpacePairπ R hX n

/-- The differential of the step complex is the connecting morphism of the pair
`(X (n + 2), X (n + 1))` followed by the map `Hₙ(X (n + 1)) ⟶ Hₙ(X (n + 1), X n)`. -/
lemma filteredSpaceChainComplexD_def (n : ℕ) :
    filteredSpaceChainComplexD R hX n = filteredSpacePairδ R hX n ≫ filteredSpacePairπ R hX n :=
  (rfl)

/-- The differential of the step complex is the connecting morphism of the triple
`(X (n + 2), X (n + 1), X n)` of three consecutive stages. -/
lemma filteredSpaceChainComplexD_eq_singularHomologyδ (n : ℕ) :
    filteredSpaceChainComplexD R hX n = (filteredSpaceTriple hX n).singularHomologyδ R (n + 1) n :=
  ((filteredSpaceTriple hX n).singularHomologyδ_eq_comp_singularHomologyπ R (n + 1) n).symm

/-- Two consecutive differentials of the step complex compose to zero: each is the connecting
morphism of a pair followed by the map to relative homology, and the map
`Hₙ₊₁(X (n + 2)) ⟶ Hₙ₊₁(X (n + 2), X (n + 1))` followed by the connecting morphism of that pair is
zero. -/
@[reassoc (attr := simp)]
lemma filteredSpaceChainComplexD_comp_filteredSpaceChainComplexD (n : ℕ) :
    filteredSpaceChainComplexD R hX (n + 1) ≫ filteredSpaceChainComplexD R hX n = 0 := by
  simp only [filteredSpaceChainComplexD_def, Category.assoc,
    filteredSpacePairπ_comp_filteredSpacePairδ_assoc, zero_comp, comp_zero]

/-- The step complex of a filtration `X` of a space by subsets: in degree `n` the relative singular
homology `Hₙ(X (n + 1), X n)`, with the connecting morphisms of the triples of consecutive stages
as differentials. -/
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

/-- The connecting morphism `Hₙ₊₁(X (n + 2), X (n + 1)) ⟶ Hₙ(X (n + 1), X 0)` of the triple
`(X (n + 2), X (n + 1), X 0)`. -/
abbrev filteredSpaceBaseδ (n : ℕ) :
    filteredSpaceChainGroup R hX (n + 1) ⟶
      (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n :=
  (filteredSpaceBaseTriple hX (n + 1)).singularHomologyδ R (n + 1) n

/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)` induced by the identity of `X (n + 1)`. -/
abbrev filteredSpaceCyclesι (n : ℕ) :
    (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n ⟶
      filteredSpaceChainGroup R hX n :=
  TopPair.singularHomologyMap (TopTriple.totalToOuter.app (filteredSpaceBaseTriple hX n)) R n

/-- The map `Hₙ(X i, X 0) ⟶ Hₙ(X j, X 0)` induced by the inclusion of `X i` into `X j`, for
`i ≤ j`. -/
abbrev filteredSpaceBaseMap {i j : ℕ} (hij : i ≤ j) (n : ℕ) :
    (TopPair.ofInclusion (hX (Nat.zero_le i))).singularHomology R n ⟶
      (TopPair.ofInclusion (hX (Nat.zero_le j))).singularHomology R n :=
  TopPair.singularHomologyMap
    (TopTriple.innerToTotal.app (TopTriple.ofInclusions (hX (Nat.zero_le i)) (hX hij))) R n

/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 2), X 0)` induced by the inclusion of `X (n + 1)`. -/
abbrev filteredSpaceBaseToSucc (n : ℕ) :
    (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n ⟶
      (TopPair.ofInclusion (hX (Nat.zero_le (n + 2)))).singularHomology R n :=
  filteredSpaceBaseMap R hX (n + 1).le_succ n

/-- The maps induced by the inclusions `X i ⊆ X j ⊆ X k` compose to the one induced by
`X i ⊆ X k`. -/
@[reassoc (attr := simp)]
lemma filteredSpaceBaseMap_comp_filteredSpaceBaseMap {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (n : ℕ) :
    filteredSpaceBaseMap R hX hij n ≫ filteredSpaceBaseMap R hX hjk n =
      filteredSpaceBaseMap R hX (hij.trans hjk) n :=
  (TopPair.singularHomologyMap_comp ..).symm.trans <|
    -- Both composites of pair maps are inclusions, so they agree pointwise.
    congrArg (TopPair.singularHomologyMap · R n) (by ext : 2 <;> rfl)

/-- The differential of the step complex is the connecting morphism of the triple
`(X (n + 2), X (n + 1), X 0)` followed by the map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)`. -/
lemma filteredSpaceChainComplexD_eq_filteredSpaceBaseδ_comp (n : ℕ) :
    filteredSpaceChainComplexD R hX n = filteredSpaceBaseδ R hX n ≫ filteredSpaceCyclesι R hX n :=
  (filteredSpaceChainComplexD_eq_singularHomologyδ R hX n).trans
    (TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter R (hX (Nat.zero_le n))
      (hX n.le_succ) (hX (n + 1).le_succ) (n + 1) n).symm

/-- The map `Hₙ₊₁(X (n + 2), X 0) ⟶ Hₙ₊₁(X (n + 2), X (n + 1))` followed by the connecting
morphism of the triple `(X (n + 2), X (n + 1), X 0)` is zero. -/
@[reassoc (attr := simp)]
lemma filteredSpaceCyclesι_comp_filteredSpaceBaseδ (n : ℕ) :
    filteredSpaceCyclesι R hX (n + 1) ≫ filteredSpaceBaseδ R hX n = 0 :=
  (filteredSpaceBaseTriple hX (n + 1)).comp_singularHomologyδ R (n + 1) n

/-- The connecting morphism of the triple `(X (n + 2), X (n + 1), X 0)` followed by the map
`Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 2), X 0)` is zero. -/
@[reassoc (attr := simp)]
lemma filteredSpaceBaseδ_comp_filteredSpaceBaseToSucc (n : ℕ) :
    filteredSpaceBaseδ R hX n ≫ filteredSpaceBaseToSucc R hX n = 0 :=
  (filteredSpaceBaseTriple hX (n + 1)).singularHomologyδ_comp R (n + 1) n

/-- Exactness at `Hₙ₊₁(X (n + 2), X (n + 1))` in the long exact sequence of the triple
`(X (n + 2), X (n + 1), X 0)`. -/
lemma filteredSpaceBaseTriple_exact_outer (n : ℕ) :
    (ShortComplex.mk _ _ (filteredSpaceCyclesι_comp_filteredSpaceBaseδ R hX n)).Exact :=
  (filteredSpaceBaseTriple hX (n + 1)).singularHomology_exact_outer R (n + 1) n

/-- Exactness at `Hₙ(X (n + 1), X 0)` in the long exact sequence of the triple
`(X (n + 2), X (n + 1), X 0)`. -/
lemma filteredSpaceBaseTriple_exact_inner (n : ℕ) :
    (ShortComplex.mk _ _ (filteredSpaceBaseδ_comp_filteredSpaceBaseToSucc R hX n)).Exact :=
  (filteredSpaceBaseTriple hX (n + 1)).singularHomology_exact_inner R (n + 1) n

/-- **Vanishing below the stage**: if the homology of every step of a filtration is concentrated
in its own degree, then `Hₖ(X n, X 0) = 0` for `n ≤ k`. -/
theorem isZero_singularHomology_filteredSpace_zero_of_le
    (h : ∀ n k, k ≠ n → IsZero ((TopPair.ofInclusion (hX n.le_succ)).singularHomology R k))
    {n k : ℕ} (hnk : n ≤ k) :
    IsZero ((TopPair.ofInclusion (hX (Nat.zero_le n))).singularHomology R k) := by
  induction n with
  | zero => exact TopPair.isZero_singularHomology_ofInclusion_self R (X 0) k
  | succ n ih =>
    exact (filteredSpaceBaseTriple hX n).isZero_singularHomology_totalPair R k (ih (by lia))
      (h n k (by lia))

/-- **Vanishing above the stage**: if the homology of every step of a filtration is concentrated
in its own degree, then `Hₖ(X m, X n) = 0` for `k < n ≤ m`. -/
theorem isZero_singularHomology_filteredSpace_of_lt
    (h : ∀ n k, k ≠ n → IsZero ((TopPair.ofInclusion (hX n.le_succ)).singularHomology R k))
    {n m k : ℕ} (hnm : n ≤ m) (hkn : k < n) :
    IsZero ((TopPair.ofInclusion (hX hnm)).singularHomology R k) := by
  induction m, hnm using Nat.le_induction with
  | base => exact TopPair.isZero_singularHomology_ofInclusion_self R (X n) k
  | succ m hnm ih =>
    exact (TopTriple.ofInclusions (hX hnm) (hX m.le_succ)).isZero_singularHomology_totalPair
      R k ih (h m k (by lia))

variable (h : ∀ n k, k ≠ n → IsZero ((TopPair.ofInclusion (hX n.le_succ)).singularHomology R k))
include h

/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)` is a monomorphism, since its kernel is a
quotient of `Hₙ(X n, X 0) = 0`. -/
theorem mono_filteredSpaceCyclesι (n : ℕ) : Mono (filteredSpaceCyclesι R hX n) :=
  ((filteredSpaceBaseTriple hX n).singularHomology_exact_total R n).mono_g
    ((isZero_singularHomology_filteredSpace_zero_of_le R hX h le_rfl).eq_of_src _ _)

omit h in
/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)`, read in the step complex. -/
private abbrev cyclesι (n : ℕ) :
    (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n ⟶
      (filteredSpaceChainComplex R hX).X n :=
  filteredSpaceCyclesι R hX n ≫ eqToHom (filteredSpaceChainComplex_X R hX n).symm

omit h in
/-- The differential of the step complex out of degree `n + 1` factors through the connecting
morphism of the triple `(X (n + 2), X (n + 1), X 0)`. -/
private lemma filteredSpaceChainComplex_d_eq (n : ℕ) :
    (filteredSpaceChainComplex R hX).d (n + 1) n =
      eqToHom (filteredSpaceChainComplex_X R hX (n + 1)) ≫ filteredSpaceBaseδ R hX n ≫
        cyclesι R hX n := by
  rw [filteredSpaceChainComplex_d, filteredSpaceChainComplexD_eq_filteredSpaceBaseδ_comp]
  simp only [cyclesι, Category.assoc]

omit h in
/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)` followed by the outgoing differential is
zero. -/
private lemma cyclesι_comp_d (n : ℕ) :
    cyclesι R hX n ≫ (filteredSpaceChainComplex R hX).d n (n - 1) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp [cyclesι, filteredSpaceChainComplexD_eq_filteredSpaceBaseδ_comp]

private lemma mono_cyclesι (n : ℕ) : Mono (cyclesι R hX n) := by
  have := mono_filteredSpaceCyclesι R hX h n
  infer_instance

/-- The sequence `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n) ⟶ Hₙ₋₁(X n, X (n - 1))` is exact. -/
private lemma cycles_exact (n : ℕ) :
    (ShortComplex.mk _ _ (cyclesι_comp_d R hX n)).Exact := by
  cases n with
  | zero =>
    rw [ShortComplex.exact_iff_epi _ ((filteredSpaceChainComplex R hX).shape 0 0 (by simp))]
    -- In degree `0` the map is induced by the identity of the pair `(X 1, X 0)`.
    have e : TopTriple.totalToOuter.app (filteredSpaceBaseTriple hX 0) =
        𝟙 (TopPair.ofInclusion (hX (Nat.zero_le 1))) := by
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
    have := mono_cyclesι R hX h n
    let φ : ShortComplex.mk _ _ (filteredSpaceCyclesι_comp_filteredSpaceBaseδ R hX n) ⟶
          ShortComplex.mk _ _ (cyclesι_comp_d R hX (n + 1)) :=
      { τ₁ := 𝟙 _
        τ₂ := eqToHom (filteredSpaceChainComplex_X R hX (n + 1)).symm
        τ₃ := cyclesι R hX n
        comm₁₂ := by simp [cyclesι]
        comm₂₃ := by simp [cyclesι, filteredSpaceChainComplexD_eq_filteredSpaceBaseδ_comp] }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso φ.τ₂ :=
      inferInstanceAs (IsIso (eqToHom (filteredSpaceChainComplex_X R hX (n + 1)).symm))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (cyclesι R hX n))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
      (filteredSpaceBaseTriple_exact_outer R hX n)

/-- `Hₙ(X (n + 1), X 0)` is the kernel of the outgoing differential of the step complex. -/
private def cyclesIsKernel (n : ℕ) :
    IsLimit (KernelFork.ofι (cyclesι R hX n) (cyclesι_comp_d R hX n)) := by
  have := mono_cyclesι R hX h n
  exact (cycles_exact R hX h n).fIsKernel

/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 2), X 0)` is an epimorphism: its cokernel embeds in
`Hₙ(X (n + 2), X (n + 1)) = 0`. -/
private lemma epi_filteredSpaceBaseToSucc (n : ℕ) : Epi (filteredSpaceBaseToSucc R hX n) :=
  ((filteredSpaceBaseTriple hX (n + 1)).singularHomology_exact_total R n).epi_f
    ((h (n + 1) n (by lia)).eq_of_tgt _ _)

/-- The kernel lift of the incoming differential through `Hₙ(X (n + 1), X 0)` is the connecting
morphism of the triple `(X (n + 2), X (n + 1), X 0)`. -/
private lemma cycles_lift_eq (n : ℕ) :
    (cyclesIsKernel R hX h n).lift
        (KernelFork.ofι ((filteredSpaceChainComplex R hX).d (n + 1) n)
          ((filteredSpaceChainComplex R hX).d_comp_d (n + 1) n (n - 1))) =
      eqToHom (filteredSpaceChainComplex_X R hX (n + 1)) ≫ filteredSpaceBaseδ R hX n := by
  have := mono_cyclesι R hX h n
  rw [← cancel_mono (cyclesι R hX n), Category.assoc, ← filteredSpaceChainComplex_d_eq]
  exact Fork.IsLimit.lift_ι _

/-- **The homology of the step complex as a left homology datum**: in degree `n` the cycles are
`Hₙ(X (n + 1), X 0)`, and the homology is `Hₙ(X (n + 2), X 0)`, the quotient of the cycles by the
image of the connecting morphism of the triple `(X (n + 2), X (n + 1), X 0)`. -/
private def leftHomologyData (n : ℕ) :
    ((filteredSpaceChainComplex R hX).sc' (n + 1) n (n - 1)).LeftHomologyData where
  K := (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n
  H := (TopPair.ofInclusion (hX (Nat.zero_le (n + 2)))).singularHomology R n
  i := cyclesι R hX n
  wi := cyclesι_comp_d R hX n
  hi := cyclesIsKernel R hX h n
  π := filteredSpaceBaseToSucc R hX n
  wπ := by
    refine (congrArg (· ≫ _) (cycles_lift_eq R hX h n)).trans ?_
    rw [Category.assoc, filteredSpaceBaseδ_comp_filteredSpaceBaseToSucc]
    exact comp_zero
  hπ := have := epi_filteredSpaceBaseToSucc R hX h n
    isCokernelEpiComp
    (filteredSpaceBaseTriple_exact_inner R hX n).gIsCokernel
    (eqToHom (filteredSpaceChainComplex_X R hX (n + 1))) (cycles_lift_eq R hX h n)

/-- **The cycles of the step complex** of a filtration whose steps carry homology in one degree:
in degree `n` they are `Hₙ(X (n + 1), X 0)`. -/
def filteredSpaceChainComplexCyclesIso (n : ℕ) :
    (filteredSpaceChainComplex R hX).cycles n ≅
      (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n :=
  (filteredSpaceChainComplex R hX).cyclesIsoSc' (n + 1) n (n - 1) (by simp) (by cases n <;> simp) ≪≫
    (leftHomologyData R hX h n).cyclesIso

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso`, the inclusion of the cycles into the chain
group `Hₙ(X (n + 1), X n)` is induced by the identity of `X (n + 1)`. -/
@[reassoc (attr := simp)]
lemma filteredSpaceChainComplexCyclesIso_inv_comp_iCycles (n : ℕ) :
    (filteredSpaceChainComplexCyclesIso R hX h n).inv ≫
        (filteredSpaceChainComplex R hX).iCycles n =
      filteredSpaceCyclesι R hX n ≫ eqToHom (filteredSpaceChainComplex_X R hX n).symm :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((filteredSpaceChainComplex R hX).cyclesIsoSc'_inv_iCycles _ _ _ _ _)).trans
      (leftHomologyData R hX h n).cyclesIso_inv_comp_iCycles

/-- **The homology of the step complex** of a filtration `X` of a space by subsets, when the
homology of each step is concentrated in its own degree (`Hₖ(X (n + 1), X n) = 0` for `k ≠ n`): in
degree `n` it is the relative singular homology `Hₙ(X (n + 2), X 0)`. -/
def filteredSpaceChainComplexHomologyIso (n : ℕ) :
    (filteredSpaceChainComplex R hX).homology n ≅
      (TopPair.ofInclusion (hX (Nat.zero_le (n + 2)))).singularHomology R n :=
  (filteredSpaceChainComplex R hX).homologyIsoSc' (n + 1) n (n - 1) (by simp)
    (by cases n <;> simp) ≪≫ (leftHomologyData R hX h n).homologyIso

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso` and
`TauCeti.filteredSpaceChainComplexHomologyIso`, the projection from the cycles to the homology of
the step complex is induced by the inclusion of `X (n + 1)` into `X (n + 2)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_filteredSpaceChainComplexHomologyIso_hom (n : ℕ) :
    (filteredSpaceChainComplex R hX).homologyπ n ≫
        (filteredSpaceChainComplexHomologyIso R hX h n).hom =
      (filteredSpaceChainComplexCyclesIso R hX h n).hom ≫ filteredSpaceBaseToSucc R hX n := by
  have h' := (filteredSpaceChainComplex R hX).π_homologyIsoSc'_hom_assoc (n + 1) n (n - 1) (by simp)
    (by cases n <;> simp) (leftHomologyData R hX h n).homologyIso.hom
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom] at h'
  exact h'.trans (Category.assoc _ _ _).symm

/-- **The homology of the step complex is the homology of any later stage**: if the homology of
each step of a filtration `X` is concentrated in its own degree, the homology of the step complex
in degree `n` is `Hₙ(X m, X 0)` for every `m ≥ n + 2`, through
`TauCeti.filteredSpaceChainComplexHomologyIso` and the map induced by the inclusion of `X (n + 2)`
into `X m`. With `X 0 = ∅` and `X m` the whole space, this is the singular homology of the space.
-/
def filteredSpaceChainComplexHomologyIsoOfLE (n : ℕ) {m : ℕ} (hm : n + 2 ≤ m) :
    (filteredSpaceChainComplex R hX).homology n ≅
      (TopPair.ofInclusion (hX (Nat.zero_le m))).singularHomology R n :=
  have := (TopTriple.ofInclusions (hX (Nat.zero_le (n + 2))) (hX hm)
    ).isIso_singularHomologyMap_innerToTotal_of_isZero R n
      (isZero_singularHomology_filteredSpace_of_lt R hX h hm (by lia))
      (isZero_singularHomology_filteredSpace_of_lt R hX h hm (by lia))
  -- Elaborated before the stated type, whose pairs `TopPair.ofInclusion` hide `this` from
  -- instance search.
  (filteredSpaceChainComplexHomologyIso R hX h n ≪≫ asIso (TopPair.singularHomologyMap
    (TopTriple.innerToTotal.app (TopTriple.ofInclusions (hX (Nat.zero_le (n + 2))) (hX hm))) R n) :)

/-- The isomorphism `TauCeti.filteredSpaceChainComplexHomologyIsoOfLE` is
`TauCeti.filteredSpaceChainComplexHomologyIso` followed by the map
`Hₙ(X (n + 2), X 0) ⟶ Hₙ(X m, X 0)` induced by the inclusion of `X (n + 2)` into `X m`. -/
lemma filteredSpaceChainComplexHomologyIsoOfLE_hom (n : ℕ) {m : ℕ} (hm : n + 2 ≤ m) :
    (filteredSpaceChainComplexHomologyIsoOfLE R hX h n hm).hom =
      (filteredSpaceChainComplexHomologyIso R hX h n).hom ≫ filteredSpaceBaseMap R hX hm n :=
  (rfl)

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso` and
`TauCeti.filteredSpaceChainComplexHomologyIsoOfLE`, the projection from the cycles to the homology
of the step complex is the map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X m, X 0)` induced by the inclusion of
`X (n + 1)` into `X m`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfLE_hom (n : ℕ) {m : ℕ}
    (hm : n + 2 ≤ m) :
    (filteredSpaceChainComplex R hX).homologyπ n ≫
        (filteredSpaceChainComplexHomologyIsoOfLE R hX h n hm).hom =
      (filteredSpaceChainComplexCyclesIso R hX h n).hom ≫
        filteredSpaceBaseMap R hX (by lia : n + 1 ≤ m) n := by
  refine (congrArg (_ ≫ ·) (filteredSpaceChainComplexHomologyIsoOfLE_hom R hX h n hm)).trans <|
    (homologyπ_comp_filteredSpaceChainComplexHomologyIso_hom_assoc R hX h n _).trans <|
      congrArg (_ ≫ ·) (filteredSpaceBaseMap_comp_filteredSpaceBaseMap R hX _ _ n)

end TauCeti

end
