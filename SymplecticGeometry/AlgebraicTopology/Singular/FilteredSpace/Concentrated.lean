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
(`TauCeti.filtrationChainComplex`) has in degree `n` the relative singular homology
`Hₙ(X (n + 1), X n)` of the `n`th step, and its differential
`Hₙ₊₁(X (n + 2), X (n + 1)) ⟶ Hₙ(X (n + 1), X n)` is the connecting morphism of the triple
`(X (n + 2), X (n + 1), X n)` (`TauCeti.filtrationDifferential`). For the skeleta of a CW complex,
with `X n` the `(n - 1)`-skeleton, it is the cellular chain complex; for the sublevels of a Morse
function whose critical points are ordered by index, it is the Morse–Milnor sublevel complex.

If the homology of every step is concentrated in its own degree, `Hₖ(X (n + 1), X n) = 0` for
`k ≠ n`, then the homology of the step complex in degree `n` is the relative homology
`Hₙ(X (n + 2), X 0)` (`TauCeti.filtrationHomologyIso`), and also `Hₙ(X m, X 0)` for every
`m ≥ n + 2` (`TauCeti.filtrationHomologyIsoOfLE`). In particular, when `X 0 = ∅` and the
filtration reaches all of `Y`, the step complex computes the singular homology of `Y`.

The proof adapts Tau Ceti's `TauCeti.cellularHomologyIso`, with the stages of the filtration in
place of the skeleta and the vanishing hypothesis in place of
`TauCeti.isZero_singularHomology_skeletonPair_of_ne`: the cycles in degree `n` are
`Hₙ(X (n + 1), X 0)` (`TauCeti.filtrationCyclesIso`), and the homology is their quotient by the
image of the connecting morphism of the triple `(X (n + 2), X (n + 1), X 0)`, which the exact
sequence of that triple identifies with `Hₙ(X (n + 2), X 0)`.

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
abbrev filtrationChainGroup (n : ℕ) : A :=
  (TopPair.ofInclusion (hX n.le_succ)).singularHomology R n

/-- The triple `(X (n + 2), X (n + 1), X n)` of three consecutive stages of a filtration. -/
abbrev filtrationTriple (n : ℕ) : TopTriple.{w} :=
  TopTriple.ofInclusions (hX n.le_succ) (hX (n + 1).le_succ)

/-- The triple `(X (n + 1), X n, X 0)`: two consecutive stages of a filtration and its first
stage. -/
abbrev filtrationBaseTriple (n : ℕ) : TopTriple.{w} :=
  TopTriple.ofInclusions (hX (Nat.zero_le n)) (hX n.le_succ)

/-- The connecting morphism `Hₙ₊₁(X (n + 2), X (n + 1)) ⟶ Hₙ(X (n + 1))` of the pair
`(X (n + 2), X (n + 1))`. -/
abbrev filtrationPairδ (n : ℕ) :
    filtrationChainGroup R hX (n + 1) ⟶ (TopCat.toSSet.obj (TopCat.of (X (n + 1)))).homology R n :=
  (TopPair.ofInclusion (hX (n + 1).le_succ)).singularHomologyδ R (n + 1) n

/-- The map `Hₙ(X (n + 1)) ⟶ Hₙ(X (n + 1), X n)` to relative homology. -/
abbrev filtrationPairπ (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (X (n + 1)))).homology R n ⟶ filtrationChainGroup R hX n :=
  (TopPair.ofInclusion (hX n.le_succ)).singularHomologyπ R n

/-- The map `Hₙ₊₁(X (n + 2)) ⟶ Hₙ₊₁(X (n + 2), X (n + 1))` followed by the connecting morphism of
that pair is zero. -/
@[reassoc (attr := simp)]
lemma filtrationPairπ_comp_filtrationPairδ (n : ℕ) :
    filtrationPairπ R hX (n + 1) ≫ filtrationPairδ R hX n = 0 :=
  (TopPair.ofInclusion (hX (n + 1).le_succ)).singularHomologyπ_comp_singularHomologyδ R (n + 1) n

/-- The differential `Hₙ₊₁(X (n + 2), X (n + 1)) ⟶ Hₙ(X (n + 1), X n)` of the step complex of a
filtration: the connecting morphism of the triple `(X (n + 2), X (n + 1), X n)`. -/
def filtrationDifferential (n : ℕ) :
    filtrationChainGroup R hX (n + 1) ⟶ filtrationChainGroup R hX n :=
  filtrationPairδ R hX n ≫ filtrationPairπ R hX n

/-- The differential of the step complex is the connecting morphism of the pair
`(X (n + 2), X (n + 1))` followed by the map `Hₙ(X (n + 1)) ⟶ Hₙ(X (n + 1), X n)`. -/
lemma filtrationDifferential_def (n : ℕ) :
    filtrationDifferential R hX n = filtrationPairδ R hX n ≫ filtrationPairπ R hX n := (rfl)

/-- The differential of the step complex is the connecting morphism of the triple
`(X (n + 2), X (n + 1), X n)` of three consecutive stages. -/
lemma filtrationDifferential_eq_singularHomologyδ (n : ℕ) :
    filtrationDifferential R hX n = (filtrationTriple hX n).singularHomologyδ R (n + 1) n :=
  ((filtrationTriple hX n).singularHomologyδ_eq_comp_singularHomologyπ R (n + 1) n).symm

/-- Two consecutive differentials of the step complex compose to zero: each is the connecting
morphism of a pair followed by the map to relative homology, and the map
`Hₙ₊₁(X (n + 2)) ⟶ Hₙ₊₁(X (n + 2), X (n + 1))` followed by the connecting morphism of that pair is
zero. -/
@[reassoc (attr := simp)]
lemma filtrationDifferential_comp_filtrationDifferential (n : ℕ) :
    filtrationDifferential R hX (n + 1) ≫ filtrationDifferential R hX n = 0 := by
  simp only [filtrationDifferential_def, Category.assoc, filtrationPairπ_comp_filtrationPairδ_assoc,
    zero_comp, comp_zero]

/-- The step complex of a filtration `X` of a space by subsets: in degree `n` the relative singular
homology `Hₙ(X (n + 1), X n)`, with the connecting morphisms of the triples of consecutive stages
as differentials. -/
def filtrationChainComplex : ChainComplex A ℕ :=
  ChainComplex.of (filtrationChainGroup R hX) (filtrationDifferential R hX)
    (filtrationDifferential_comp_filtrationDifferential R hX)

/-- The objects of the step complex are the relative homology groups of the steps. -/
@[simp]
lemma filtrationChainComplex_X (n : ℕ) :
    (filtrationChainComplex R hX).X n = filtrationChainGroup R hX n := (rfl)

/-- The differentials of the step complex are the connecting morphisms of the triples of
consecutive stages, transported across `TauCeti.filtrationChainComplex_X`. -/
@[simp]
lemma filtrationChainComplex_d (n : ℕ) :
    (filtrationChainComplex R hX).d (n + 1) n =
      eqToHom (filtrationChainComplex_X R hX (n + 1)) ≫ filtrationDifferential R hX n ≫
        eqToHom (filtrationChainComplex_X R hX n).symm := by
  -- The object equations hold by definition, so both transports are identities; the body of
  -- `filtrationChainComplex` is not exposed, so reducing its differential needs an `unfold`.
  have h : ∀ m : ℕ, filtrationChainComplex_X R hX m = rfl := fun _ ↦ Subsingleton.elim _ _
  rw [h (n + 1), h n]
  unfold filtrationChainComplex
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ChainComplex.of_d _ _ n

/-- The connecting morphism `Hₙ₊₁(X (n + 2), X (n + 1)) ⟶ Hₙ(X (n + 1), X 0)` of the triple
`(X (n + 2), X (n + 1), X 0)`. -/
abbrev filtrationBaseδ (n : ℕ) :
    filtrationChainGroup R hX (n + 1) ⟶
      (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n :=
  (filtrationBaseTriple hX (n + 1)).singularHomologyδ R (n + 1) n

/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)` induced by the identity of `X (n + 1)`. -/
abbrev filtrationCyclesι (n : ℕ) :
    (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n ⟶
      filtrationChainGroup R hX n :=
  TopPair.singularHomologyMap (TopTriple.totalToOuter.app (filtrationBaseTriple hX n)) R n

/-- The map `Hₙ(X i, X 0) ⟶ Hₙ(X j, X 0)` induced by the inclusion of `X i` into `X j`, for
`i ≤ j`. -/
abbrev filtrationBaseMap {i j : ℕ} (hij : i ≤ j) (n : ℕ) :
    (TopPair.ofInclusion (hX (Nat.zero_le i))).singularHomology R n ⟶
      (TopPair.ofInclusion (hX (Nat.zero_le j))).singularHomology R n :=
  TopPair.singularHomologyMap
    (TopTriple.innerToTotal.app (TopTriple.ofInclusions (hX (Nat.zero_le i)) (hX hij))) R n

/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 2), X 0)` induced by the inclusion of `X (n + 1)`. -/
abbrev filtrationBaseToSucc (n : ℕ) :
    (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n ⟶
      (TopPair.ofInclusion (hX (Nat.zero_le (n + 2)))).singularHomology R n :=
  filtrationBaseMap R hX (n + 1).le_succ n

/-- The maps induced by the inclusions `X i ⊆ X j ⊆ X k` compose to the one induced by
`X i ⊆ X k`. -/
@[reassoc (attr := simp)]
lemma filtrationBaseMap_comp_filtrationBaseMap {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (n : ℕ) :
    filtrationBaseMap R hX hij n ≫ filtrationBaseMap R hX hjk n =
      filtrationBaseMap R hX (hij.trans hjk) n :=
  (TopPair.singularHomologyMap_comp ..).symm.trans <|
    -- Both composites of pair maps are inclusions, so they agree pointwise.
    congrArg (TopPair.singularHomologyMap · R n) (by ext : 2 <;> rfl)

/-- The differential of the step complex is the connecting morphism of the triple
`(X (n + 2), X (n + 1), X 0)` followed by the map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)`. -/
lemma filtrationDifferential_eq_filtrationBaseδ_comp (n : ℕ) :
    filtrationDifferential R hX n = filtrationBaseδ R hX n ≫ filtrationCyclesι R hX n :=
  (filtrationDifferential_eq_singularHomologyδ R hX n).trans
    (TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter R (hX (Nat.zero_le n))
      (hX n.le_succ) (hX (n + 1).le_succ) (n + 1) n).symm

/-- The map `Hₙ₊₁(X (n + 2), X 0) ⟶ Hₙ₊₁(X (n + 2), X (n + 1))` followed by the connecting
morphism of the triple `(X (n + 2), X (n + 1), X 0)` is zero. -/
@[reassoc (attr := simp)]
lemma filtrationCyclesι_comp_filtrationBaseδ (n : ℕ) :
    filtrationCyclesι R hX (n + 1) ≫ filtrationBaseδ R hX n = 0 :=
  (filtrationBaseTriple hX (n + 1)).comp_singularHomologyδ R (n + 1) n

/-- The connecting morphism of the triple `(X (n + 2), X (n + 1), X 0)` followed by the map
`Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 2), X 0)` is zero. -/
@[reassoc (attr := simp)]
lemma filtrationBaseδ_comp_filtrationBaseToSucc (n : ℕ) :
    filtrationBaseδ R hX n ≫ filtrationBaseToSucc R hX n = 0 :=
  (filtrationBaseTriple hX (n + 1)).singularHomologyδ_comp R (n + 1) n

/-- Exactness at `Hₙ₊₁(X (n + 2), X (n + 1))` in the long exact sequence of the triple
`(X (n + 2), X (n + 1), X 0)`. -/
lemma filtrationBaseTriple_exact_outer (n : ℕ) :
    (ShortComplex.mk _ _ (filtrationCyclesι_comp_filtrationBaseδ R hX n)).Exact :=
  (filtrationBaseTriple hX (n + 1)).singularHomology_exact_outer R (n + 1) n

/-- Exactness at `Hₙ(X (n + 1), X 0)` in the long exact sequence of the triple
`(X (n + 2), X (n + 1), X 0)`. -/
lemma filtrationBaseTriple_exact_inner (n : ℕ) :
    (ShortComplex.mk _ _ (filtrationBaseδ_comp_filtrationBaseToSucc R hX n)).Exact :=
  (filtrationBaseTriple hX (n + 1)).singularHomology_exact_inner R (n + 1) n

/-- **Vanishing below the stage**: if the homology of every step of a filtration is concentrated
in its own degree, then `Hₖ(X n, X 0) = 0` for `n ≤ k`. -/
theorem isZero_singularHomology_filtration_zero_of_le
    (h : ∀ n k, k ≠ n → IsZero ((TopPair.ofInclusion (hX n.le_succ)).singularHomology R k))
    {n k : ℕ} (hnk : n ≤ k) :
    IsZero ((TopPair.ofInclusion (hX (Nat.zero_le n))).singularHomology R k) := by
  induction n with
  | zero => exact TopPair.isZero_singularHomology_ofInclusion_self R (X 0) k
  | succ n ih =>
    exact (filtrationBaseTriple hX n).isZero_singularHomology_totalPair R k (ih (by lia))
      (h n k (by lia))

/-- **Vanishing above the stage**: if the homology of every step of a filtration is concentrated
in its own degree, then `Hₖ(X m, X n) = 0` for `k < n ≤ m`. -/
theorem isZero_singularHomology_filtration_of_lt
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
theorem mono_filtrationCyclesι (n : ℕ) : Mono (filtrationCyclesι R hX n) :=
  ((filtrationBaseTriple hX n).singularHomology_exact_total R n).mono_g
    ((isZero_singularHomology_filtration_zero_of_le R hX h le_rfl).eq_of_src _ _)

omit h in
/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)`, read in the step complex. -/
private abbrev cyclesι (n : ℕ) :
    (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n ⟶
      (filtrationChainComplex R hX).X n :=
  filtrationCyclesι R hX n ≫ eqToHom (filtrationChainComplex_X R hX n).symm

omit h in
/-- The differential of the step complex out of degree `n + 1` factors through the connecting
morphism of the triple `(X (n + 2), X (n + 1), X 0)`. -/
private lemma filtrationChainComplex_d_eq (n : ℕ) :
    (filtrationChainComplex R hX).d (n + 1) n =
      eqToHom (filtrationChainComplex_X R hX (n + 1)) ≫ filtrationBaseδ R hX n ≫
        cyclesι R hX n := by
  rw [filtrationChainComplex_d, filtrationDifferential_eq_filtrationBaseδ_comp]
  simp only [cyclesι, Category.assoc]

omit h in
/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n)` followed by the outgoing differential is
zero. -/
private lemma cyclesι_comp_d (n : ℕ) :
    cyclesι R hX n ≫ (filtrationChainComplex R hX).d n (n - 1) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp [cyclesι, filtrationDifferential_eq_filtrationBaseδ_comp]

private lemma mono_cyclesι (n : ℕ) : Mono (cyclesι R hX n) := by
  have := mono_filtrationCyclesι R hX h n
  infer_instance

/-- The sequence `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 1), X n) ⟶ Hₙ₋₁(X n, X (n - 1))` is exact. -/
private lemma cycles_exact (n : ℕ) :
    (ShortComplex.mk _ _ (cyclesι_comp_d R hX n)).Exact := by
  cases n with
  | zero =>
    rw [ShortComplex.exact_iff_epi _ ((filtrationChainComplex R hX).shape 0 0 (by simp))]
    -- In degree `0` the map is induced by the identity of the pair `(X 1, X 0)`.
    have e : TopTriple.totalToOuter.app (filtrationBaseTriple hX 0) =
        𝟙 (TopPair.ofInclusion (hX (Nat.zero_le 1))) := by
      ext : 2 <;> rfl
    have e' : filtrationCyclesι R hX 0 = 𝟙 _ := by
      rw [filtrationCyclesι]
      erw [e, TopPair.singularHomologyMap_id]
      rfl
    have : IsIso (filtrationCyclesι R hX 0) := by
      rw [e']
      infer_instance
    exact inferInstanceAs (Epi (_ ≫ _))
  | succ n =>
    have := mono_cyclesι R hX h n
    let φ : ShortComplex.mk _ _ (filtrationCyclesι_comp_filtrationBaseδ R hX n) ⟶
          ShortComplex.mk _ _ (cyclesι_comp_d R hX (n + 1)) :=
      { τ₁ := 𝟙 _
        τ₂ := eqToHom (filtrationChainComplex_X R hX (n + 1)).symm
        τ₃ := cyclesι R hX n
        comm₁₂ := by simp [cyclesι]
        comm₂₃ := by simp [cyclesι, filtrationDifferential_eq_filtrationBaseδ_comp] }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso φ.τ₂ :=
      inferInstanceAs (IsIso (eqToHom (filtrationChainComplex_X R hX (n + 1)).symm))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (cyclesι R hX n))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
      (filtrationBaseTriple_exact_outer R hX n)

/-- `Hₙ(X (n + 1), X 0)` is the kernel of the outgoing differential of the step complex. -/
private def cyclesIsKernel (n : ℕ) :
    IsLimit (KernelFork.ofι (cyclesι R hX n) (cyclesι_comp_d R hX n)) := by
  have := mono_cyclesι R hX h n
  exact (cycles_exact R hX h n).fIsKernel

/-- The map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X (n + 2), X 0)` is an epimorphism: its cokernel embeds in
`Hₙ(X (n + 2), X (n + 1)) = 0`. -/
private lemma epi_filtrationBaseToSucc (n : ℕ) : Epi (filtrationBaseToSucc R hX n) :=
  ((filtrationBaseTriple hX (n + 1)).singularHomology_exact_total R n).epi_f
    ((h (n + 1) n (by lia)).eq_of_tgt _ _)

/-- The kernel lift of the incoming differential through `Hₙ(X (n + 1), X 0)` is the connecting
morphism of the triple `(X (n + 2), X (n + 1), X 0)`. -/
private lemma cycles_lift_eq (n : ℕ) :
    (cyclesIsKernel R hX h n).lift
        (KernelFork.ofι ((filtrationChainComplex R hX).d (n + 1) n)
          ((filtrationChainComplex R hX).d_comp_d (n + 1) n (n - 1))) =
      eqToHom (filtrationChainComplex_X R hX (n + 1)) ≫ filtrationBaseδ R hX n := by
  have := mono_cyclesι R hX h n
  rw [← cancel_mono (cyclesι R hX n), Category.assoc, ← filtrationChainComplex_d_eq]
  exact Fork.IsLimit.lift_ι _

/-- **The homology of the step complex as a left homology datum**: in degree `n` the cycles are
`Hₙ(X (n + 1), X 0)`, and the homology is `Hₙ(X (n + 2), X 0)`, the quotient of the cycles by the
image of the connecting morphism of the triple `(X (n + 2), X (n + 1), X 0)`. -/
private def leftHomologyData (n : ℕ) :
    ((filtrationChainComplex R hX).sc' (n + 1) n (n - 1)).LeftHomologyData where
  K := (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n
  H := (TopPair.ofInclusion (hX (Nat.zero_le (n + 2)))).singularHomology R n
  i := cyclesι R hX n
  wi := cyclesι_comp_d R hX n
  hi := cyclesIsKernel R hX h n
  π := filtrationBaseToSucc R hX n
  wπ := by
    refine (congrArg (· ≫ _) (cycles_lift_eq R hX h n)).trans ?_
    rw [Category.assoc, filtrationBaseδ_comp_filtrationBaseToSucc]
    exact comp_zero
  hπ := have := epi_filtrationBaseToSucc R hX h n
    isCokernelEpiComp
    (filtrationBaseTriple_exact_inner R hX n).gIsCokernel
    (eqToHom (filtrationChainComplex_X R hX (n + 1))) (cycles_lift_eq R hX h n)

/-- **The cycles of the step complex** of a filtration whose steps carry homology in one degree:
in degree `n` they are `Hₙ(X (n + 1), X 0)`. -/
def filtrationCyclesIso (n : ℕ) :
    (filtrationChainComplex R hX).cycles n ≅
      (TopPair.ofInclusion (hX (Nat.zero_le (n + 1)))).singularHomology R n :=
  (filtrationChainComplex R hX).cyclesIsoSc' (n + 1) n (n - 1) (by simp) (by cases n <;> simp) ≪≫
    (leftHomologyData R hX h n).cyclesIso

/-- Under `TauCeti.filtrationCyclesIso`, the inclusion of the cycles into the chain group
`Hₙ(X (n + 1), X n)` is induced by the identity of `X (n + 1)`. -/
@[reassoc (attr := simp)]
lemma filtrationCyclesIso_inv_comp_iCycles (n : ℕ) :
    (filtrationCyclesIso R hX h n).inv ≫ (filtrationChainComplex R hX).iCycles n =
      filtrationCyclesι R hX n ≫ eqToHom (filtrationChainComplex_X R hX n).symm :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((filtrationChainComplex R hX).cyclesIsoSc'_inv_iCycles _ _ _ _ _)).trans
      (leftHomologyData R hX h n).cyclesIso_inv_comp_iCycles

/-- **The homology of the step complex** of a filtration `X` of a space by subsets, when the
homology of each step is concentrated in its own degree (`Hₖ(X (n + 1), X n) = 0` for `k ≠ n`): in
degree `n` it is the relative singular homology `Hₙ(X (n + 2), X 0)`. -/
def filtrationHomologyIso (n : ℕ) :
    (filtrationChainComplex R hX).homology n ≅
      (TopPair.ofInclusion (hX (Nat.zero_le (n + 2)))).singularHomology R n :=
  (filtrationChainComplex R hX).homologyIsoSc' (n + 1) n (n - 1) (by simp)
    (by cases n <;> simp) ≪≫ (leftHomologyData R hX h n).homologyIso

/-- Under `TauCeti.filtrationCyclesIso` and `TauCeti.filtrationHomologyIso`, the projection from
the cycles to the homology of the step complex is induced by the inclusion of `X (n + 1)` into
`X (n + 2)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_filtrationHomologyIso_hom (n : ℕ) :
    (filtrationChainComplex R hX).homologyπ n ≫ (filtrationHomologyIso R hX h n).hom =
      (filtrationCyclesIso R hX h n).hom ≫ filtrationBaseToSucc R hX n := by
  have h' := (filtrationChainComplex R hX).π_homologyIsoSc'_hom_assoc (n + 1) n (n - 1) (by simp)
    (by cases n <;> simp) (leftHomologyData R hX h n).homologyIso.hom
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom] at h'
  exact h'.trans (Category.assoc _ _ _).symm

/-- **The homology of the step complex is the homology of any later stage**: if the homology of
each step of a filtration `X` is concentrated in its own degree, the homology of the step complex
in degree `n` is `Hₙ(X m, X 0)` for every `m ≥ n + 2`, through `TauCeti.filtrationHomologyIso`
and the map induced by the inclusion of `X (n + 2)` into `X m`. With `X 0 = ∅` and `X m` the whole
space, this is the singular homology of the space. -/
def filtrationHomologyIsoOfLE (n : ℕ) {m : ℕ} (hm : n + 2 ≤ m) :
    (filtrationChainComplex R hX).homology n ≅
      (TopPair.ofInclusion (hX (Nat.zero_le m))).singularHomology R n :=
  have := (TopTriple.ofInclusions (hX (Nat.zero_le (n + 2))) (hX hm)
    ).isIso_singularHomologyMap_innerToTotal_of_isZero R n
      (isZero_singularHomology_filtration_of_lt R hX h hm (by lia))
      (isZero_singularHomology_filtration_of_lt R hX h hm (by lia))
  -- Elaborated before the stated type, whose pairs `TopPair.ofInclusion` hide `this` from
  -- instance search.
  (filtrationHomologyIso R hX h n ≪≫ asIso (TopPair.singularHomologyMap
    (TopTriple.innerToTotal.app (TopTriple.ofInclusions (hX (Nat.zero_le (n + 2))) (hX hm))) R n) :)

/-- The isomorphism `TauCeti.filtrationHomologyIsoOfLE` is `TauCeti.filtrationHomologyIso`
followed by the map `Hₙ(X (n + 2), X 0) ⟶ Hₙ(X m, X 0)` induced by the inclusion of `X (n + 2)`
into `X m`. -/
lemma filtrationHomologyIsoOfLE_hom (n : ℕ) {m : ℕ} (hm : n + 2 ≤ m) :
    (filtrationHomologyIsoOfLE R hX h n hm).hom =
      (filtrationHomologyIso R hX h n).hom ≫ filtrationBaseMap R hX hm n :=
  (rfl)

/-- Under `TauCeti.filtrationCyclesIso` and `TauCeti.filtrationHomologyIsoOfLE`, the projection
from the cycles to the homology of the step complex is the map `Hₙ(X (n + 1), X 0) ⟶ Hₙ(X m, X 0)`
induced by the inclusion of `X (n + 1)` into `X m`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_filtrationHomologyIsoOfLE_hom (n : ℕ) {m : ℕ} (hm : n + 2 ≤ m) :
    (filtrationChainComplex R hX).homologyπ n ≫ (filtrationHomologyIsoOfLE R hX h n hm).hom =
      (filtrationCyclesIso R hX h n).hom ≫ filtrationBaseMap R hX (by lia : n + 1 ≤ m) n := by
  refine (congrArg (_ ≫ ·) (filtrationHomologyIsoOfLE_hom R hX h n hm)).trans <|
    (homologyπ_comp_filtrationHomologyIso_hom_assoc R hX h n _).trans <|
      congrArg (_ ≫ ·) (filtrationBaseMap_comp_filtrationBaseMap R hX _ _ n)

end TauCeti

end
