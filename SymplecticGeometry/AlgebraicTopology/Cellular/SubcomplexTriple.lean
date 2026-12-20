/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cellular.RelativeSubcomplex
public import TauCeti.AlgebraicTopology.Cellular.Comparison
import SymplecticGeometry.AlgebraicTopology.Singular.Triple
import SymplecticGeometry.Topology.ContinuousMap.Basic
import TauCeti.AlgebraicTopology.Cellular.Naturality

/-!
# The cellular–singular comparison and the connecting morphism of a subcomplex

Let `(C, D)` be a relative CW complex and `E` a subcomplex of it. The cellular chain complexes of
`(E, D)`, `(C, D)` and `(C, E)` form a short exact sequence
(`Topology.RelCWComplex.Subcomplex.shortExact_cellularChainComplexShortComplex`), whose connecting
morphism goes from `Hₙ₊₁` of the cellular chains of `(C, E)` to `Hₙ` of those of `(E, D)`. This
file shows that Tau Ceti's comparison `TauCeti.cellularSingularHomologyIso` of cellular with
singular homology carries it to the connecting morphism `Hₙ₊₁(C, E) ⟶ Hₙ(E, D)` of the triple
`(C, E, D)` (`TauCeti.TopTriple.singularHomologyδ`): the cellular–singular comparison is
compatible with the long exact sequences of the triple.

The proof checks the equality on cellular cycles, where the comparison is the map induced by the
inclusion of a skeleton (`TauCeti.homologyπ_comp_cellularSingularHomologyIso_hom`). Write `Xᵏ` for
the skeleta of `C` relative to `D` and `Xᵏ_E = E ∪ Xᵏ` for those relative to `E`. A cellular
cycle of `(C, E)` in degree `n + 1` is a class of `Hₙ₊₁(Xⁿ⁺¹_E, E)`; it lifts to a cellular chain
`w` of `(C, D)`, whose boundary comes from a cellular cycle of `(E, D)`. Since
`Hₙ₊₁(Xⁿ_E, E) = 0`, it suffices to compare both sides in `Hₙ(Xⁿ_E, D)`, and there both become
the image of the connecting morphism of the triple `(Xⁿ⁺¹, Xⁿ, D)` applied to `w`, by the
naturality of the connecting morphisms of triples along inclusions
(`TauCeti.TopTriple.singularHomologyδ_ofInclusions_naturality`), the formula of the cellular
differential as such a connecting morphism
(`TauCeti.cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap`), and the
injectivity of `Hₙ(Xⁿ, D) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹)`
(`TauCeti.mono_singularHomologyMap_skeletonBasePairToSkeletonPair`). The connecting morphism
of the cellular sequence is computed on cycles by Mathlib's
`HomologicalComplex.HomologySequence.δ_eq`.

## Main results

* `Topology.RelCWComplex.Subcomplex.cellularSingularHomologyIso_hom_comp_singularHomologyδ`:
  the connecting morphism of the short exact sequence of cellular chain complexes of a subcomplex,
  followed by the cellular–singular comparison of `(E, D)`, is the comparison of `(C, E)`
  followed by the connecting morphism of the triple `(C, E, D)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, Lemma 2.34 and
  Theorem 2.35: the cellular boundary as a connecting morphism, and cellular homology as singular
  homology through the skeleta.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.TopTriple TopPair

universe w v u

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  (E : Subcomplex C) {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  [∀ n, HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
  [∀ n, HasExactColimitsOfShape (Discrete (cell C n)) A]
  [∀ n, HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A]

/-- The main step of `cellularSingularHomologyIso_hom_comp_singularHomologyδ`, with the subsets
`D` and `E` written as the bottom skeleta of the two CW structures, and with the identifications
of these pairs given by inclusions of pairs. -/
private theorem cellularSingularHomologyIso_hom_comp_singularHomologyδ_aux (n : ℕ)
    [IsIso ((skeletonBasePair (E : Set X) (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex (E : Set X) (n + 1)) R n)]
    [IsIso ((@skeletonBasePair X _ _ E C E.relCWComplex (n + 1 + 1)).singularHomologyMap
      (@skeletonBasePairToComplex X _ _ E C E.relCWComplex (n + 1 + 1)) R (n + 1))]
    (h₁ : (skeletonLT (E : Set X) ((0 : ℕ) : ℕ∞) : Set X) ⊆
      (@skeletonLT X _ _ C E E.relCWComplex ((0 : ℕ) : ℕ∞)))
    (hEX : (E : Set X) ⊆ (@skeletonLT X _ _ C E E.relCWComplex ((0 : ℕ) : ℕ∞)))
    (h₂ : (@skeletonLT X _ _ C E E.relCWComplex ((0 : ℕ) : ℕ∞) : Set X) ⊆ C)
    (hE00 : (skeletonLT (E : Set X) 0 : Set X) ⊆ skeletonLT (E : Set X) ((0 : ℕ) : ℕ∞))
    (hX00 : (@skeletonLT X _ _ C E E.relCWComplex 0 : Set X) ⊆
      (@skeletonLT X _ _ C E E.relCWComplex ((0 : ℕ) : ℕ∞)))
    (hXC : (@skeletonLT X _ _ C E E.relCWComplex 0 : Set X) ⊆ C) :
    (E.shortExact_cellularChainComplexShortComplex R).δ (n + 1) n rfl ≫
        (cellularSingularHomologyIso (E : Set X) R n).hom ≫
          TopPair.singularHomologyMap
            (ofInclusionInclusion (skeletonLT (E : Set X) 0).subset_complex h₁ hE00 hEX)
            R n =
      (@cellularSingularHomologyIso X _ _ E C E.relCWComplex _ _ _ _ R _
          (n + 1) _).hom ≫
        TopPair.singularHomologyMap (ofInclusionInclusion hXC h₂ hX00 subset_rfl)
          R (n + 1) ≫
        (ofInclusions h₁ h₂).singularHomologyδ R (n + 1) n := by
  have hS := E.shortExact_cellularChainComplexShortComplex R
  set S := E.cellularChainComplexShortComplex R
  have : Epi (S.g.f (n + 1)) := (hS.map_of_exact (HomologicalComplex.eval _ _ (n + 1))).epi_g
  -- It suffices to check the equality on the pullback `P` of the cellular cycles of `(C, E)` along
  -- the surjection from the cellular chains of `(C, D)`.
  apply (cancel_epi (S.X₃.homologyπ (n + 1))).1
  apply (cancel_epi (pullback.snd (S.g.f (n + 1)) (S.X₃.iCycles (n + 1)))).1
  have hSn := hS.map_of_exact (HomologicalComplex.eval _ _ n)
  have := hSn.mono_f
  set p₂ := pullback.fst (S.g.f (n + 1)) (S.X₃.iCycles (n + 1))
  set p₃ := pullback.snd (S.g.f (n + 1)) (S.X₃.iCycles (n + 1))
  have hx₁ : (p₂ ≫ S.X₂.d (n + 1) n) ≫ S.g.f n = 0 := by
    rw [Category.assoc, ← S.g.comm, ← Category.assoc, pullback.condition, Category.assoc,
      HomologicalComplex.iCycles_d, comp_zero]
  set x₁ := hSn.exact.lift (p₂ ≫ S.X₂.d (n + 1) n) hx₁
  have hx₁' : x₁ ≫ S.f.f n = p₂ ≫ S.X₂.d (n + 1) n := hSn.exact.lift_f _ _
  -- The connecting morphism of the cellular sequence on `P`.
  have hδ := hS.δ_eq (n + 1) n rfl (p₃ ≫ S.X₃.iCycles (n + 1)) (by simp) p₂ pullback.condition
    x₁ hx₁' _ rfl
  have hl : S.X₃.liftCycles (p₃ ≫ S.X₃.iCycles (n + 1)) n (by simp) (by simp) = p₃ :=
    (cancel_mono (S.X₃.iCycles _)).1 (by simp)
  rw [hl] at hδ
  rw [reassoc_of% hδ, homologyπ_comp_cellularSingularHomologyIso_hom_assoc,
    homologyπ_comp_cellularSingularHomologyIso_hom_assoc]
  generalize hu : HomologicalComplex.liftCycles S.X₁ (i := n) x₁ _ _ _ = u
  have hux : u ≫ S.X₁.iCycles n = x₁ := by rw [← hu]; simp
  have hR1 : p₂ ≫ S.g.f (n + 1) = p₃ ≫ S.X₃.iCycles (n + 1) := pullback.condition
  clear_value p₂ p₃ x₁
  clear hu hl hδ hx₁
  generalize pullback (S.g.f (n + 1)) (S.X₃.iCycles (n + 1)) = P at p₂ p₃ x₁ u hux hR1 hx₁' ⊢
  -- The two relations between the classes `w`, `h` and `u₁` below, in singular homology.
  rw [(Iso.inv_comp_eq _).1 (@cellularCyclesIso_inv_comp_iCycles X _ _ E C E.relCWComplex _
    _ _ _ R _ (n + 1))] at hR1
  rw [← hux, (Iso.inv_comp_eq _).1 (cellularCyclesIso_inv_comp_iCycles (E : Set X)
    R n)] at hx₁'
  dsimp [S] at hR1 hx₁'
  simp only [cellularChainComplexMap_f, cellularChainComplex_d, Category.assoc] at hR1 hx₁'
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hR1 hx₁'
  simp only [← Category.assoc, cancel_mono] at hR1 hx₁'
  simp only [Category.assoc] at hR1 hx₁'
  rw [← Category.assoc p₂] at hR1 hx₁'
  rw [← Category.assoc p₃] at hR1 ⊢
  rw [← Category.assoc u] at hx₁' ⊢
  generalize p₂ ≫ eqToHom (cellularChainComplex_X C R (n + 1)) = w at hR1 hx₁'
  generalize p₃ ≫ _ = h at hR1 ⊢
  generalize u ≫ _ = u₁ at hx₁' ⊢
  rw [cellularChainGroupMap_def] at hR1 hx₁'
  -- The skeleta of the three structures, and their inclusions.
  have h0D : ((skeletonLT C 0 : Set X)) = D := skeletonLT_zero_eq_base
  have h0ED : ((skeletonLT (E : Set X) 0 : Set X)) = D := skeletonLT_zero_eq_base
  have hEEXD (k : ℕ) : (skeletonLT (E : Set X) k : Set X) ⊆ skeletonLT C k := fun x hx ↦
    E.isCellular_inclusion k (x := ⟨x, (skeletonLT (E : Set X) k).subset_complex hx⟩) hx
  have hXDXE (k : ℕ) : (skeletonLT C k : Set X) ⊆ (@skeletonLT X _ _ C E E.relCWComplex k) :=
    E.skeletonLT_subset_skeletonLT_relCWComplex k
  have hE0 := @skeletonLT_zero_subset_skeletonLT X _ _ E C E.relCWComplex (n + 1)
  have hD0 := skeletonLT_zero_subset_skeletonLT C (n + 1)
  have hXD12 := skeletonLT_subset_skeletonLT_succ C (n + 1)
  have hE0' := @skeletonLT_zero_subset_skeletonLT X _ _ E C E.relCWComplex (n + 1 + 1)
  have hXE12 := @skeletonLT_subset_skeletonLT_succ X _ _ E C E.relCWComplex (n + 1)
  have hXE2C := @Subcomplex.subset_complex X _ C E E.relCWComplex
    (@skeletonLT X _ _ C E E.relCWComplex ((n + 1 + 1 : ℕ) : ℕ∞))
  have hXD0EE0 :
      (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) ⊆ skeletonLT (E : Set X) ((0 : ℕ) : ℕ∞) := by
    rw [Nat.cast_zero, h0D, h0ED]
  -- Since `Hₙ₊₁(Xⁿ_E, E) = 0`, the map `Hₙ(E, D) ⟶ Hₙ(Xⁿ_E, D)` is a monomorphism.
  have hm : Mono (TopPair.singularHomologyMap (innerToTotal.app (ofInclusions h₁ hE0))
      R n) :=
    ((ofInclusions h₁ hE0).singularHomology_exact_inner _ (n + 1) n).mono_g
      ((@isZero_singularHomology_skeletonBasePair_of_lt X _ _ E C E.relCWComplex _ _ _ _
        R _ n (n + 1) (Nat.lt_succ_self n)).eq_of_src _ _)
  have hi : innerToTotal.app (ofInclusions h₁ hE0) =
      ofInclusionInclusion (X := TopCat.of X) h₁ (h₁.trans hE0) subset_rfl hE0 :=
    eq_ofInclusionInclusion _ _ _ fun _ ↦ rfl
  have hm' : Mono (TopPair.singularHomologyMap
      (ofInclusionInclusion (X := TopCat.of X) h₁ (h₁.trans hE0) subset_rfl hE0)
      R n) := by
    rwa [hi] at hm
  refine hm'.right_cancellation _ _ ?_
  -- The left-hand side is the image of `u₁` under the inclusion `(Eⁿ, D) ⟶ (Xⁿ_E, D)`, which
  -- factors through `(Xⁿ, D)`.
  have eL : skeletonBasePairToComplex (E : Set X) n ≫
      ofInclusionInclusion (skeletonLT (E : Set X) 0).subset_complex h₁ hE00 hEX ≫
        ofInclusionInclusion h₁ (h₁.trans hE0) subset_rfl hE0 =
      skeletonBasePairMap (E : Set X) C E.isCellular_inclusion n ≫
        ofInclusionInclusion hD0 (h₁.trans hE0) hXD0EE0 (hXDXE (n + 1)) :=
    (eq_ofInclusionInclusion (X := TopCat.of X) subset_rfl
      ((hEEXD (n + 1)).trans (hXDXE (n + 1))) _ fun _ ↦ by
        simp only [ofInclusionInclusion_comp, Hom.fst_comp, skeletonBasePairToComplex_fst,
          SetLike.coe_sort_coe, TopCat.hom_comp, ConcreteCategory.hom_ofHom,
          ContinuousMap.comp_apply, ofInclusionInclusion_fst_apply,
          ContinuousMap.inclusion_apply]).trans
    (eq_ofInclusionInclusion (X := TopCat.of X) subset_rfl
      ((hEEXD (n + 1)).trans (hXDXE (n + 1))) _ fun x ↦ by
        simp only [SetLike.coe_sort_coe, Hom.fst_comp, skeletonBasePairMap_fst, TopCat.hom_comp,
          ContinuousMap.comp_apply, ofInclusionInclusion_fst_apply]
        exact congrArg Subtype.val (skeletonMap_apply _ _ E.isCellular_inclusion _ x)).symm
  -- On the right-hand side, the connecting morphism of `(C, E, D)` restricts to that of
  -- `(Xⁿ⁺¹_E, E, D)`.
  have e1 := singularHomologyδ_ofInclusions_naturality (Y := TopCat.of X) R
    h₁ hE0' h₁ h₂ subset_rfl subset_rfl hXE2C n
  rw [show ofInclusionInclusion hE0' h₂ subset_rfl hXE2C =
      @skeletonBasePairToComplex X _ _ E C E.relCWComplex (n + 1) ≫
        ofInclusionInclusion hXC h₂ hX00 subset_rfl from
      (eq_ofInclusionInclusion (X := TopCat.of X) _ _
        (@skeletonBasePairToComplex X _ _ E C E.relCWComplex (n + 1) ≫
          ofInclusionInclusion hXC h₂ hX00 subset_rfl) fun _ ↦ by
        simp only [Hom.fst_comp, skeletonBasePairToComplex_fst, SetLike.coe_sort_coe,
          TopCat.hom_comp, ConcreteCategory.hom_ofHom, ContinuousMap.comp_apply,
          ofInclusionInclusion_fst_apply, ContinuousMap.inclusion_apply]).symm,
    TopPair.singularHomologyMap_comp] at e1
  simp only [Category.assoc] at e1 ⊢
  rw [← reassoc_of% e1, ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, eL,
    ← TopPair.singularHomologyMap_comp (ofInclusionInclusion h₁ h₁ subset_rfl subset_rfl),
    ofInclusionInclusion_comp,
    TopPair.singularHomologyMap_comp]
  -- Move both sides to `Hₙ(Xⁿ_E, D)` through the triples `(Xⁿ⁺¹_E, Xⁿ_E, D)` and `(Xⁿ⁺¹, Xⁿ, D)`.
  rw [singularHomologyδ_ofInclusions_naturality (Y := TopCat.of X) R
      h₁ hE0' (h₁.trans hE0) hXE12 subset_rfl hE0 subset_rfl n,
    show ofInclusionInclusion hE0' hXE12 hE0 subset_rfl =
      @skeletonBasePairToSkeletonPair X _ _ E C E.relCWComplex (n + 1) from
      (eq_ofInclusionInclusion (X := TopCat.of X) _ _ _ fun _ ↦ by
        simp only [skeletonPair_fst, SetLike.coe_sort_coe, skeletonBasePairToSkeletonPair_fst,
          SetLike.coe_eq_coe]
        exact ConcreteCategory.id_apply _).symm,
    ← Category.assoc h, ← hR1,
    show @skeletonPairMap X X _ _ _ _ D E C _ C E.relCWComplex _ E.isCellular_id_relCWComplex
        (n + 1) = ofInclusionInclusion hXD12 hXE12 (hXDXE (n + 1)) (hXDXE (n + 1 + 1)) from
      eq_ofInclusionInclusion (X := TopCat.of X) _ _ _ fun _ ↦ by
        simp only [skeletonPair_fst, SetLike.coe_sort_coe, skeletonPairMap_fst]
        exact congrArg Subtype.val (@skeletonMap_apply X X _ _ _ _ D E C _ C
          E.relCWComplex _ E.isCellular_id_relCWComplex _ _),
    Category.assoc,
    ← singularHomologyδ_ofInclusions_naturality (Y := TopCat.of X) R
      hD0 hXD12 (h₁.trans hE0) hXE12 hXD0EE0 (hXDXE (n + 1)) (hXDXE (n + 1 + 1)) n,
    ← Category.assoc, ← Category.assoc w]
  congr 1
  -- In `Hₙ(Xⁿ, D)`, both are the connecting morphism of `(Xⁿ⁺¹, Xⁿ, D)` applied to `w`, as one
  -- sees after the monomorphism `Hₙ(Xⁿ, D) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹)`.
  refine (cancel_mono (TopPair.singularHomologyMap (skeletonBasePairToSkeletonPair C n)
    R n)).1 ?_
  rw [Category.assoc, ← TopPair.singularHomologyMap_comp, skeletonBasePairMap_comp_toSkeletonPair,
    TopPair.singularHomologyMap_comp, hx₁', Category.assoc,
    cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap, skeletonBaseTripleδ_def]

/-- **The cellular–singular comparison commutes with the connecting morphism of a subcomplex.**
For a subcomplex `E` of a relative CW complex `(C, D)`, the connecting morphism
`Hₙ₊₁(C(C, E)) ⟶ Hₙ(C(E, D))` of the short exact sequence `0 ⟶ C(E, D) ⟶ C(C, D) ⟶ C(C, E) ⟶ 0`
of cellular chain complexes with coefficients `R` in an abelian category, followed by the comparison
`TauCeti.cellularSingularHomologyIso` of `(E, D)`, is the comparison of `C` relative to `E`
followed by the connecting morphism `Hₙ₊₁(C, E) ⟶ Hₙ(E, D)` of the triple `(C, E, D)`. The
`eqToHom`s identify the pairs `TauCeti.complexBasePair` of the two CW structures, whose subspaces
are the bottom skeleta, with the pairs `(E, D)` and `(C, E)` of the triple. The two `IsIso`
hypotheses are those under which the two comparisons are defined; Tau Ceti provides them for
finite-dimensional complexes and for coefficients with exact sequential colimits. -/
@[reassoc]
theorem cellularSingularHomologyIso_hom_comp_singularHomologyδ (n : ℕ)
    [IsIso ((skeletonBasePair (E : Set X) (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex (E : Set X) (n + 1)) R n)]
    [IsIso ((@skeletonBasePair X _ _ E C E.relCWComplex (n + 1 + 1)).singularHomologyMap
      (@skeletonBasePairToComplex X _ _ E C E.relCWComplex (n + 1 + 1)) R (n + 1))] :
    (E.shortExact_cellularChainComplexShortComplex R).δ (n + 1) n rfl ≫
        (cellularSingularHomologyIso (E : Set X) R n).hom ≫
          eqToHom (congrArg (TopPair.singularHomology · R n)
            (TopPair.ofInclusion_congr (X := TopCat.of X) _ E.base_subset skeletonLT_zero_eq_base
              rfl)) =
      (@cellularSingularHomologyIso X _ _ E C E.relCWComplex _ _ _ _ R _
          (n + 1) _).hom ≫
        eqToHom (congrArg (TopPair.singularHomology · R (n + 1))
          (TopPair.ofInclusion_congr (X := TopCat.of X) _ E.subset_complex
            (@skeletonLT_zero_eq_base X _ C E _ E.relCWComplex) rfl)) ≫
        (ofInclusions (X := TopCat.of X) E.base_subset E.subset_complex).singularHomologyδ
          R (n + 1) n := by
  have hE0 : (@skeletonLT X _ _ C E E.relCWComplex 0 : Set X) = E :=
    @skeletonLT_zero_eq_base X _ C E _ E.relCWComplex
  have hE0' : (@skeletonLT X _ _ C E E.relCWComplex ((0 : ℕ) : ℕ∞) : Set X) = E := by
    rw [Nat.cast_zero]; exact hE0
  have hD0 : (skeletonLT (E : Set X) 0 : Set X) = D := skeletonLT_zero_eq_base
  have hD0' : (skeletonLT (E : Set X) ((0 : ℕ) : ℕ∞) : Set X) = D := by
    rw [Nat.cast_zero]; exact hD0
  have h₁ : (skeletonLT (E : Set X) ((0 : ℕ) : ℕ∞) : Set X) ⊆
      (@skeletonLT X _ _ C E E.relCWComplex ((0 : ℕ) : ℕ∞)) := by
    rw [hD0', hE0']; exact E.base_subset
  have h₂ : (@skeletonLT X _ _ C E E.relCWComplex ((0 : ℕ) : ℕ∞) : Set X) ⊆ C :=
    hE0'.trans_subset E.subset_complex
  have hXC : (@skeletonLT X _ _ C E E.relCWComplex 0 : Set X) ⊆ C :=
    hE0.trans_subset E.subset_complex
  have key := cellularSingularHomologyIso_hom_comp_singularHomologyδ_aux E R n h₁
    hE0'.symm.subset h₂ (hD0.trans hD0'.symm).subset (hE0.trans hE0'.symm).subset hXC
  have eL := TopPair.singularHomologyMap_comp_eqToHom_of_eq (R := R)
    (h₁ := E.base_subset) (h₁' := E.base_subset) hD0 rfl hD0' hE0'
    (ofInclusionInclusion (X := TopCat.of X) (skeletonLT (E : Set X) 0).subset_complex h₁
      (hD0.trans hD0'.symm).subset hE0'.symm.subset)
    (𝟙 (TopPair.ofInclusion (X := TopCat.of X) E.base_subset)) (fun _ ↦ by simp) n
  have eR := TopPair.singularHomologyMap_comp_eqToHom_of_eq (R := R)
    (h₁ := E.subset_complex) (h₁' := E.subset_complex) hE0 rfl hE0' rfl
    (ofInclusionInclusion (X := TopCat.of X) hXC h₂ (hE0.trans hE0'.symm).subset subset_rfl)
    (𝟙 (TopPair.ofInclusion (X := TopCat.of X) E.subset_complex)) (fun _ ↦ by simp) (n + 1)
  rw [TopPair.singularHomologyMap_id, Category.comp_id] at eL eR
  rw [← eL, ← eR, reassoc_of% key, Category.assoc]
  congr 2
  rw [singularHomologyδ_ofInclusions_congr R h₁ h₂ E.base_subset E.subset_complex
    hD0' hE0' rfl n _ rfl, eqToHom_refl, Category.comp_id]

end Topology.RelCWComplex.Subcomplex

end
