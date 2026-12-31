/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative

/-!
# The sum map of the Mayer–Vietoris sequence of two pairs

Let `(A, C)` and `(B, D)` be pairs of subsets of a space `X`, with `A` and `B` open in `A ∪ B`
and `C` and `D` open in `C ∪ D`. Tau Ceti's Mayer–Vietoris sequence of these two pairs
(`TopCat.pairMayerVietoris_exact₁`, `₂`, `₃`) has the sum map
`TopCat.pairMayerVietorisFromBiprod : Hₙ(A, C) ⊞ Hₙ(B, D) ⟶ Hₙ(A ∪ B, C ∪ D)` induced by the
inclusions of pairs. This file reads off from exactness when this map is onto, and when it is an
isomorphism:

* `TopCat.epi_pairMayerVietorisFromBiprod`: if `Hₙ₋₁(A ∩ B, C ∩ D)` vanishes (no condition for
  `n = 0`, which is Tau Ceti's `TopCat.epi_pairMayerVietorisFromBiprod_zero`), the sum map is an
  epimorphism;
* `TopCat.isIso_pairMayerVietorisFromBiprod`: if moreover `Hₙ(A ∩ B, C ∩ D)` vanishes, it is an
  isomorphism.

For open sets `U` and `U'` of `X` and any subset `Z`, the pairs `(U, U ∩ Z)` and `(U', U' ∩ Z)`
satisfy the openness hypotheses (`IsOpen.preimage_val_inter_of_subset`), which gives
`TopCat.epi_pairMayerVietorisFromBiprod_of_isOpen` and
`TopCat.isIso_pairMayerVietorisFromBiprod_of_isOpen`.

The proof of the first statement follows that of Tau Ceti's
`epi_singularHomology_thomPairOver_union` (`Topology/VectorBundle/MayerVietoris/Basic.lean`), which
does the same for the Thom pairs of a vector bundle over two open sets of the base.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, the relative
  Mayer–Vietoris sequence.
-/

public section

open CategoryTheory Limits

/-- For a set `T ⊆ Z` and an open set `U` of a topological space, the trace of `U ∩ Z` on `T` is
open in `T`: it is the trace of `U`. -/
lemma IsOpen.preimage_val_inter_of_subset {α : Type*} [TopologicalSpace α] {U Z T : Set α}
    (hU : IsOpen U) (hT : T ⊆ Z) : IsOpen ((↑) ⁻¹' (U ∩ Z) : Set ↥T) := by
  rw [Set.preimage_inter, Set.preimage_val_eq_univ_of_subset hT, Set.inter_univ]
  exact hU.preimage_val

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}}

section Pair

variable {A B C D : Set X} (hCA : C ⊆ A) (hDB : D ⊆ B)
  (hA : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B))) (hB : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)))
  (hC : IsOpen ((↑) ⁻¹' C : Set ↥(C ∪ D))) (hD : IsOpen ((↑) ⁻¹' D : Set ↥(C ∪ D)))

include hA hB hC hD

/-- If `Hₙ₋₁(A ∩ B, C ∩ D)` vanishes, or `n = 0`, the sum map
`Hₙ(A, C) ⊞ Hₙ(B, D) ⟶ Hₙ(A ∪ B, C ∪ D)` of the Mayer–Vietoris sequence of the pairs `(A, C)` and
`(B, D)` is an epimorphism: every class of `(A ∪ B, C ∪ D)` is the sum of the images of a class of
`(A, C)` and a class of `(B, D)`. -/
theorem epi_pairMayerVietorisFromBiprod {n : ℕ}
    (h : ∀ m, m + 1 = n →
      IsZero ((TopPair.ofInclusion (Set.inter_subset_inter hCA hDB)).singularHomology R m)) :
    Epi (pairMayerVietorisFromBiprod R hCA hDB n) := by
  cases n with
  | zero => exact epi_pairMayerVietorisFromBiprod_zero R hCA hDB hA hB hC hD
  | succ m =>
    exact (pairMayerVietoris_exact₃ R hCA hDB hA hB hC hD (m + 1) m).epi_f
      ((h m rfl).eq_of_tgt _ _)

/-- If `Hₙ(A ∩ B, C ∩ D)` vanishes, and so does `Hₙ₋₁(A ∩ B, C ∩ D)` when `n` is positive, the sum
map `Hₙ(A, C) ⊞ Hₙ(B, D) ⟶ Hₙ(A ∪ B, C ∪ D)` of the Mayer–Vietoris sequence of the pairs `(A, C)`
and `(B, D)` is an isomorphism. -/
theorem isIso_pairMayerVietorisFromBiprod {n : ℕ}
    (hn : IsZero ((TopPair.ofInclusion (Set.inter_subset_inter hCA hDB)).singularHomology R n))
    (h : ∀ m, m + 1 = n →
      IsZero ((TopPair.ofInclusion (Set.inter_subset_inter hCA hDB)).singularHomology R m)) :
    IsIso (pairMayerVietorisFromBiprod R hCA hDB n) := by
  have := epi_pairMayerVietorisFromBiprod R hCA hDB hA hB hC hD h
  have := (pairMayerVietoris_exact₂ R hCA hDB hA hB hC hD n).mono_g (hn.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

end Pair

section Open

variable {U U' : Set X} (Z : Set X) (hU : IsOpen U) (hU' : IsOpen U')

include hU hU'

/-- For open sets `U` and `U'` of `X` and a subset `Z`, if `Hₙ₋₁(U ∩ U', U ∩ U' ∩ Z)` vanishes, or
`n = 0`, the sum map `Hₙ(U, U ∩ Z) ⊞ Hₙ(U', U' ∩ Z) ⟶ Hₙ(U ∪ U', (U ∩ Z) ∪ (U' ∩ Z))` of the
Mayer–Vietoris sequence of the two pairs is an epimorphism. -/
theorem epi_pairMayerVietorisFromBiprod_of_isOpen {n : ℕ}
    (h : ∀ m, m + 1 = n → IsZero ((TopPair.ofInclusion (Set.inter_subset_inter
      (Set.inter_subset_left : U ∩ Z ⊆ U) (Set.inter_subset_left : U' ∩ Z ⊆ U'))).singularHomology
        R m)) :
    Epi (pairMayerVietorisFromBiprod R (Set.inter_subset_left : U ∩ Z ⊆ U)
      (Set.inter_subset_left : U' ∩ Z ⊆ U') n) :=
  epi_pairMayerVietorisFromBiprod R _ _ hU.preimage_val hU'.preimage_val
    (hU.preimage_val_inter_of_subset (Set.union_subset Set.inter_subset_right
      Set.inter_subset_right))
    (hU'.preimage_val_inter_of_subset (Set.union_subset Set.inter_subset_right
      Set.inter_subset_right)) h

/-- For open sets `U` and `U'` of `X` and a subset `Z`, if `Hₙ(U ∩ U', U ∩ U' ∩ Z)` vanishes, and so
does `Hₙ₋₁(U ∩ U', U ∩ U' ∩ Z)` when `n` is positive, the sum map
`Hₙ(U, U ∩ Z) ⊞ Hₙ(U', U' ∩ Z) ⟶ Hₙ(U ∪ U', (U ∩ Z) ∪ (U' ∩ Z))` of the Mayer–Vietoris sequence of
the two pairs is an isomorphism. -/
theorem isIso_pairMayerVietorisFromBiprod_of_isOpen {n : ℕ}
    (hn : IsZero ((TopPair.ofInclusion (Set.inter_subset_inter
      (Set.inter_subset_left : U ∩ Z ⊆ U) (Set.inter_subset_left : U' ∩ Z ⊆ U'))).singularHomology
        R n))
    (h : ∀ m, m + 1 = n → IsZero ((TopPair.ofInclusion (Set.inter_subset_inter
      (Set.inter_subset_left : U ∩ Z ⊆ U) (Set.inter_subset_left : U' ∩ Z ⊆ U'))).singularHomology
        R m)) :
    IsIso (pairMayerVietorisFromBiprod R (Set.inter_subset_left : U ∩ Z ⊆ U)
      (Set.inter_subset_left : U' ∩ Z ⊆ U') n) :=
  isIso_pairMayerVietorisFromBiprod R _ _ hU.preimage_val hU'.preimage_val
    (hU.preimage_val_inter_of_subset (Set.union_subset Set.inter_subset_right
      Set.inter_subset_right))
    (hU'.preimage_val_inter_of_subset (Set.union_subset Set.inter_subset_right
      Set.inter_subset_right)) hn h

end Open

end TopCat

end
