/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Maps from a first-quadrant total complex to a homotopy cofiber

Let `K` be a double complex indexed by `ℕ × ℕ` with homological differentials, and let
`φ : F ⟶ G` be a map of chain complexes. Morphisms `α : K.X 1 ⟶ F` and `β : K.X 0 ⟶ G` from the
first two columns with `K.d 1 0 ≫ β = α ≫ φ` and `K.d 2 1 ≫ α = 0` induce a chain map
`HomologicalComplex₂.totalToHomotopyCofiber` from the total complex of `K` (with Mathlib's signs)
to Mathlib's `HomologicalComplex.homotopyCofiber φ`. On the summand `(K.X 0).X q` it is `β`
followed by the inclusion of `G`, on the summand `(K.X 1).X q` it is `α` followed by the
inclusion of `F` one degree up, and it vanishes on the other columns.

With the differential `d₁ + (-1) ^ p d₂` of the total complex on `(K.X p).X q`, and that of the
homotopy cofiber, `-d_F + φ` on the summand of `F` and `d_G` on that of `G`
(`HomologicalComplex.homotopyCofiber.inlX_d`), no further sign is needed.

The construction follows Tau Ceti's `HomologicalComplex₂.totalAugmentation`, which is the case
of a map to `G` alone, from the column `0`.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  [K.HasTotal (ComplexShape.down ℕ)] {F G : ChainComplex C ℕ} (φ : F ⟶ G)
  (α : K.X 1 ⟶ F) (β : K.X 0 ⟶ G)

/-- The components of `totalToHomotopyCofiber`: `β` on the column `0`, `α` on the column `1`, and
zero on the other columns. -/
private def totalToHomotopyCofiberAux (n p q : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p, q) = n) :
    (K.X p).X q ⟶ (homotopyCofiber φ).X n :=
  match p, h with
  | 0, h => β.f q ≫ homotopyCofiber.inrX φ q ≫ ((homotopyCofiber φ).XIsoOfEq (by simpa using h)).hom
  | 1, h => α.f q ≫ homotopyCofiber.inlX φ q n (by simp at h ⊢; omega)
  | _ + 2, _ => 0

variable (hβ : K.d 1 0 ≫ β = α ≫ φ) (hα : K.d 2 1 ≫ α = 0)

/-- The chain map from the total complex of a first-quadrant double complex `K` to the homotopy
cofiber of `φ : F ⟶ G` induced by `α : K.X 1 ⟶ F` and `β : K.X 0 ⟶ G` with
`K.d 1 0 ≫ β = α ≫ φ` and `K.d 2 1 ≫ α = 0`: it is `β` followed by the inclusion of `G` on the
column `0`, `α` followed by the inclusion of `F` on the column `1`, and zero on the other
columns. -/
def totalToHomotopyCofiber : K.total (ComplexShape.down ℕ) ⟶ homotopyCofiber φ where
  f n := K.totalDesc (totalToHomotopyCofiberAux K φ α β n)
  comm' := by
    rintro _ n rfl
    refine total.hom_ext _ fun p q h ↦ ?_
    rw [ι_totalDesc_assoc, total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc,
      ι_D₂_assoc]
    rcases p with _ | _ | p
    · obtain rfl : q = n + 1 := by simpa using h
      rw [d₁_eq_zero _ _ _ _ _ (by simp), zero_comp, zero_add,
        d₂_eq K _ 0 (ComplexShape.down_mk _ _ rfl) n (by simp)]
      simp [totalToHomotopyCofiberAux]
    · obtain rfl : q = n := by simp at h; omega
      have hβq : (K.d 1 0).f q ≫ β.f q = α.f q ≫ φ.f q := by
        rw [← HomologicalComplex.comp_f, hβ, HomologicalComplex.comp_f]
      rw [d₁_eq K _ (ComplexShape.down_mk _ _ rfl) q q (by simp)]
      rcases q with _ | q
      · rw [d₂_eq_zero _ _ _ _ _ (by simp), zero_comp, add_zero]
        simp [totalToHomotopyCofiberAux, homotopyCofiber.inlX_d' φ 1 0 (by simp) (by simp),
          reassoc_of% hβq]
      · rw [d₂_eq K _ 1 (ComplexShape.down_mk _ _ rfl) (q + 1) (by simp; omega)]
        simp only [totalToHomotopyCofiberAux, Nat.reduceAdd, homotopyCofiber_X, homotopyCofiber_d,
          zero_add, ComplexShape.ε₁_def, one_smul, Category.assoc, ι_totalDesc,
          ComplexShape.ε₂_def, ComplexShape.ε_down_ℕ, pow_one, Units.neg_smul,
          Preadditive.neg_comp, reassoc_of% hβq, XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
        rw [homotopyCofiber.inlX_d φ (q + 1 + 1) (q + 1) q (by simp) (by simp),
          ← HomologicalComplex.Hom.comm_assoc α (q + 1) q]
        rw [Preadditive.comp_add, Preadditive.comp_neg]
        exact add_comm _ _
    · have h' : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (p + 1, q) = n := by
        simp at h ⊢
        omega
      rw [d₁_eq K _ (ComplexShape.down_mk _ _ rfl) q n h']
      have h₂ : K.d₂ (ComplexShape.down ℕ) (p + 2) q n ≫
          K.totalDesc (totalToHomotopyCofiberAux K φ α β n) = 0 := by
        rcases q with _ | q
        · rw [d₂_eq_zero _ _ _ _ _ (by simp), zero_comp]
        · rw [d₂_eq K _ (p + 2) (ComplexShape.down_mk _ _ rfl) n (by simp at h ⊢; omega)]
          simp [totalToHomotopyCofiberAux]
      rw [h₂, add_zero]
      rcases p with _ | p
      · simp [totalToHomotopyCofiberAux, ← HomologicalComplex.comp_f_assoc, hα]
      · simp [totalToHomotopyCofiberAux]

/-- On the summand `(K.X 0).X q`, the map to the homotopy cofiber is `β` followed by the
inclusion of `G`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToHomotopyCofiber_f_zero (q : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫
        (K.totalToHomotopyCofiber φ α β hβ hα).f q =
      β.f q ≫ homotopyCofiber.inrX φ q := by
  simp [totalToHomotopyCofiber, totalToHomotopyCofiberAux]

/-- On the summand `(K.X 1).X q`, the map to the homotopy cofiber is `α` followed by the
inclusion of `F` in degree `q + 1`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToHomotopyCofiber_f_one (q : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) 1 q (q + 1) (add_comm 1 q) ≫
        (K.totalToHomotopyCofiber φ α β hβ hα).f (q + 1) =
      α.f q ≫ homotopyCofiber.inlX φ q (q + 1) rfl := by
  simp [totalToHomotopyCofiber, totalToHomotopyCofiberAux]

/-- The map to the homotopy cofiber vanishes on the columns `p + 2`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToHomotopyCofiber_f_add_two (p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p + 2, q) = n) :
    K.ιTotal (ComplexShape.down ℕ) (p + 2) q n h ≫
        (K.totalToHomotopyCofiber φ α β hβ hα).f n = 0 := by
  simp [totalToHomotopyCofiber, totalToHomotopyCofiberAux]

end HomologicalComplex₂

end
