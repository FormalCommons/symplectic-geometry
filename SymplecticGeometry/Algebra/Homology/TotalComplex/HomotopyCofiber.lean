/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.TotalComplex

/-!
# First-quadrant total complexes and homotopy cofibers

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

The second part of the file identifies a total complex of this kind with a homotopy cofiber.
Let `K'` be a second such double complex, `e i : K.X (i + 1) ≅ K'.X i` isomorphisms of columns
compatible with the horizontal differentials, `g : K.X 0 ≅ G` an isomorphism with a chain complex,
and `φ` a chain map from the total complex of `K'` to `G` that vanishes on the columns `i + 1` of
`K'` and is `(e 0).inv ≫ K.d 1 0 ≫ g.hom` on its column `0`. Then
`HomologicalComplex₂.totalIsoHomotopyCofiber` is an isomorphism from the total complex of `K` to
the homotopy cofiber of `φ`: it is `g` followed by the inclusion of `G` on the column `0`, and
`(-1) ^ i • e i` followed by the inclusion of the total complex of `K'`, one degree up, on the
column `i + 1`. The sign is needed because moving the column `i + 1` of `K` to the column `i` of
`K'` changes the sign `(-1) ^ p` of the vertical differential, while the homotopy cofiber puts
`-d_F` on the summand of `F`; the column `1` keeps the sign `+1` so that `K.d 1 0` matches `φ`.
The isomorphism is built degreewise, with its inverse given on the summands of the homotopy
cofiber, and assembled by `HomologicalComplex.Hom.isoOfComponents`.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

section Map

variable {C : Type*} [Category* C] [Preadditive C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  [K.HasTotal (ComplexShape.down ℕ)] {F G : ChainComplex C ℕ} (φ : F ⟶ G) [HasHomotopyCofiber φ]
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

end Map

section Iso

variable {C : Type*} [Category* C] [Preadditive C]
  {K K' : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
  [K.HasTotal (ComplexShape.down ℕ)] [K'.HasTotal (ComplexShape.down ℕ)] {G : ChainComplex C ℕ}
  (e : ∀ i, K.X (i + 1) ≅ K'.X i) (g : K.X 0 ≅ G) (φ : K'.total (ComplexShape.down ℕ) ⟶ G)
  [HasHomotopyCofiber φ]

/-- The components of `totalIsoHomotopyCofiber` on the summands of the total complex of `K`. -/
private def totalIsoHomotopyCofiberHomAux (n p q : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p, q) = n) :
    (K.X p).X q ⟶ (homotopyCofiber φ).X n :=
  match p, h with
  | 0, h => g.hom.f q ≫ homotopyCofiber.inrX φ q ≫
      ((homotopyCofiber φ).XIsoOfEq (by simpa using h)).hom
  | i + 1, h => ((-1 : ℤˣ) ^ i) • ((e i).hom.f q ≫
      K'.ιTotal (ComplexShape.down ℕ) i q (i + q) rfl ≫
        homotopyCofiber.inlX φ (i + q) n (by simp at h ⊢; omega))

/-- The components of the inverse of `totalIsoHomotopyCofiber` on the summands of the total
complex of `K'`. -/
private def totalIsoHomotopyCofiberInvAux (m n : ℕ) (hmn : m + 1 = n) (i j : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i, j) = m) :
    (K'.X i).X j ⟶ (K.total (ComplexShape.down ℕ)).X n :=
  ((-1 : ℤˣ) ^ i) • ((e i).inv.f j ≫
    K.ιTotal (ComplexShape.down ℕ) (i + 1) j n (by simp at h ⊢; omega))

/-- The inverse of `totalIsoHomotopyCofiber` in each degree. -/
private def totalIsoHomotopyCofiberInvX :
    (n : ℕ) → (homotopyCofiber φ).X n ⟶ (K.total (ComplexShape.down ℕ)).X n
  | 0 => homotopyCofiber.sndX φ 0 ≫ g.inv.f 0 ≫ K.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl
  | m + 1 => homotopyCofiber.sndX φ (m + 1) ≫ g.inv.f (m + 1) ≫
      K.ιTotal (ComplexShape.down ℕ) 0 (m + 1) (m + 1) (zero_add _) +
    homotopyCofiber.fstX φ (m + 1) m (by simp) ≫
      K'.totalDesc (totalIsoHomotopyCofiberInvAux e m (m + 1) rfl)

/-- The isomorphism `totalIsoHomotopyCofiber` in each degree. -/
private def totalIsoHomotopyCofiberHomX (n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ⟶ (homotopyCofiber φ).X n :=
  K.totalDesc (totalIsoHomotopyCofiberHomAux e g φ n)

private lemma ιTotal_totalIsoHomotopyCofiberHomX_zero (q : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫ totalIsoHomotopyCofiberHomX e g φ q =
      g.hom.f q ≫ homotopyCofiber.inrX φ q := by
  simp [totalIsoHomotopyCofiberHomX, totalIsoHomotopyCofiberHomAux]

private lemma ιTotal_totalIsoHomotopyCofiberHomX_succ (i j m n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i + 1, j) = n)
    (hm : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i, j) = m) (hmn : (ComplexShape.down ℕ).Rel n m) :
    K.ιTotal (ComplexShape.down ℕ) (i + 1) j n h ≫ totalIsoHomotopyCofiberHomX e g φ n =
      ((-1 : ℤˣ) ^ i) • ((e i).hom.f j ≫ K'.ιTotal (ComplexShape.down ℕ) i j m hm ≫
        homotopyCofiber.inlX φ m n hmn) := by
  obtain rfl : i + j = m := hm
  simp [totalIsoHomotopyCofiberHomX, totalIsoHomotopyCofiberHomAux]

private lemma inrX_totalIsoHomotopyCofiberInvX (n : ℕ) :
    homotopyCofiber.inrX φ n ≫ totalIsoHomotopyCofiberInvX e g φ n =
      g.inv.f n ≫ K.ιTotal (ComplexShape.down ℕ) 0 n n (zero_add n) := by
  cases n <;> simp [totalIsoHomotopyCofiberInvX]

private lemma ιTotal_inlX_totalIsoHomotopyCofiberInvX (i j m n : ℕ)
    (hm : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i, j) = m) (hmn : (ComplexShape.down ℕ).Rel n m)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i + 1, j) = n) :
    K'.ιTotal (ComplexShape.down ℕ) i j m hm ≫ homotopyCofiber.inlX φ m n hmn ≫
        totalIsoHomotopyCofiberInvX e g φ n =
      ((-1 : ℤˣ) ^ i) • ((e i).inv.f j ≫ K.ιTotal (ComplexShape.down ℕ) (i + 1) j n h) := by
  obtain rfl : m + 1 = n := hmn
  simp [totalIsoHomotopyCofiberInvX, totalIsoHomotopyCofiberInvAux]

/-- `totalIsoHomotopyCofiberHomX` and `totalIsoHomotopyCofiberInvX` as an isomorphism. -/
private def totalIsoHomotopyCofiberXIso (n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ≅ (homotopyCofiber φ).X n where
  hom := totalIsoHomotopyCofiberHomX e g φ n
  inv := totalIsoHomotopyCofiberInvX e g φ n
  hom_inv_id := by
    refine total.hom_ext _ fun p q h ↦ ?_
    rcases p with _ | i
    · obtain rfl : q = n := by simpa using h
      simp [reassoc_of% ιTotal_totalIsoHomotopyCofiberHomX_zero, inrX_totalIsoHomotopyCofiberInvX,
        ← HomologicalComplex.comp_f_assoc]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨i + q, by simp at h; omega⟩
      rw [reassoc_of% ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ i q m (m + 1) h
        (by simp at h ⊢; omega) rfl]
      simp [ιTotal_inlX_totalIsoHomotopyCofiberInvX e g φ i q m (m + 1) _ rfl h, smul_smul,
        ← pow_add, ← HomologicalComplex.comp_f_assoc]
  inv_hom_id := by
    rcases n with _ | m
    · refine homotopyCofiber.ext_from_X' φ 0 (by simp) ?_
      simp [reassoc_of% inrX_totalIsoHomotopyCofiberInvX, ιTotal_totalIsoHomotopyCofiberHomX_zero,
        ← HomologicalComplex.comp_f_assoc]
    · refine homotopyCofiber.ext_from_X φ m (m + 1) rfl ?_ ?_
      · refine total.hom_ext _ fun i j h ↦ ?_
        have h' : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
            (ComplexShape.down ℕ) (i + 1, j) = m + 1 := by simp at h ⊢; omega
        simp [reassoc_of% ιTotal_inlX_totalIsoHomotopyCofiberInvX e g φ i j m (m + 1) h rfl h',
          ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ i j m (m + 1) h' h rfl, smul_smul,
          ← pow_add, ← HomologicalComplex.comp_f_assoc]
      · simp [reassoc_of% inrX_totalIsoHomotopyCofiberInvX,
          ιTotal_totalIsoHomotopyCofiberHomX_zero,
        ← HomologicalComplex.comp_f_assoc]

private lemma totalIsoHomotopyCofiberXIso_hom (n : ℕ) :
    (totalIsoHomotopyCofiberXIso e g φ n).hom = totalIsoHomotopyCofiberHomX e g φ n := rfl

private lemma totalIsoHomotopyCofiberXIso_inv (n : ℕ) :
    (totalIsoHomotopyCofiberXIso e g φ n).inv = totalIsoHomotopyCofiberInvX e g φ n := rfl

variable (he : ∀ i, K.d (i + 2) (i + 1) ≫ (e i).hom = (e (i + 1)).hom ≫ K'.d (i + 1) i)
  (hφ₀ : ∀ q, K'.ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫ φ.f q =
    (e 0).inv.f q ≫ (K.d 1 0).f q ≫ g.hom.f q)
  (hφ : ∀ i j n (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) (i + 1, j) = n),
      K'.ιTotal (ComplexShape.down ℕ) (i + 1) j n h ≫ φ.f n = 0)

include he in
omit [K.HasTotal (ComplexShape.down ℕ)] [K'.HasTotal (ComplexShape.down ℕ)] in
private lemma d_f_comp_hom_f (i q : ℕ) :
    (K.d (i + 1 + 1) (i + 1)).f q ≫ (e i).hom.f q =
      (e (i + 1)).hom.f q ≫ (K'.d (i + 1) i).f q := by
  rw [← HomologicalComplex.comp_f, he, HomologicalComplex.comp_f]

include hφ₀ in
omit [K.HasTotal (ComplexShape.down ℕ)] [HasHomotopyCofiber φ] in
private lemma hom_f_ιTotal_zero_φ_f (q : ℕ) :
    (e 0).hom.f q ≫ K'.ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫ φ.f q =
      (K.d 1 0).f q ≫ g.hom.f q := by
  rw [hφ₀, ← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id, HomologicalComplex.id_f,
    Category.id_comp]

/-- `totalIsoHomotopyCofiberHomX` commutes with the differentials on the column `0`. -/
private lemma ιTotal_d_totalIsoHomotopyCofiberHomX_zero (n : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) 0 (n + 1) (n + 1) (zero_add _) ≫
        (K.total (ComplexShape.down ℕ)).d (n + 1) n ≫ totalIsoHomotopyCofiberHomX e g φ n =
      K.ιTotal (ComplexShape.down ℕ) 0 (n + 1) (n + 1) (zero_add _) ≫
        totalIsoHomotopyCofiberHomX e g φ (n + 1) ≫ (homotopyCofiber φ).d (n + 1) n := by
  rw [total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc,
    reassoc_of% ιTotal_totalIsoHomotopyCofiberHomX_zero, d₁_eq_zero _ _ _ _ _ (by simp),
    zero_comp, zero_add, d₂_eq K _ 0 (ComplexShape.down_mk _ _ rfl) n (by simp)]
  simp [ιTotal_totalIsoHomotopyCofiberHomX_zero]

include hφ₀ in
/-- `totalIsoHomotopyCofiberHomX` commutes with the differentials on the column `1`, which goes
to the column `0` of `K'`. -/
private lemma ιTotal_d_totalIsoHomotopyCofiberHomX_one (q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (0 + 1, q) = n + 1) :
    K.ιTotal (ComplexShape.down ℕ) (0 + 1) q (n + 1) h ≫
        (K.total (ComplexShape.down ℕ)).d (n + 1) n ≫ totalIsoHomotopyCofiberHomX e g φ n =
      K.ιTotal (ComplexShape.down ℕ) (0 + 1) q (n + 1) h ≫
        totalIsoHomotopyCofiberHomX e g φ (n + 1) ≫ (homotopyCofiber φ).d (n + 1) n := by
  have hφ₀' := hom_f_ιTotal_zero_φ_f e g φ hφ₀
  rw [total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc]
  rcases q with _ | q
  · obtain rfl : n = 0 := by simp at h; omega
    rw [reassoc_of% ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ 0 0 0 (0 + 1) h rfl rfl,
      d₁_eq K _ (ComplexShape.down_mk (0 + 1) 0 rfl) 0 0 rfl, d₂_eq_zero _ _ _ _ _ (by simp)]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, homotopyCofiber_d]
    rw [homotopyCofiber.inlX_d' φ (0 + 1) 0 rfl (by simp)]
    simp [reassoc_of% hφ₀', ιTotal_totalIsoHomotopyCofiberHomX_zero, add_comm]
  · obtain rfl : n = q + 1 := by simp at h; omega
    rw [reassoc_of% ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ 0 (q + 1) (q + 1) (q + 1 + 1)
        h (by simp) rfl,
      d₁_eq K _ (ComplexShape.down_mk (0 + 1) 0 rfl) (q + 1) (q + 1) (by simp),
      d₂_eq K _ (0 + 1) (ComplexShape.down_mk (q + 1) q rfl) (q + 1) (by simp; omega)]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, homotopyCofiber_d]
    rw [homotopyCofiber.inlX_d φ (q + 1 + 1) (q + 1) q rfl rfl]
    simp only [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.add_comp, total_d,
      ι_D₁_assoc, ι_D₂_assoc]
    rw [d₁_eq_zero _ _ _ _ _ (by simp), d₂_eq K' _ 0 (ComplexShape.down_mk (q + 1) q rfl) q
        (by simp),
      ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ 0 q q (q + 1) _ (by simp) rfl]
    simp [reassoc_of% hφ₀', ιTotal_totalIsoHomotopyCofiberHomX_zero, add_comm]

include he hφ in
/-- `totalIsoHomotopyCofiberHomX` commutes with the differentials on the column `i + 2`, which
goes to the column `i + 1` of `K'`. -/
private lemma ιTotal_d_totalIsoHomotopyCofiberHomX_succ_succ (i q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i + 1 + 1, q) = n + 1) :
    K.ιTotal (ComplexShape.down ℕ) (i + 1 + 1) q (n + 1) h ≫
        (K.total (ComplexShape.down ℕ)).d (n + 1) n ≫ totalIsoHomotopyCofiberHomX e g φ n =
      K.ιTotal (ComplexShape.down ℕ) (i + 1 + 1) q (n + 1) h ≫
        totalIsoHomotopyCofiberHomX e g φ (n + 1) ≫ (homotopyCofiber φ).d (n + 1) n := by
  have he' := d_f_comp_hom_f e he
  rw [total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc]
  rcases q with _ | q
  · obtain rfl : n = i + 1 := by simp at h; omega
    rw [reassoc_of% ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ (i + 1) 0 (i + 1) (i + 1 + 1)
        h (by simp) rfl,
      d₁_eq K _ (ComplexShape.down_mk (i + 1 + 1) (i + 1) rfl) 0 (i + 1) (by simp),
      d₂_eq_zero _ _ _ _ _ (by simp)]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, homotopyCofiber_d]
    rw [homotopyCofiber.inlX_d φ (i + 1 + 1) (i + 1) i rfl rfl]
    simp only [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.add_comp, total_d,
      ι_D₁_assoc, ι_D₂_assoc]
    rw [d₂_eq_zero _ _ _ _ _ (by simp),
      d₁_eq K' _ (ComplexShape.down_mk (i + 1) i rfl) 0 i (by simp),
      ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ i 0 i (i + 1) _ (by simp) rfl]
    simp [reassoc_of% hφ, reassoc_of% he', pow_succ, Units.smul_def]
  · obtain rfl : n = i + q + 2 := by simp at h; omega
    rw [reassoc_of% ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ (i + 1) (q + 1) (i + q + 2)
        (i + q + 2 + 1) h (by simp; omega) rfl,
      d₁_eq K _ (ComplexShape.down_mk (i + 1 + 1) (i + 1) rfl) (q + 1) (i + q + 2)
        (by simp; omega),
      d₂_eq K _ (i + 1 + 1) (ComplexShape.down_mk (q + 1) q rfl) (i + q + 2) (by simp; omega)]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, homotopyCofiber_d]
    rw [homotopyCofiber.inlX_d φ (i + q + 2 + 1) (i + q + 2) (i + q + 1) rfl rfl]
    simp only [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.add_comp, total_d,
      ι_D₁_assoc, ι_D₂_assoc]
    rw [d₁_eq K' _ (ComplexShape.down_mk (i + 1) i rfl) (q + 1) (i + q + 1) (by simp; omega),
      d₂_eq K' _ (i + 1) (ComplexShape.down_mk (q + 1) q rfl) (i + q + 1) (by simp; omega),
      ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ i (q + 1) (i + q + 1) (i + q + 2) _
        (by simp; omega) rfl,
      ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ (i + 1) q (i + q + 1) (i + q + 2) _
        (by simp; omega) rfl]
    simp [reassoc_of% hφ, reassoc_of% he', pow_succ, Units.smul_def, smul_smul]
    abel

/-- Let `K` and `K'` be first-quadrant double complexes, with isomorphisms
`e i : K.X (i + 1) ≅ K'.X i` of columns that commute with the horizontal differentials, an
isomorphism `g : K.X 0 ≅ G`, and a chain map `φ` from the total complex of `K'` to `G` that vanishes
on the columns `i + 1` of `K'` and is `(e 0).inv ≫ K.d 1 0 ≫ g.hom` on its column `0`. Then the
total complex of `K` is isomorphic to the homotopy cofiber of `φ`: the column `0` of `K` goes to
`G` by `g`, and the column `i + 1` goes to the column `i` of `K'`, one degree down in the summand of
the total complex of `K'`, by `(-1) ^ i • e i`. -/
def totalIsoHomotopyCofiber : K.total (ComplexShape.down ℕ) ≅ homotopyCofiber φ :=
  HomologicalComplex.Hom.isoOfComponents (totalIsoHomotopyCofiberXIso e g φ) (by
    rintro _ n rfl
    simp only [totalIsoHomotopyCofiberXIso_hom]
    refine total.hom_ext _ fun p q h ↦ ?_
    rcases p with _ | _ | i
    · obtain rfl : q = n + 1 := by simpa using h
      exact (ιTotal_d_totalIsoHomotopyCofiberHomX_zero e g φ n).symm
    · exact (ιTotal_d_totalIsoHomotopyCofiberHomX_one e g φ hφ₀ q n h).symm
    · exact (ιTotal_d_totalIsoHomotopyCofiberHomX_succ_succ e g φ he hφ i q n h).symm)

/-- On the summand `(K.X 0).X q`, the isomorphism `totalIsoHomotopyCofiber` is `g` followed by
the inclusion of `G`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalIsoHomotopyCofiber_hom_f_zero (q : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫
        (totalIsoHomotopyCofiber e g φ he hφ₀ hφ).hom.f q =
      g.hom.f q ≫ homotopyCofiber.inrX φ q := by
  simp only [totalIsoHomotopyCofiber, Hom.isoOfComponents_hom_f, totalIsoHomotopyCofiberXIso_hom]
  exact ιTotal_totalIsoHomotopyCofiberHomX_zero e g φ q

/-- On the summand `(K.X (i + 1)).X j`, of total degree `n`, the isomorphism
`totalIsoHomotopyCofiber` is `(-1) ^ i • (e i).hom` followed by the inclusion of `(K'.X i).X j`
in the total complex of `K'`, in degree `m = n - 1`, and by the inclusion of that total complex in
the homotopy cofiber. -/
@[reassoc]
lemma ιTotal_totalIsoHomotopyCofiber_hom_f_succ (i j m n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i + 1, j) = n)
    (hm : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i, j) = m) (hmn : (ComplexShape.down ℕ).Rel n m) :
    K.ιTotal (ComplexShape.down ℕ) (i + 1) j n h ≫
        (totalIsoHomotopyCofiber e g φ he hφ₀ hφ).hom.f n =
      ((-1 : ℤˣ) ^ i) • ((e i).hom.f j ≫ K'.ιTotal (ComplexShape.down ℕ) i j m hm ≫
        homotopyCofiber.inlX φ m n hmn) := by
  simp only [totalIsoHomotopyCofiber, Hom.isoOfComponents_hom_f, totalIsoHomotopyCofiberXIso_hom]
  exact ιTotal_totalIsoHomotopyCofiberHomX_succ e g φ i j m n h hm hmn

/-- On the summand `G.X q` of the homotopy cofiber, the inverse of `totalIsoHomotopyCofiber` is
the inverse of `g` followed by the inclusion of the column `0`. -/
@[reassoc (attr := simp)]
lemma inrX_totalIsoHomotopyCofiber_inv_f (q : ℕ) :
    homotopyCofiber.inrX φ q ≫ (totalIsoHomotopyCofiber e g φ he hφ₀ hφ).inv.f q =
      g.inv.f q ≫ K.ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) := by
  simp only [totalIsoHomotopyCofiber, Hom.isoOfComponents_inv_f, totalIsoHomotopyCofiberXIso_inv]
  exact inrX_totalIsoHomotopyCofiberInvX e g φ q

/-- On the summand `(K'.X i).X j` of the total complex of `K'`, of total degree `m`, included in
the homotopy cofiber in degree `n = m + 1`, the inverse of `totalIsoHomotopyCofiber` is
`(-1) ^ i • (e i).inv` followed by the inclusion of `(K.X (i + 1)).X j`. -/
@[reassoc]
lemma ιTotal_inlX_totalIsoHomotopyCofiber_inv_f (i j m n : ℕ)
    (hm : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i, j) = m) (hmn : (ComplexShape.down ℕ).Rel n m)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i + 1, j) = n) :
    K'.ιTotal (ComplexShape.down ℕ) i j m hm ≫ homotopyCofiber.inlX φ m n hmn ≫
        (totalIsoHomotopyCofiber e g φ he hφ₀ hφ).inv.f n =
      ((-1 : ℤˣ) ^ i) • ((e i).inv.f j ≫ K.ιTotal (ComplexShape.down ℕ) (i + 1) j n h) := by
  simp only [totalIsoHomotopyCofiber, Hom.isoOfComponents_inv_f, totalIsoHomotopyCofiberXIso_inv]
  exact ιTotal_inlX_totalIsoHomotopyCofiberInvX e g φ i j m n hm hmn h

end Iso

end HomologicalComplex₂

end
