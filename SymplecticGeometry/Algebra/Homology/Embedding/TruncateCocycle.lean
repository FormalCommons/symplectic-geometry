/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Maps into a truncation as cocycles of degree one

Let `K` and `L` be chain complexes indexed by `ℕ`. A morphism `f : K ⟶ truncate.obj L` into the
truncation `ChainComplex.truncate` of `L` raises the degree by one: its component in degree `n`
maps `K_n` to `L_{n+1}`, and it commutes with the differentials of `K` and of `L`.

Read `K` in the cochain degrees `-1 - •` (`ComplexShape.embeddingUpIntLE (-1)`) and `L` in the
cochain degrees `1 - •` (`ComplexShape.embeddingUpIntLE 1`). Then `K_n` sits in cochain degree
`-(n+1)` and `L_{n+1}` in cochain degree `-n`, so `f` is a cochain of degree `1` between these
extensions once its component in degree `n` is multiplied by `(-1)^(n+1)`
(`ChainComplex.extendTruncateCochain`), a case of the cochain of degree `2 - k` of a family of
maps `K_n ⟶ L_{n+k}` (`ChainComplex.extendCochain`). The sign is the one that Mathlib's
differential `CochainComplex.HomComplex.δ` of cochains of degree `1` asks for: with it, the
cochain is a cocycle as soon as the component of `f` in degree `0` is killed by the differential
`L_1 → L_0`, the one differential of `L` that the truncation forgets
(`ChainComplex.δ_extendTruncateCochain`). The construction is natural in `L`
(`ChainComplex.extendTruncateCochain_comp_ofHom_extendMap`).

The differential `δ` of `extendCochain k φ hkd` is computed componentwise: from `K_{n+1}` it is
`φ (n + 1) ≫ d_L + (-1)^m • (d_K ≫ φ n)` (`ChainComplex.δ_extendCochain_v_succ`), from `K_0`,
in cochain degree `-1`, it is `φ 0 ≫ d_L` (`ChainComplex.δ_extendCochain_v_zero`). The other
components vanish, as do those of any cochain between such extensions: those from the cochain
degrees `p ≥ 0`, where the extension of `K` is zero
(`ChainComplex.cochain_v_extend_embeddingUpIntLE_src`), and those into the cochain degrees
`q > 1`, where the extension of `L` is zero (`ChainComplex.cochain_v_extend_embeddingUpIntLE_tgt`).
So an equation between `δ` of such a cochain and other cochains reduces to one between maps of
`ℕ`-graded objects.
-/

public section

open CategoryTheory Limits CochainComplex.HomComplex ComplexShape

namespace ChainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] {K L L' : ChainComplex C ℕ}

/-- The cochain of degree `d` of a family `φ` of maps `K_n ⟶ L_{n+k}`, where `k + d = 2`, from
`K` read in the cochain degrees `-1 - •` to `L` read in the cochain degrees `1 - •`: from cochain
degree `-(n+1)`, where `K_n` sits, to cochain degree `1 - (n + k)`, where `L_{n+k}` sits, it is
`φ n`, and it vanishes in the cochain degrees `p ≥ 0`, where `K` read this way is zero. -/
noncomputable def extendCochain (k : ℕ) {d : ℤ} (φ : ∀ n, K.X n ⟶ L.X (n + k))
    (hkd : (k : ℤ) + d = 2) :
    Cochain (K.extend (embeddingUpIntLE (-1))) (L.extend (embeddingUpIntLE 1)) d :=
  Cochain.mk fun p q hpq =>
    if hp : p ≤ -1 then
      (K.extendXIso (embeddingUpIntLE (-1)) (i := (-1 - p).toNat)
          (by simp only [embeddingUpIntLE_f]; omega)).hom ≫
        φ (-1 - p).toNat ≫
          (L.extendXIso (embeddingUpIntLE 1) (i := (-1 - p).toNat + k)
            (by simp only [embeddingUpIntLE_f]; omega)).inv
    else 0

/-- The component of `extendCochain k φ hkd` from the cochain degree `p` of `K_n` to the cochain
degree `q` of `L_{n+k}` is `φ n`, read through the identifications of the terms of the
extensions. -/
lemma extendCochain_v (k : ℕ) {d : ℤ} (φ : ∀ n, K.X n ⟶ L.X (n + k)) (hkd : (k : ℤ) + d = 2)
    (n : ℕ) {p q : ℤ} (hp : (embeddingUpIntLE (-1)).f n = p)
    (hq : (embeddingUpIntLE 1).f (n + k) = q) (hpq : p + d = q) :
    (extendCochain k φ hkd).v p q hpq =
      (K.extendXIso _ hp).hom ≫ φ n ≫ (L.extendXIso _ hq).inv := by
  simp only [embeddingUpIntLE_f] at hp
  obtain rfl : (-1 - p).toNat = n := by omega
  have hp' : p ≤ -1 := by omega
  simp only [extendCochain, Cochain.mk_v, hp', ↓reduceDIte]

/-- The components of `extendCochain k φ hkd` from the cochain degrees `p ≥ 0` vanish. -/
lemma extendCochain_v_of_nonneg (k : ℕ) {d : ℤ} (φ : ∀ n, K.X n ⟶ L.X (n + k))
    (hkd : (k : ℤ) + d = 2) {p q : ℤ} (hpq : p + d = q) (hp : 0 ≤ p) :
    (extendCochain k φ hkd).v p q hpq = 0 := by
  have hp' : ¬p ≤ -1 := by omega
  simp only [extendCochain, Cochain.mk_v, hp', ↓reduceDIte]

/-- The component of `δ d m (extendCochain k φ hkd)` from the cochain degree `p` of `K_{n+1}` to
the cochain degree `q` of `L_{n+k}` is `φ (n + 1) ≫ d_L + (-1)^m • (d_K ≫ φ n)`, read through the
identifications of the terms of the extensions, where `d_K : K_{n+1} ⟶ K_n` and
`d_L : L_{n+1+k} ⟶ L_{n+k}` are the differentials. -/
lemma δ_extendCochain_v_succ (k : ℕ) {d m : ℤ} (φ : ∀ n, K.X n ⟶ L.X (n + k))
    (hkd : (k : ℤ) + d = 2) (hdm : d + 1 = m) (n : ℕ) {p q : ℤ}
    (hp : (embeddingUpIntLE (-1)).f (n + 1) = p) (hq : (embeddingUpIntLE 1).f (n + k) = q)
    (hpq : p + m = q) :
    (δ d m (extendCochain k φ hkd)).v p q hpq =
      (K.extendXIso _ hp).hom ≫ (φ (n + 1) ≫ L.d (n + 1 + k) (n + k) +
        m.negOnePow • (K.d (n + 1) n ≫ φ n)) ≫ (L.extendXIso _ hq).inv := by
  have h₁ : (embeddingUpIntLE 1).f (n + 1 + k) = p + d := by
    simp only [embeddingUpIntLE_f] at hp ⊢; omega
  have h₂ : (embeddingUpIntLE (-1)).f n = p + 1 := by
    simp only [embeddingUpIntLE_f] at hp ⊢; omega
  rw [δ_v d m hdm _ p q hpq (p + d) (p + 1) (by omega) rfl,
    extendCochain_v k φ hkd (n + 1) hp h₁, extendCochain_v k φ hkd n h₂ hq,
    HomologicalComplex.extend_d_eq _ _ h₁ hq, HomologicalComplex.extend_d_eq _ _ hp h₂]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc, Iso.inv_hom_id_assoc]

/-- The component of `δ d m (extendCochain k φ hkd)` from the cochain degree `-1` of `K_0` to the
cochain degree `q` of `L_j` is `φ 0` followed by the differential `L_k ⟶ L_j`, read through the
identifications of the terms of the extensions: no differential of `K` leaves `K_0`. -/
lemma δ_extendCochain_v_zero (k : ℕ) {d m : ℤ} (φ : ∀ n, K.X n ⟶ L.X (n + k))
    (hkd : (k : ℤ) + d = 2) (hdm : d + 1 = m) (j : ℕ) {p q : ℤ}
    (hp : (embeddingUpIntLE (-1)).f 0 = p) (hq : (embeddingUpIntLE 1).f j = q)
    (hpq : p + m = q) :
    (δ d m (extendCochain k φ hkd)).v p q hpq =
      (K.extendXIso _ hp).hom ≫ φ 0 ≫ L.d (0 + k) j ≫ (L.extendXIso _ hq).inv := by
  have h₁ : (embeddingUpIntLE 1).f (0 + k) = p + d := by
    simp only [embeddingUpIntLE_f] at hp ⊢; omega
  rw [δ_v d m hdm _ p q hpq (p + d) (p + 1) (by omega) rfl, extendCochain_v k φ hkd 0 hp h₁,
    extendCochain_v_of_nonneg k φ hkd _ (by simp only [embeddingUpIntLE_f] at hp; omega),
    HomologicalComplex.extend_d_eq _ _ h₁ hq, comp_zero, smul_zero, add_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The components of a cochain out of a complex `K` read in the cochain degrees `a - •` vanish
from the cochain degrees `p > a`, where the extension of `K` is zero. -/
lemma cochain_v_extend_embeddingUpIntLE_src {F : CochainComplex C ℤ} {a n : ℤ}
    (γ : Cochain (K.extend (embeddingUpIntLE a)) F n) {p q : ℤ} (hpq : p + n = q) (hp : a < p) :
    γ.v p q hpq = 0 :=
  (CochainComplex.isZero_of_isStrictlyLE _ a p hp).eq_of_src _ _

/-- The components of a cochain into a complex `L` read in the cochain degrees `a - •` vanish
into the cochain degrees `q > a`, where the extension of `L` is zero. -/
lemma cochain_v_extend_embeddingUpIntLE_tgt {E : CochainComplex C ℤ} {a n : ℤ}
    (γ : Cochain E (L.extend (embeddingUpIntLE a)) n) {p q : ℤ} (hpq : p + n = q) (hq : a < q) :
    γ.v p q hpq = 0 :=
  (CochainComplex.isZero_of_isStrictlyLE _ a q hq).eq_of_tgt _ _

/-- The cochain of degree `1` of a morphism `f : K ⟶ truncate.obj L`, from `K` read in the cochain
degrees `-1 - •` to `L` read in the cochain degrees `1 - •`: the cochain `extendCochain` of the
components of `f`, the one in degree `n` multiplied by `(-1)^(n+1)`. So from cochain degree
`-(n+1)`, where `K_n` sits, to cochain degree `-n`, where `L_{n+1}` sits, it is `(-1)^(n+1)` times
the component of `f` in degree `n`, and it vanishes in the cochain degrees `p ≥ 0`. -/
noncomputable def extendTruncateCochain (f : K ⟶ truncate.obj L) :
    Cochain (K.extend (embeddingUpIntLE (-1))) (L.extend (embeddingUpIntLE 1)) 1 :=
  extendCochain 1 (fun n => ((n : ℤ) + 1).negOnePow • (f.f n : K.X n ⟶ L.X (n + 1)))
    (by norm_num)

/-- The component of `extendTruncateCochain f` from the cochain degree `p` of `K_n` to the cochain
degree `q` of `L_{n+1}` is `(-1)^(n+1)` times the component of `f` in degree `n`, read through the
identifications of the terms of the extensions. -/
lemma extendTruncateCochain_v (f : K ⟶ truncate.obj L) (n : ℕ) {p q : ℤ}
    (hp : (embeddingUpIntLE (-1)).f n = p) (hq : (embeddingUpIntLE 1).f (n + 1) = q)
    (hpq : p + 1 = q) :
    (extendTruncateCochain f).v p q hpq =
      ((n : ℤ) + 1).negOnePow • ((K.extendXIso _ hp).hom ≫ f.f n ≫ (L.extendXIso _ hq).inv) := by
  rw [extendTruncateCochain, extendCochain_v _ _ _ n hp hq hpq, Units.smul_def, Units.smul_def,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- The components of `extendTruncateCochain f` from the cochain degrees `p ≥ 0` vanish. -/
lemma extendTruncateCochain_v_of_nonneg (f : K ⟶ truncate.obj L) {p q : ℤ} (hpq : p + 1 = q)
    (hp : 0 ≤ p) : (extendTruncateCochain f).v p q hpq = 0 :=
  extendCochain_v_of_nonneg _ _ _ hpq hp

/-- `extendTruncateCochain f` is a cocycle when the component of `f` in degree `0` is killed by the
differential `L_1 → L_0`. -/
lemma δ_extendTruncateCochain (f : K ⟶ truncate.obj L) (hf : f.f 0 ≫ L.d 1 0 = 0) :
    δ 1 2 (extendTruncateCochain f) = 0 := by
  ext p q hpq
  rw [Cochain.zero_v, extendTruncateCochain]
  obtain hp | hp | hp : p ≤ -2 ∨ p = -1 ∨ 0 ≤ p := by omega
  · -- Here `p = -(n+2)`, and the two terms cancel since `f` commutes with the differentials.
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -1 - (n + 1 : ℕ) := ⟨(-2 - p).toNat, by omega⟩
    have hq : (embeddingUpIntLE 1).f (n + 1) = q := by simp only [embeddingUpIntLE_f]; omega
    rw [δ_extendCochain_v_succ (d := 1) (m := 2) (p := -1 - (n + 1 : ℕ)) _ _ _ rfl n rfl hq]
    have hc := f.comm (n + 1) n
    rw [truncate_obj_d] at hc
    have hs : (((n + 1 : ℕ) : ℤ) + 1).negOnePow = -((n : ℤ) + 1).negOnePow := by
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 by push_cast; ring, Int.negOnePow_succ]
    rw [hs, show (2 : ℤ).negOnePow = 1 from Int.negOnePow_two_mul 1, one_smul]
    simp only [Units.smul_def, Units.val_neg, neg_smul, Preadditive.neg_comp,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    rw [hc, neg_add_cancel, zero_comp, comp_zero]
  · -- Here `p = -1`: `f_0` followed by `L_1 → L_0`.
    subst hp
    rw [δ_extendCochain_v_zero (d := 1) (m := 2) (p := -1) _ _ _ rfl 0 rfl
      (by simp only [embeddingUpIntLE_f]; omega)]
    simp only [Units.smul_def, Preadditive.zsmul_comp, reassoc_of% hf,
      zero_comp, comp_zero, smul_zero]
  · -- Here `p ≥ 0`, where the source is zero.
    exact cochain_v_extend_embeddingUpIntLE_src _ _ (by omega)

/-- `extendTruncateCochain` is natural in `L`: followed by the extension of a morphism
`g : L ⟶ L'`, the cochain of `f` is the cochain of `f ≫ truncate.map g`. -/
lemma extendTruncateCochain_comp_ofHom_extendMap (f : K ⟶ truncate.obj L) (g : L ⟶ L') :
    (extendTruncateCochain f).comp
        (Cochain.ofHom (HomologicalComplex.extendMap g (embeddingUpIntLE 1))) (add_zero 1) =
      extendTruncateCochain (f ≫ truncate.map g) := by
  ext p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  obtain hp | hp : p ≤ -1 ∨ 0 ≤ p := by omega
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -1 - n := ⟨(-1 - p).toNat, by omega⟩
    have h₀ : (embeddingUpIntLE (-1)).f n = -1 - n := rfl
    have h₁ : (embeddingUpIntLE 1).f (n + 1) = q := by simp only [embeddingUpIntLE_f]; omega
    rw [extendTruncateCochain_v f n h₀ h₁, extendTruncateCochain_v _ n h₀ h₁,
      HomologicalComplex.extendMap_f _ _ h₁, HomologicalComplex.comp_f, truncate_map_f]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, Iso.inv_hom_id_assoc]
  · rw [extendTruncateCochain_v_of_nonneg _ _ hp, extendTruncateCochain_v_of_nonneg _ _ hp,
      zero_comp]

end ChainComplex
