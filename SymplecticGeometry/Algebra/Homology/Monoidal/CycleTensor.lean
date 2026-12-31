/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.Ring
import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Embedding.Add
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross

/-!
# Tensoring with a cycle as a chain map

Let `K` and `L` be chain complexes over `ℕ` in a monoidal preadditive category `C`, and let
`c : 𝟙_ C ⟶ K_b` be a cycle of degree `b`, that is `c ≫ ∂ = 0`. Tensoring with `c` on the left,
`x ↦ c ⊗ x`, raises degrees by `b`, and by the Leibniz rule of the tensor product of complexes,
`∂(c ⊗ x) = ∂c ⊗ x + (-1)^b c ⊗ ∂x = (-1)^b c ⊗ ∂x`, it commutes with the differentials up to the
sign `(-1)^b`. With the sign `(-1)^(b n)` on the chains of degree `n` it is therefore a chain map

`L ⟶ (K ⊗ L)[b]`,  `x ↦ (-1)^(b n) c ⊗ x`  for `x ∈ L_n`,

where `(K ⊗ L)[b]` is the restriction of `K ⊗ L` along Tau Ceti's
`ComplexShape.embeddingDownAdd b`, which has the chains of degree `n + b` in degree `n`
(`ChainComplex.cycleTensor`). It is natural in `L` (`ChainComplex.cycleTensor_naturality`) and in
`K` (`ChainComplex.cycleTensor_comp_restrictionMap_tensorHom_id`), and in degree `0` it lands in
the cycles of `K ⊗ L` (`ChainComplex.cycleTensor_f_zero_comp_d`), as a cycle of degree `b` should.

On cycles, tensoring with `c` is `(-1)^(b n)` times Tau Ceti's tensor product of cycles
`HomologicalComplex.cyclesCross` with `c`, viewed as a cycle
(`ChainComplex.iCycles_cycleTensor_f_comp_restrictionXIso_hom`). So on homology, read through
Mathlib's `HomologicalComplex.restrictionHomologyIso` in the degrees where it applies (`n ≥ 1`,
or `b = 0`), it is `(-1)^(b n)` times Tau Ceti's homology cross product
`HomologicalComplex.homologyCross` with the class `[c]` of `c`
(`ChainComplex.homologyMap_cycleTensor_comp_restrictionHomologyIso_hom`). In degree `0` with
`b > 0` the restriction drops the differential out of degree `b` of `K ⊗ L`, and its homology
there is not that of `K ⊗ L`.

The construction of `ChainComplex.cycleTensor` and its proof, through the boundary formula
`cycleTensorX_comp_d`, adapt Tau Ceti's `TauCeti.ChainComplex.capChainMap` (through its private
`capChainMapRestriction`, in `TauCeti.Algebra.Homology.Monoidal.Cap.ChainMap`) from capping with
a cocycle to tensoring with a cycle: the same boundary formula as a lemma, and the same steps and
sign computation in the proof that the components commute with the differentials.

## Main definitions

* `ChainComplex.cycleTensor`: tensoring with a cycle of degree `b` on the left, as a chain map
  from `L` to the restriction of `K ⊗ L` along `ComplexShape.embeddingDownAdd b`.

## Main results

* `ChainComplex.cycleTensor_add`, `ChainComplex.cycleTensor_zsmul`: tensoring with a cycle is
  additive in the cycle.
* `ChainComplex.homologyMap_cycleTensor_comp_restrictionHomologyIso_hom`: on homology, tensoring
  with a cycle is `(-1)^(b n)` times the homology cross product with its class.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the boundary formula
  of the cross product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  (K : ChainComplex C ℕ) {L L' : ChainComplex C ℕ} [K.HasTensor L] [K.HasTensor L'] {b : ℕ}
  (c : 𝟙_ C ⟶ K.X b) (hc : ∀ j, c ≫ K.d b j = 0)

/-- The tensor product `c ⊗ x` of a morphism `c : 𝟙_ C ⟶ K_b` with the chains `x` of degree `n`
of `L`, as a morphism into the chains of degree `n + b` of `K ⊗ L`, without sign. -/
private def cycleTensorX (L : ChainComplex C ℕ) [K.HasTensor L] (c : 𝟙_ C ⟶ K.X b) (n : ℕ) :
    L.X n ⟶ (tensorObj K L).X (n + b) :=
  (λ_ (L.X n)).inv ≫ (c ▷ L.X n) ≫ ιTensorObj K L b n (n + b) (Nat.add_comm b n)

private lemma cycleTensorX_def (n : ℕ) :
    cycleTensorX K L c n =
      (λ_ (L.X n)).inv ≫ (c ▷ L.X n) ≫ ιTensorObj K L b n (n + b) (Nat.add_comm b n) :=
  (rfl)

include hc in
/-- The boundary formula `∂(c ⊗ x) = (-1)^b c ⊗ ∂x` for a cycle `c` of degree `b`. -/
private lemma cycleTensorX_comp_d (n : ℕ) :
    cycleTensorX K L c (n + 1) ≫ (tensorObj K L).d (n + 1 + b) (n + b) =
      ((-1 : ℤ) ^ b) • (L.d (n + 1) n ≫ cycleTensorX K L c n) := by
  rw [cycleTensorX_def, cycleTensorX_def, Category.assoc, Category.assoc, mapBifunctor.d_eq,
    Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, Preadditive.comp_add,
    mapBifunctor.d₂_eq K L _ _ b (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl) _
      (Nat.add_comm b n)]
  have h₁ : c ▷ L.X (n + 1) ≫ mapBifunctor.d₁ K L (curriedTensor C) (ComplexShape.down ℕ) b
      (n + 1) (n + b) = 0 := by
    by_cases h : (ComplexShape.down ℕ).Rel b ((ComplexShape.down ℕ).next b)
    · simp [mapBifunctor.d₁_eq' K L _ _ h, ← comp_whiskerRight_assoc, hc]
    · rw [mapBifunctor.d₁_eq_zero K L _ _ _ _ _ h, comp_zero]
  rw [h₁, zero_add]
  simp only [ComplexShape.ε₂, TotalComplexShape.ε₂, ComplexShape.ε_down_ℕ, curriedTensor_obj_map,
    Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Preadditive.comp_zsmul]
  congr 1
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- **Tensoring with a cycle as a chain map.** For a cycle `c : 𝟙_ C ⟶ K_b` of degree `b`, the
chain map `L ⟶ (K ⊗ L)[b]`, `x ↦ (-1)^(b n) c ⊗ x` for `x ∈ L_n`, into the restriction of `K ⊗ L`
along `ComplexShape.embeddingDownAdd b`, whose chains of degree `n` are those of degree `n + b` of
`K ⊗ L`. The sign makes it commute with the differentials, by the boundary formula
`∂(c ⊗ x) = (-1)^b c ⊗ ∂x`. -/
def cycleTensor (L : ChainComplex C ℕ) [K.HasTensor L] (c : 𝟙_ C ⟶ K.X b)
    (hc : ∀ j, c ≫ K.d b j = 0) :
    L ⟶ (tensorObj K L).restriction (ComplexShape.embeddingDownAdd b) where
  f n := ((-1 : ℤ) ^ (b * n)) • cycleTensorX K L c n ≫
    ((tensorObj K L).restrictionXIso _ (ComplexShape.embeddingDownAdd_f b n)).inv
  comm' := by
    rintro _ n rfl
    rw [restriction_d_eq _ _ (ComplexShape.embeddingDownAdd_f b (n + 1))
      (ComplexShape.embeddingDownAdd_f b n)]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [reassoc_of% cycleTensorX_comp_d K c hc, Preadditive.zsmul_comp, smul_smul, ← pow_add,
      show b * (n + 1) + b = b * n + 2 * b by ring, pow_add, pow_mul]
    simp

/-- The component of `ChainComplex.cycleTensor` in degree `n`, read in the chains of degree
`n + b` of `K ⊗ L`: `(-1)^(b n)` times `c ⊗ -`. -/
@[reassoc]
lemma cycleTensor_f_comp_restrictionXIso_hom (n : ℕ) :
    (cycleTensor K L c hc).f n ≫
        ((tensorObj K L).restrictionXIso _ (ComplexShape.embeddingDownAdd_f b n)).hom =
      ((-1 : ℤ) ^ (b * n)) •
        ((λ_ (L.X n)).inv ≫ (c ▷ L.X n) ≫ ιTensorObj K L b n (n + b) (Nat.add_comm b n)) := by
  simp [cycleTensor, cycleTensorX_def]

/-- In degree `0`, tensoring with the cycle `c` lands in the cycles of `K ⊗ L`: its component,
read in the chains of degree `b` of `K ⊗ L`, followed by the differential, vanishes. -/
@[reassoc (attr := simp)]
lemma cycleTensor_f_zero_comp_d {i : ℕ} (h : (ComplexShape.embeddingDownAdd b).f 0 = i)
    (j : ℕ) :
    (cycleTensor K L c hc).f 0 ≫ ((tensorObj K L).restrictionXIso _ h).hom ≫
      (tensorObj K L).d i j = 0 := by
  obtain rfl : 0 + b = i := by simpa using h
  rw [reassoc_of% cycleTensor_f_comp_restrictionXIso_hom, Preadditive.zsmul_comp, Category.assoc,
    Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂, mapBifunctor.d₂_eq_zero K L _ _ _ _ _ (by simp), add_zero]
  by_cases h : (ComplexShape.down ℕ).Rel b ((ComplexShape.down ℕ).next b)
  · simp [mapBifunctor.d₁_eq' K L _ _ h, ← comp_whiskerRight_assoc, hc]
  · rw [mapBifunctor.d₁_eq_zero K L _ _ _ _ _ h, comp_zero, comp_zero, smul_zero]

/-- **Naturality of tensoring with a cycle** in the second factor: for a chain map `g : L ⟶ L'`,
tensoring with `c` commutes with `g` and with `K ⊗ g`. -/
@[reassoc]
lemma cycleTensor_naturality (g : L ⟶ L') :
    g ≫ cycleTensor K L' c hc =
      cycleTensor K L c hc ≫ restrictionMap (tensorHom (𝟙 K) g) _ := by
  ext n
  rw [← cancel_mono ((tensorObj K L').restrictionXIso _ (ComplexShape.embeddingDownAdd_f b n)).hom]
  simp only [comp_f, Category.assoc, cycleTensor_f_comp_restrictionXIso_hom,
    restrictionMap_f' _ _ (ComplexShape.embeddingDownAdd_f b n), Iso.inv_hom_id,
    Category.comp_id, reassoc_of% cycleTensor_f_comp_restrictionXIso_hom]
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  congr 1
  simp only [Category.assoc, ι_mapBifunctorMap, id_f, curriedTensor_map_app, curriedTensor_obj_map,
    id_whiskerRight, curriedTensor_obj_obj, Category.id_comp]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- **Naturality of tensoring with a cycle** in the first factor: for a chain map `φ : K ⟶ K'`,
tensoring with `c` followed by `φ ⊗ L` is tensoring with the cycle `c ≫ φ_b`. -/
@[reassoc]
lemma cycleTensor_comp_restrictionMap_tensorHom_id {K' : ChainComplex C ℕ} [K'.HasTensor L]
    (φ : K ⟶ K') :
    cycleTensor K L c hc ≫ restrictionMap (tensorHom φ (𝟙 L)) _ =
      cycleTensor K' L (c ≫ φ.f b) (fun j ↦ by rw [Category.assoc, φ.comm, reassoc_of% hc j,
        zero_comp]) := by
  ext n
  rw [← cancel_mono ((tensorObj K' L).restrictionXIso _ (ComplexShape.embeddingDownAdd_f b n)).hom]
  simp only [comp_f, Category.assoc, cycleTensor_f_comp_restrictionXIso_hom,
    restrictionMap_f' _ _ (ComplexShape.embeddingDownAdd_f b n), Iso.inv_hom_id,
    Category.comp_id, reassoc_of% cycleTensor_f_comp_restrictionXIso_hom]
  rw [Preadditive.zsmul_comp]
  congr 1
  simp only [Category.assoc, ι_mapBifunctorMap, id_f, curriedTensor_map_app, curriedTensor_obj_map,
    MonoidalCategory.whiskerLeft_id, comp_whiskerRight, curriedTensor_obj_obj, Category.id_comp]

/-- **Tensoring with a cycle is additive in the cycle**: tensoring with the sum `c + c'` of two
cycles of degree `b` is the sum of tensoring with `c` and with `c'`. -/
lemma cycleTensor_add (c' : 𝟙_ C ⟶ K.X b) (hc' : ∀ j, c' ≫ K.d b j = 0) :
    cycleTensor K L (c + c') (fun j ↦ by rw [Preadditive.add_comp, hc, hc', add_zero]) =
      cycleTensor K L c hc + cycleTensor K L c' hc' := by
  ext n
  rw [← cancel_mono ((tensorObj K L).restrictionXIso _ (ComplexShape.embeddingDownAdd_f b n)).hom]
  simp only [add_f_apply, Preadditive.add_comp, cycleTensor_f_comp_restrictionXIso_hom,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, smul_add]

/-- **Tensoring with a cycle commutes with integer multiples of the cycle**: tensoring with
`m • c` is `m` times tensoring with `c`. -/
lemma cycleTensor_zsmul (m : ℤ) :
    cycleTensor K L (m • c) (fun j ↦ by rw [Preadditive.zsmul_comp, hc, smul_zero]) =
      m • cycleTensor K L c hc := by
  ext n
  rw [← cancel_mono ((tensorObj K L).restrictionXIso _ (ComplexShape.embeddingDownAdd_f b n)).hom]
  simp only [zsmul_f_apply, Preadditive.zsmul_comp, cycleTensor_f_comp_restrictionXIso_hom,
    zsmul_whiskerRight, Preadditive.comp_zsmul, smul_comm m]

section Homology

/-- The homology cross product with the class of a cycle `z : 𝟙_ C ⟶ K.cycles p`, on the class
of a cycle of `L`, is the class of the tensor product of cycles of `z` with it. -/
@[reassoc]
lemma _root_.HomologicalComplex.homologyπ_leftUnitor_inv_whiskerRight_homologyCross
    {ι : Type*} [AddMonoid ι] {s : ComplexShape ι} [s.TensorSigns] [DecidableEq ι]
    (K L : HomologicalComplex C s) [K.HasTensor L] (p q n : ι) (h : p + q = n)
    [K.HasHomology p] [L.HasHomology q] [(tensorObj K L).HasHomology n]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.X (s.prev q)))]
    (z : 𝟙_ C ⟶ K.cycles p) :
    L.homologyπ q ≫ (λ_ _).inv ≫ ((z ≫ K.homologyπ p) ▷ _) ≫ homologyCross K L p q n h =
      (λ_ _).inv ≫ (z ▷ _) ≫ cyclesCross K L p q n h ≫ (tensorObj K L).homologyπ n := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, comp_whiskerRight_assoc,
    ← tensorHom_def_assoc, homologyπ_tensorHom_homologyCross]

variable (L) [K.HasHomology b] (n : ℕ) [L.HasHomology n] [(tensorObj K L).HasHomology (n + b)]

/-- **Tensoring with a cycle on cycles.** On a cycle of `L` of degree `n`, the component of
`ChainComplex.cycleTensor` in degree `n`, read in the chains of degree `n + b` of `K ⊗ L`, is
`(-1)^(b n)` times the tensor product of cycles (`HomologicalComplex.cyclesCross`) of `c`, viewed
as a cycle of `K`, with it. -/
@[reassoc]
lemma iCycles_cycleTensor_f_comp_restrictionXIso_hom :
    L.iCycles n ≫ (cycleTensor K L c hc).f n ≫
        ((tensorObj K L).restrictionXIso _ (ComplexShape.embeddingDownAdd_f b n)).hom =
      ((-1 : ℤ) ^ (b * n)) • ((λ_ _).inv ≫ (K.liftCycles c _ rfl (hc _) ▷ _) ≫
        cyclesCross K L b n (n + b) (Nat.add_comm b n) ≫ (tensorObj K L).iCycles (n + b)) := by
  rw [cycleTensor_f_comp_restrictionXIso_hom, Preadditive.comp_zsmul, cyclesCross_iCycles]
  congr 1
  simp only [tensorHom_def, Category.assoc]
  rw [← comp_whiskerRight_assoc, liftCycles_i, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

variable [PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.cycles n))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology b))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (L.X ((ComplexShape.down ℕ).prev n)))]
  [((tensorObj K L).restriction (ComplexShape.embeddingDownAdd b)).HasHomology n]

/-- **Tensoring with a cycle on homology.** For a cycle `c` of degree `b` of `K`, the map induced
on homology in degree `n` by `ChainComplex.cycleTensor`, read in the homology of `K ⊗ L` in degree
`n + b` through `HomologicalComplex.restrictionHomologyIso`, is `(-1)^(b n)` times the homology
cross product with the class `[c]` of `c`. The hypotheses on `k` and `k'` say that the degree
after `n`, raised by `b`, is the degree after `n + b`, which holds for `n ≥ 1`, and for `b = 0`. -/
theorem homologyMap_cycleTensor_comp_restrictionHomologyIso_hom (k : ℕ)
    (hk : (ComplexShape.down ℕ).next n = k) {k' : ℕ}
    (hk' : (ComplexShape.embeddingDownAdd b).f k = k')
    (hk'' : (ComplexShape.down ℕ).next (n + b) = k') :
    homologyMap (cycleTensor K L c hc) n ≫
        ((tensorObj K L).restrictionHomologyIso _ (n + 1) n k (by simp) hk
          (ComplexShape.embeddingDownAdd_f b (n + 1)) (ComplexShape.embeddingDownAdd_f b n) hk'
          (by simp; omega) hk'').hom =
      ((-1 : ℤ) ^ (b * n)) • ((λ_ _).inv ≫ ((K.liftCycles c _ rfl (hc _) ≫ K.homologyπ b) ▷ _) ≫
        homologyCross K L b n (n + b) (Nat.add_comm b n)) := by
  rw [← cancel_epi (L.homologyπ n), homologyπ_naturality_assoc,
    homologyπ_restrictionHomologyIso_hom, Preadditive.comp_zsmul,
    homologyπ_leftUnitor_inv_whiskerRight_homologyCross, ← Preadditive.zsmul_comp]
  have key : cyclesMap (cycleTensor K L c hc) n ≫
      ((tensorObj K L).restrictionCyclesIso _ n k hk (ComplexShape.embeddingDownAdd_f b n) hk'
        hk'').hom =
      ((-1 : ℤ) ^ (b * n)) • ((λ_ _).inv ≫ (K.liftCycles c _ rfl (hc _) ▷ _) ≫
        cyclesCross K L b n (n + b) (Nat.add_comm b n)) := by
    rw [← cancel_mono ((tensorObj K L).iCycles (n + b))]
    simp only [Category.assoc, restrictionCyclesIso_hom_iCycles, cyclesMap_i_assoc,
      Preadditive.zsmul_comp, iCycles_cycleTensor_f_comp_restrictionXIso_hom]
  rw [reassoc_of% key, Preadditive.zsmul_comp, Preadditive.zsmul_comp]
  simp only [Category.assoc]

end Homology

end ChainComplex
