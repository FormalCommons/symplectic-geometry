/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Augment
public import SymplecticGeometry.Algebra.Homology.Monoidal.TensorDesc
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Morphisms into the truncation of a tensor product of chain complexes

For chain complexes indexed by `ℕ`, the truncation `ChainComplex.truncate` drops the object of
degree `0` and lowers every degree by one, keeping the differentials with no sign. The inclusion of
the summands `K.X (p + 1) ⊗ L.X q` of a tensor product into `truncate.obj (tensorObj K L)` is not a
morphism of complexes `tensorObj (truncate.obj K) L ⟶ truncate.obj (tensorObj K L)` in general:
the differential `K.d 1 0`, which the truncation of `K` forgets, appears in the tensor product.
It becomes one after a morphism `f : M ⟶ truncate.obj K` with `f.f 0 ≫ K.d 1 0 = 0`:

* `ChainComplex.tensorTruncateDescLeft f hf : tensorObj M L ⟶ truncate.obj (tensorObj K L)` is
  `(-1) ^ q` times `f.f p ▷ L.X q` followed by the inclusion of `K.X (p + 1) ⊗ L.X q`, on the
  summand of degrees `(p, q)`. The sign makes up for the Koszul sign of the differential of `L`,
  which is `(-1) ^ p` in `tensorObj M L` and `(-1) ^ (p + 1)` in `tensorObj K L`.
* `ChainComplex.tensorTruncateDescRight g hg : tensorObj K M ⟶ truncate.obj (tensorObj K L)`, for
  `g : M ⟶ truncate.obj L` with `g.f 0 ≫ L.d 1 0 = 0`, is `K.X p ◁ g.f q` followed by the
  inclusion of `K.X p ⊗ L.X (q + 1)`, with no sign, since the degree of the first factor is the same
  on both sides.

These are the comparisons through which products of complexes that raise degrees by one, such as
the product of equivariant chains of circle MF-sets, are composed. Both are built by
`ChainComplex.tensorDesc`, and the Leibniz rule is checked on each summand with Tau Ceti's
formulas for the differential of the tensor product, `HomologicalComplex.ιTensorObj_d_of_rel`,
`HomologicalComplex.ιTensorObj_d_of_not_rel_left` and
`HomologicalComplex.ιTensorObj_d_of_not_rel_right`, as in the proof of `ChainComplex.tensorDesc`.

Both comparisons are natural (`ChainComplex.tensorTruncateDescLeft_naturality`,
`ChainComplex.tensorTruncateDescRight_naturality`): for morphisms of complexes `a`, `b` and a
morphism `m` of the factor `M` that is compatible with the morphisms into the truncations, the
comparison followed by `truncate.map (tensorHom a b)` is a tensor product of morphisms followed by
the other comparison. Special cases give the behaviour under precomposition with a tensor product
of morphisms (`ChainComplex.tensorHom_comp_tensorTruncateDescLeft`,
`ChainComplex.tensorHom_comp_tensorTruncateDescRight`) and under postcomposition with the truncation
of one (`ChainComplex.tensorTruncateDescLeft_comp_truncate_map`,
`ChainComplex.tensorTruncateDescRight_comp_truncate_map`). They follow from
`ChainComplex.tensorDesc_naturality`, with Tau Ceti's `HomologicalComplex.ι_tensorHom` on the
summands.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {K L M : ChainComplex C ℕ} [K.HasTensor L]

section Left

variable [M.HasTensor L]

/-- The comparison morphism from the tensor product of `M` and `L` to the truncation of the tensor
product of `K` and `L`, for a morphism `f : M ⟶ truncate.obj K` whose component in degree `0` is
killed by the differential `K.d 1 0`: on the summand of degrees `(p, q)`, it is `(-1) ^ q` times
`f.f p ▷ L.X q` followed by the inclusion of `K.X (p + 1) ⊗ L.X q` into the tensor product in
degree `p + q + 1`. -/
def tensorTruncateDescLeft (f : M ⟶ truncate.obj K) (hf : f.f 0 ≫ K.d 1 0 = 0) :
    tensorObj M L ⟶ truncate.obj (tensorObj K L) :=
  tensorDesc
    (fun p q n h =>
      ((-1 : ℤ) ^ q) • ((f.f p ▷ L.X q) ≫ ιTensorObj K L (p + 1) q (n + 1) (by omega)))
    (fun p q n h => by
      have hc := f.comm (p + 1) p
      rw [truncate_obj_d] at hc
      rw [truncate_obj_d, Preadditive.zsmul_comp, Category.assoc,
        ιTensorObj_d_of_rel K L _ rfl rfl (by omega), ComplexShape.ε_down_ℕ, Units.smul_def,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Preadditive.comp_add,
        ← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc]
      simp only [Preadditive.comp_zsmul, smul_add, smul_smul, whisker_exchange_assoc]
      rw [show (-1 : ℤ) ^ (p + 1) * (-1) ^ q = (-1) ^ (q + 1) * (-1) ^ (p + 1 + 1) by ring]
      -- The two sides differ only in writing `K.X (p + 1 + 1)` as `(truncate.obj K).X (p + 1)`.
      rfl)
    (fun q n h => by
      -- Right whiskering by `L.X (q + 1)` is the component there of the image under
      -- `curriedTensor C`, which is additive.
      have h0 : (0 : M.X 0 ⟶ K.X 0) ▷ L.X (q + 1) = 0 :=
        NatTrans.congr_app ((curriedTensor C).map_zero _ _) _
      -- The formula for the differential writes `K.d 1 0` as `K.d (0 + 1) 0`, hence the `show`.
      rw [truncate_obj_d, Preadditive.zsmul_comp, Category.assoc,
        ιTensorObj_d_of_rel K L _ rfl rfl (by omega), ComplexShape.ε_down_ℕ, Units.smul_def,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Preadditive.comp_add,
        ← comp_whiskerRight_assoc, show f.f 0 ≫ K.d (0 + 1) 0 = 0 from hf, h0, zero_comp, zero_add,
        Preadditive.comp_zsmul]
      simp only [Preadditive.comp_zsmul, smul_smul, whisker_exchange_assoc]
      rw [show (-1 : ℤ) ^ q = (-1) ^ (q + 1) * (-1) ^ (0 + 1) by ring]
      -- The two sides differ only in writing `K.X (0 + 1)` as `(truncate.obj K).X 0`.
      rfl)
    (fun p n h => by
      obtain rfl : p = n := by omega
      have hc := f.comm (p + 1) p
      rw [truncate_obj_d] at hc
      rw [truncate_obj_d, Preadditive.zsmul_comp, Category.assoc,
        ιTensorObj_d_of_not_rel_right K L _ rfl (by simp) (by omega),
        ← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc, pow_zero, one_smul, one_smul])

/-- On the summand of degrees `(p, q)`, `ChainComplex.tensorTruncateDescLeft f hf` is `(-1) ^ q`
times `f.f p ▷ L.X q` followed by the inclusion of the summand of degrees `(p + 1, q)` of the tensor
product of `K` and `L`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_tensorTruncateDescLeft_f (f : M ⟶ truncate.obj K) (hf : f.f 0 ≫ K.d 1 0 = 0)
    (p q n : ℕ) (h : p + q = n) :
    ιTensorObj M L p q n h ≫ (tensorTruncateDescLeft f hf).f n =
      ((-1 : ℤ) ^ q) • ((f.f p ▷ L.X q) ≫ ιTensorObj K L (p + 1) q (n + 1) (by omega)) :=
  ιTensorObj_tensorDesc_f _ _ _ _ p q n h

/-- **Naturality of `ChainComplex.tensorTruncateDescLeft`**: for morphisms of complexes
`a : K ⟶ K'`, `b : L ⟶ L'` and `m : M ⟶ M'`, if `f : M ⟶ truncate.obj K` and
`f' : M' ⟶ truncate.obj K'` satisfy `f ≫ truncate.map a = m ≫ f'`, then the comparison for `f`
followed by the truncation of the tensor product of `a` and `b` is the tensor product of `m` and
`b` followed by the comparison for `f'`. -/
@[reassoc]
theorem tensorTruncateDescLeft_naturality {K' L' M' : ChainComplex C ℕ} [K'.HasTensor L']
    [M'.HasTensor L'] (a : K ⟶ K') (b : L ⟶ L') (m : M ⟶ M') {f : M ⟶ truncate.obj K}
    (hf : f.f 0 ≫ K.d 1 0 = 0) {f' : M' ⟶ truncate.obj K'} (hf' : f'.f 0 ≫ K'.d 1 0 = 0)
    (hsq : f ≫ truncate.map a = m ≫ f') :
    tensorTruncateDescLeft f hf ≫ truncate.map (tensorHom a b) =
      tensorHom m b ≫ tensorTruncateDescLeft f' hf' := by
  refine tensorDesc_naturality fun p q n h => ?_
  have hp : f.f p ≫ a.f (p + 1) = m.f p ≫ f'.f p := by
    simpa only [comp_f, truncate_map_f] using congr_hom hsq p
  rw [truncate_map_f, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
    ι_tensorHom, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, hp]

/-- Precomposing `ChainComplex.tensorTruncateDescLeft f hf` with the tensor product of morphisms
`m : M' ⟶ M` and `b : L' ⟶ L` gives the comparison for `m ≫ f`, followed by the truncation of the
tensor product of the identity of `K` and `b`. -/
@[reassoc]
theorem tensorHom_comp_tensorTruncateDescLeft {L' M' : ChainComplex C ℕ} [K.HasTensor L']
    [M'.HasTensor L'] (m : M' ⟶ M) (b : L' ⟶ L) (f : M ⟶ truncate.obj K)
    (hf : f.f 0 ≫ K.d 1 0 = 0) :
    tensorHom m b ≫ tensorTruncateDescLeft f hf =
      tensorTruncateDescLeft (m ≫ f) (by rw [comp_f, Category.assoc, hf, comp_zero]) ≫
        truncate.map (tensorHom (𝟙 K) b) :=
  (tensorTruncateDescLeft_naturality (𝟙 K) b m _ hf
    (by rw [truncate.map_id, Category.comp_id])).symm

/-- Postcomposing `ChainComplex.tensorTruncateDescLeft f hf` with the truncation of the tensor
product of morphisms `a : K ⟶ K'` and `b : L ⟶ L'` gives the tensor product of the identity of `M`
and `b`, followed by the comparison for `f ≫ truncate.map a`. -/
@[reassoc]
theorem tensorTruncateDescLeft_comp_truncate_map {K' L' : ChainComplex C ℕ} [K'.HasTensor L']
    [M.HasTensor L'] (a : K ⟶ K') (b : L ⟶ L') (f : M ⟶ truncate.obj K)
    (hf : f.f 0 ≫ K.d 1 0 = 0) :
    tensorTruncateDescLeft f hf ≫ truncate.map (tensorHom a b) =
      tensorHom (𝟙 M) b ≫ tensorTruncateDescLeft (f ≫ truncate.map a) (by
        rw [comp_f, truncate_map_f, Category.assoc, Hom.comm, reassoc_of% hf, zero_comp]) :=
  tensorTruncateDescLeft_naturality a b (𝟙 M) hf _ (Category.id_comp _).symm

end Left

section Right

variable [K.HasTensor M]

/-- The comparison morphism from the tensor product of `K` and `M` to the truncation of the tensor
product of `K` and `L`, for a morphism `g : M ⟶ truncate.obj L` whose component in degree `0` is
killed by the differential `L.d 1 0`: on the summand of degrees `(p, q)`, it is `K.X p ◁ g.f q`
followed by the inclusion of `K.X p ⊗ L.X (q + 1)` into the tensor product in degree
`p + q + 1`. -/
def tensorTruncateDescRight (g : M ⟶ truncate.obj L) (hg : g.f 0 ≫ L.d 1 0 = 0) :
    tensorObj K M ⟶ truncate.obj (tensorObj K L) :=
  tensorDesc (fun p q n h => (K.X p ◁ g.f q) ≫ ιTensorObj K L p (q + 1) (n + 1) (by omega))
    (fun p q n h => by
      have hc := g.comm (q + 1) q
      rw [truncate_obj_d] at hc
      rw [truncate_obj_d, Category.assoc, ιTensorObj_d_of_rel K L _ rfl rfl (by omega),
        ComplexShape.ε_down_ℕ, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one, Preadditive.comp_add, ← whisker_exchange_assoc,
        Preadditive.comp_zsmul, ← whiskerLeft_comp_assoc, hc, whiskerLeft_comp_assoc]
      -- The two sides differ only in writing `L.X (q + 1 + 1)` as `(truncate.obj L).X (q + 1)`.
      rfl)
    (fun q n h => by
      obtain rfl : q = n := by omega
      have hc := g.comm (q + 1) q
      rw [truncate_obj_d] at hc
      rw [truncate_obj_d, Category.assoc,
        ιTensorObj_d_of_not_rel_left K L _ (by simp) rfl (by omega), ComplexShape.ε_down_ℕ,
        pow_zero, one_smul,
        ← whiskerLeft_comp_assoc, hc, whiskerLeft_comp_assoc])
    (fun p n h => by
      -- Left whiskering by `K.X (p + 1)` is the image under `(curriedTensor C).obj (K.X (p + 1))`,
      -- which is additive.
      have h0 : K.X (p + 1) ◁ (0 : M.X 0 ⟶ L.X 0) = 0 :=
        ((curriedTensor C).obj (K.X (p + 1))).map_zero _ _
      -- The formula for the differential writes `L.d 1 0` as `L.d (0 + 1) 0`, hence the `show`.
      rw [truncate_obj_d, Category.assoc, ιTensorObj_d_of_rel K L _ rfl rfl (by omega),
        ComplexShape.ε_down_ℕ, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one, Preadditive.comp_add, ← whisker_exchange_assoc, Preadditive.comp_zsmul,
        ← whiskerLeft_comp_assoc, show g.f 0 ≫ L.d (0 + 1) 0 = 0 from hg, h0, zero_comp,
        smul_zero, add_zero]
      -- The two sides differ only in writing `L.X (0 + 1)` as `(truncate.obj L).X 0`.
      rfl)

/-- On the summand of degrees `(p, q)`, `ChainComplex.tensorTruncateDescRight g hg` is
`K.X p ◁ g.f q` followed by the inclusion of the summand of degrees `(p, q + 1)` of the tensor
product of `K` and `L`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_tensorTruncateDescRight_f (g : M ⟶ truncate.obj L) (hg : g.f 0 ≫ L.d 1 0 = 0)
    (p q n : ℕ) (h : p + q = n) :
    ιTensorObj K M p q n h ≫ (tensorTruncateDescRight g hg).f n =
      (K.X p ◁ g.f q) ≫ ιTensorObj K L p (q + 1) (n + 1) (by omega) :=
  ιTensorObj_tensorDesc_f _ _ _ _ p q n h

/-- **Naturality of `ChainComplex.tensorTruncateDescRight`**: for morphisms of complexes
`a : K ⟶ K'`, `b : L ⟶ L'` and `m : M ⟶ M'`, if `g : M ⟶ truncate.obj L` and
`g' : M' ⟶ truncate.obj L'` satisfy `g ≫ truncate.map b = m ≫ g'`, then the comparison for `g`
followed by the truncation of the tensor product of `a` and `b` is the tensor product of `a` and
`m` followed by the comparison for `g'`. -/
@[reassoc]
theorem tensorTruncateDescRight_naturality {K' L' M' : ChainComplex C ℕ} [K'.HasTensor L']
    [K'.HasTensor M'] (a : K ⟶ K') (b : L ⟶ L') (m : M ⟶ M') {g : M ⟶ truncate.obj L}
    (hg : g.f 0 ≫ L.d 1 0 = 0) {g' : M' ⟶ truncate.obj L'} (hg' : g'.f 0 ≫ L'.d 1 0 = 0)
    (hsq : g ≫ truncate.map b = m ≫ g') :
    tensorTruncateDescRight g hg ≫ truncate.map (tensorHom a b) =
      tensorHom a m ≫ tensorTruncateDescRight g' hg' := by
  refine tensorDesc_naturality fun p q n h => ?_
  have hq : g.f q ≫ b.f (q + 1) = m.f q ≫ g'.f q := by
    simpa only [comp_f, truncate_map_f] using congr_hom hsq q
  rw [truncate_map_f, Category.assoc, ι_tensorHom, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, hq]

/-- Precomposing `ChainComplex.tensorTruncateDescRight g hg` with the tensor product of morphisms
`a : K' ⟶ K` and `m : M' ⟶ M` gives the comparison for `m ≫ g`, followed by the truncation of the
tensor product of `a` and the identity of `L`. -/
@[reassoc]
theorem tensorHom_comp_tensorTruncateDescRight {K' M' : ChainComplex C ℕ} [K'.HasTensor L]
    [K'.HasTensor M'] (a : K' ⟶ K) (m : M' ⟶ M) (g : M ⟶ truncate.obj L)
    (hg : g.f 0 ≫ L.d 1 0 = 0) :
    tensorHom a m ≫ tensorTruncateDescRight g hg =
      tensorTruncateDescRight (m ≫ g) (by rw [comp_f, Category.assoc, hg, comp_zero]) ≫
        truncate.map (tensorHom a (𝟙 L)) :=
  (tensorTruncateDescRight_naturality a (𝟙 L) m _ hg
    (by rw [truncate.map_id, Category.comp_id])).symm

/-- Postcomposing `ChainComplex.tensorTruncateDescRight g hg` with the truncation of the tensor
product of morphisms `a : K ⟶ K'` and `b : L ⟶ L'` gives the tensor product of `a` and the identity
of `M`, followed by the comparison for `g ≫ truncate.map b`. -/
@[reassoc]
theorem tensorTruncateDescRight_comp_truncate_map {K' L' : ChainComplex C ℕ} [K'.HasTensor L']
    [K'.HasTensor M] (a : K ⟶ K') (b : L ⟶ L') (g : M ⟶ truncate.obj L)
    (hg : g.f 0 ≫ L.d 1 0 = 0) :
    tensorTruncateDescRight g hg ≫ truncate.map (tensorHom a b) =
      tensorHom a (𝟙 M) ≫ tensorTruncateDescRight (g ≫ truncate.map b) (by
        rw [comp_f, truncate_map_f, Category.assoc, Hom.comm, reassoc_of% hg, zero_comp]) :=
  tensorTruncateDescRight_naturality a b (𝟙 M) hg _ (Category.id_comp _).symm

end Right

end ChainComplex
