/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Augment
public import SymplecticGeometry.Algebra.Homology.Monoidal.TensorDesc
import Mathlib.Tactic.Ring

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
`ChainComplex.tensorDesc`, and the Leibniz rule is checked on the two parts of the differential of
the tensor product with Tau Ceti's `ChainComplex.ιTensorObj_D₁_succ`,
`ChainComplex.ιTensorObj_D₂_succ`, `ChainComplex.ιTensorObj_D₁_zero` and
`ChainComplex.ιTensorObj_D₂_zero`, as in the proof of `ChainComplex.tensorDesc`.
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
      rw [truncate_obj_d, mapBifunctor.d_eq, Preadditive.zsmul_comp, Category.assoc,
        Preadditive.comp_add, ιTensorObj_D₁_succ, ιTensorObj_D₂_succ, Preadditive.comp_add,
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
      rw [truncate_obj_d, mapBifunctor.d_eq, Preadditive.zsmul_comp, Category.assoc,
        Preadditive.comp_add, ιTensorObj_D₁_succ, ιTensorObj_D₂_succ, Preadditive.comp_add,
        ← comp_whiskerRight_assoc, hf, h0, zero_comp, zero_add,
        Preadditive.comp_zsmul]
      simp only [Preadditive.comp_zsmul, smul_smul, whisker_exchange_assoc]
      rw [show (-1 : ℤ) ^ q = (-1) ^ (q + 1) * (-1) ^ (0 + 1) by ring]
      -- The two sides differ only in writing `K.X (0 + 1)` as `(truncate.obj K).X 0`.
      rfl)
    (fun p n h => by
      obtain rfl : p = n := by omega
      have hc := f.comm (p + 1) p
      rw [truncate_obj_d] at hc
      rw [truncate_obj_d, mapBifunctor.d_eq, Preadditive.zsmul_comp, Category.assoc,
        Preadditive.comp_add, ιTensorObj_D₁_succ, ιTensorObj_D₂_zero, add_zero,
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
      rw [truncate_obj_d, mapBifunctor.d_eq, Category.assoc, Preadditive.comp_add,
        ιTensorObj_D₁_succ, ιTensorObj_D₂_succ, Preadditive.comp_add, ← whisker_exchange_assoc,
        Preadditive.comp_zsmul, ← whiskerLeft_comp_assoc, hc, whiskerLeft_comp_assoc]
      -- The two sides differ only in writing `L.X (q + 1 + 1)` as `(truncate.obj L).X (q + 1)`.
      rfl)
    (fun q n h => by
      obtain rfl : q = n := by omega
      have hc := g.comm (q + 1) q
      rw [truncate_obj_d] at hc
      rw [truncate_obj_d, mapBifunctor.d_eq, Category.assoc, Preadditive.comp_add,
        ιTensorObj_D₁_zero, ιTensorObj_D₂_succ, zero_add, pow_zero, one_smul,
        ← whiskerLeft_comp_assoc, hc, whiskerLeft_comp_assoc])
    (fun p n h => by
      -- Left whiskering by `K.X (p + 1)` is the image under `(curriedTensor C).obj (K.X (p + 1))`,
      -- which is additive.
      have h0 : K.X (p + 1) ◁ (0 : M.X 0 ⟶ L.X 0) = 0 :=
        ((curriedTensor C).obj (K.X (p + 1))).map_zero _ _
      rw [truncate_obj_d, mapBifunctor.d_eq, Category.assoc, Preadditive.comp_add,
        ιTensorObj_D₁_succ, ιTensorObj_D₂_succ, Preadditive.comp_add, ← whisker_exchange_assoc,
        Preadditive.comp_zsmul, ← whiskerLeft_comp_assoc, hg, h0, zero_comp,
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

end Right

end ChainComplex
