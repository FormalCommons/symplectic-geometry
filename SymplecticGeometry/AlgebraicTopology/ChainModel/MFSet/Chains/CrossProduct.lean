/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Prod

/-!
# The cross product of integer chains of MF-sets

For MF-sets `Y` and `Y'` and spaces `X` and `X'`, the cross product of chains over `ℤ` is the
morphism of complexes `SymplecticGeometry.MFSet.intChainComplexCross` from the tensor product
`Y.intChainComplex X ⊗ Y'.intChainComplex X'` (Mathlib's monoidal structure on
`ChainComplex (ModuleCat ℤ) ℕ`) to the complex of chains `(Y.prod Y').intChainComplex (X × X')` of
the product of MF-sets [Pardon2016, §8.7]. On the summand of degrees `(p, q)` it is the linear map
`SymplecticGeometry.MFSet.intChainsCross`, which sends `[g, z] ⊗ [g', w]` to the product of
generators `g.prod g'` with the product orientation of `z` and `w` (`PLCell.orientationProd`).

That it commutes with the differentials is the Leibniz rule
`SymplecticGeometry.MFSet.intDifferential_intChainsLof_cast_prod`: the differential of the tensor
product of complexes indexed by `ComplexShape.down ℕ` is `d ⊗ 1 + (-1) ^ p • 1 ⊗ d` on the summand
of degrees `(p, q)` (`ComplexShape.ε_down_ℕ`), which is the sign of that rule, so the map on
generators needs no sign.

## Main definitions

* `SymplecticGeometry.MFSet.intChainsCross`: the cross product of chains of degrees `p` and `q`.
* `SymplecticGeometry.MFSet.intChainComplexCross`: the cross product as a morphism of complexes.

## Main results

* `SymplecticGeometry.MFSet.intChainsCross_tmul`: the cross product of two generators.
* `SymplecticGeometry.MFSet.ιTensorObj_intChainComplexCross_f`,
  `SymplecticGeometry.MFSet.intChainComplexCross_f_ιTensorObj_tmul`: the morphism of complexes on
  the summand of degrees `(p, q)`, and on two generators.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace SymplecticGeometry

universe u v

namespace MFSet

variable {Y Y' : MFSet.{u}} {X X' : Type v} [TopologicalSpace X] [TopologicalSpace X']

/-- Two linear maps out of the tensor product of the chains of degree `p` of `Y` and of degree `q`
of `Y'` agree when they agree on the tensor products of elements of the summands of generators. -/
theorem intChains_tensor_hom_ext {M : Type*} [AddCommGroup M] [Module ℤ M] {p q : ℕ}
    {f f' : Y.intChains X p ⊗[ℤ] Y'.intChains X' q →ₗ[ℤ] M}
    (h : ∀ (g : Y.Generator X p) (z : (Y.cell g.idx).orientation ⊤) (g' : Y'.Generator X' q)
      (w : (Y'.cell g'.idx).orientation ⊤),
      f (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w) =
        f' (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w)) :
    f = f' := by
  classical
  refine TensorProduct.ext' fun x y => ?_
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_tmul, map_add, map_add, hx, hx']
  | of g z =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [tmul_add, map_add, map_add, hy, hy']
    | of g' w => simpa [intChainsLof_def, DirectSum.lof_eq_of] using h g z g' w

open scoped Classical in
/-- The **cross product** of chains of degree `p` of `Y` on `X` and of degree `q` of `Y'` on `X'`,
with values in the chains of degree `n = p + q` of `Y.prod Y'` on `X × X'`: it sends `[g, z] ⊗
[g', w]` to the summand of the product of generators `g.prod g'`, read in degree `n`, at the
product orientation of `z` and `w`. -/
def intChainsCross (p q n : ℕ) (h : p + q = n) :
    Y.intChains X p ⊗[ℤ] Y'.intChains X' q →ₗ[ℤ] (Y.prod Y').intChains (X × X') n :=
  DirectSum.toModule ℤ _ _ (fun gg : Y.Generator X p × Y'.Generator X' q =>
      (Y.prod Y').intChainsLof ((gg.1.prod gg.2).cast h) ∘ₗ
        ((Y.cell gg.1.idx).orientationProd (Y'.cell gg.2.idx) ⊤ ⊤).toLinearMap) ∘ₗ
    (TensorProduct.directSum ℤ ℤ (fun g : Y.Generator X p => (Y.cell g.idx).orientation ⊤)
      (fun g' : Y'.Generator X' q => (Y'.cell g'.idx).orientation ⊤)).toLinearMap

open scoped Classical in
/-- `SymplecticGeometry.MFSet.intChainsCross` is the sum, over the pairs of generators, of the
products of generators at the product orientations, read through `TensorProduct.directSum`. -/
theorem intChainsCross_def (p q n : ℕ) (h : p + q = n) :
    intChainsCross (Y := Y) (Y' := Y') (X := X) (X' := X') p q n h =
      DirectSum.toModule ℤ _ _ (fun gg : Y.Generator X p × Y'.Generator X' q =>
          (Y.prod Y').intChainsLof ((gg.1.prod gg.2).cast h) ∘ₗ
            ((Y.cell gg.1.idx).orientationProd (Y'.cell gg.2.idx) ⊤ ⊤).toLinearMap) ∘ₗ
        (TensorProduct.directSum ℤ ℤ (fun g : Y.Generator X p => (Y.cell g.idx).orientation ⊤)
          (fun g' : Y'.Generator X' q => (Y'.cell g'.idx).orientation ⊤)).toLinearMap :=
  (rfl)

/-- The cross product of `[g, z]` and `[g', w]` is the product of generators `g.prod g'`, read
in degree `n`, at the product orientation of `z` and `w`. -/
@[simp]
theorem intChainsCross_tmul {p q n : ℕ} (h : p + q = n) (g : Y.Generator X p)
    (g' : Y'.Generator X' q) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    intChainsCross p q n h (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w) =
      (Y.prod Y').intChainsLof ((g.prod g').cast h)
        ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) := by
  classical
  rw [intChainsCross_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, intChainsLof_def,
    intChainsLof_def, TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof]
  exact LinearMap.comp_apply _ _ _

-- The differential sums over the strata of codimension one of the cells.
attribute [local instance] PLCell.fintypeCodimOne

/-- The cross product of the differential of `[g, z]` with `[g', w]`: the first sum of the Leibniz
rule `SymplecticGeometry.MFSet.intDifferential_intChainsLof_cast_prod`. -/
private theorem intChainsCross_intDifferential_tmul {p q n : ℕ} (h : p + q = n)
    (g : Y.Generator X (p + 1)) (g' : Y'.Generator X' q) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    intChainsCross p q n h (Y.intDifferential X p (Y.intChainsLof g z) ⊗ₜ Y'.intChainsLof g' w) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        (Y.prod Y').intChainsLof
          (((g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property)).prod g').cast
            (g.sub_one_add_eq_of_codimOne s.property (by omega : p + 1 + q = n + 1)))
          ((Y.cell (Y.faceIdx g.idx s.val)).orientationProd (Y'.cell g'.idx) ⊤ ⊤
            (Y.faceCoeff g.idx s.val s.property z ⊗ₜ w)) := by
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_tmul,
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- `g.face s _` is `g.faceAt s _` (`Generator.face_eq_faceAt`), and the casts of the two products
  -- differ only in their proofs, which `rw` cannot reach under the dependent orientation module.
  exact intChainsCross_tmul h (g.face s.val s.property) g' _ w

/-- The cross product of `[g, z]` with the differential of `[g', w]`: the second sum of the
Leibniz rule `SymplecticGeometry.MFSet.intDifferential_intChainsLof_cast_prod`, without its
sign. -/
private theorem intChainsCross_tmul_intDifferential {p q n : ℕ} (h : p + q = n)
    (g : Y.Generator X p) (g' : Y'.Generator X' (q + 1)) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    intChainsCross p q n h (Y.intChainsLof g z ⊗ₜ Y'.intDifferential X' q (Y'.intChainsLof g' w)) =
      ∑ᶠ t : {t : (Y'.cell g'.idx).Idx // (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1},
        (Y.prod Y').intChainsLof
          ((g.prod (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
            (g'.add_sub_one_eq_of_codimOne t.property (by omega : p + (q + 1) = n + 1)))
          ((Y.cell g.idx).orientationProd (Y'.cell (Y'.faceIdx g'.idx t.val)) ⊤ ⊤
            (z ⊗ₜ Y'.faceCoeff g'.idx t.val t.property w)) := by
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, tmul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- As in `intChainsCross_intDifferential_tmul`: the generators agree by `face_eq_faceAt`.
  exact intChainsCross_tmul h g (g'.face t.val t.property) z _

/-- A sum over the strata of codimension one of the cell of a generator of degree zero is zero,
as there are none. -/
private theorem finsum_codimOne_eq_zero {M : Type*} [AddCommMonoid M] (g : Y.Generator X 0)
    (f : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} → M) :
    ∑ᶠ s, f s = 0 :=
  have : IsEmpty {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} :=
    ⟨fun s => by have := g.dim_top; have := s.property; omega⟩
  finsum_of_isEmpty f

section Complex

/-! ### The cross product as a morphism of complexes

Mathlib's monoidal structure on `ModuleCat.{w} ℤ` is defined only for `w = 0`, as `ℤ : Type`, so
here the MF-sets have indices in `Type` and the spaces are in `Type`. -/

variable {Y Y' : MFSet.{0}} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

variable (Y Y' X X') in
/-- The **cross product** of chains of MF-sets over `ℤ`, as a morphism of complexes from the
tensor product of the complexes of chains of `Y` on `X` and of `Y'` on `X'` to the complex of
chains of `Y.prod Y'` on `X × X'`: on the summand of degrees `(p, q)` it is
`SymplecticGeometry.MFSet.intChainsCross`. -/
def intChainComplexCross :
    Y.intChainComplex X ⊗ Y'.intChainComplex X' ⟶ (Y.prod Y').intChainComplex (X × X') where
  f n := HomologicalComplex.mapBifunctorDesc fun p q h =>
    ModuleCat.ofHom (intChainsCross (Y := Y) (Y' := Y') (X := X) (X' := X') p q n h)
  comm' := by
    rintro _ n rfl
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
    have hd : (Y.intChainComplex X ⊗ Y'.intChainComplex X').d (n + 1) n =
        HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor _) (ComplexShape.down ℕ) (n + 1) n +
          HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor _) (ComplexShape.down ℕ)
            (n + 1) n :=
      HomologicalComplex.mapBifunctor.d_eq _ _ _ _ _ _
    -- `erw`: the summands of the tensor product are modules of `Y.intChainComplex X`, which are the
    -- chains `intChains` only by definition (`intChainComplex_X`), so `rw` sees an ill-typed goal;
    -- the same holds below. After `ModuleCat.hom_ext`, `change` states each goal on the chains.
    erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
    rw [← Category.assoc, hd, Preadditive.comp_add, Preadditive.add_comp]
    have h' : p + q = n + 1 := h
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = n := by omega
      rw [ChainComplex.ιTensorObj_D₁_zero, Limits.zero_comp, zero_add,
        ChainComplex.ιTensorObj_D₂_succ, Preadditive.zsmul_comp, Category.assoc]
      erw [HomologicalComplex.ι_mapBifunctorDesc]
      simp only [intChainComplex_d]
      refine ModuleCat.hom_ext (intChains_tensor_hom_ext fun g z g' w => ?_)
      change (Y.prod Y').intDifferential (X × X') q
          (intChainsCross 0 (q + 1) (q + 1) h' (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w)) =
        (-1 : ℤ) ^ 0 • intChainsCross 0 q q (zero_add q)
          (Y.intChainsLof g z ⊗ₜ Y'.intDifferential X' q (Y'.intChainsLof g' w))
      rw [intChainsCross_tmul, intDifferential_intChainsLof_cast_prod,
        intChainsCross_tmul_intDifferential, finsum_codimOne_eq_zero g, zero_add]
    · obtain rfl : p = n := by omega
      rw [ChainComplex.ιTensorObj_D₂_zero, Limits.zero_comp, add_zero,
        ChainComplex.ιTensorObj_D₁_succ, Category.assoc]
      erw [HomologicalComplex.ι_mapBifunctorDesc]
      simp only [intChainComplex_d]
      refine ModuleCat.hom_ext (intChains_tensor_hom_ext fun g z g' w => ?_)
      change (Y.prod Y').intDifferential (X × X') p
          (intChainsCross (p + 1) 0 (p + 1) h' (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w)) =
        intChainsCross p 0 p (add_zero p)
          (Y.intDifferential X p (Y.intChainsLof g z) ⊗ₜ Y'.intChainsLof g' w)
      rw [intChainsCross_tmul, intDifferential_intChainsLof_cast_prod,
        intChainsCross_intDifferential_tmul, finsum_codimOne_eq_zero g', smul_zero, add_zero]
    · rw [ChainComplex.ιTensorObj_D₁_succ, ChainComplex.ιTensorObj_D₂_succ, Category.assoc,
        Preadditive.zsmul_comp, Category.assoc]
      erw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc]
      simp only [intChainComplex_d]
      refine ModuleCat.hom_ext (intChains_tensor_hom_ext fun g z g' w => ?_)
      change (Y.prod Y').intDifferential (X × X') n
          (intChainsCross (p + 1) (q + 1) (n + 1) h'
            (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w)) =
        intChainsCross p (q + 1) n (by omega)
            (Y.intDifferential X p (Y.intChainsLof g z) ⊗ₜ Y'.intChainsLof g' w) +
          (-1 : ℤ) ^ (p + 1) • intChainsCross (p + 1) q n (by omega)
            (Y.intChainsLof g z ⊗ₜ Y'.intDifferential X' q (Y'.intChainsLof g' w))
      rw [intChainsCross_tmul, intDifferential_intChainsLof_cast_prod,
        intChainsCross_intDifferential_tmul, intChainsCross_tmul_intDifferential]

/-- On the summand of degrees `(p, q)` of the tensor product, the cross product of complexes is
the cross product of chains `SymplecticGeometry.MFSet.intChainsCross`. -/
@[reassoc]
theorem ιTensorObj_intChainComplexCross_f (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.intChainComplex X) (Y'.intChainComplex X') p q n h ≫
        (intChainComplexCross Y Y' X X').f n =
      ModuleCat.ofHom (intChainsCross p q n h) := by
  rw [intChainComplexCross]
  exact HomologicalComplex.ι_mapBifunctorDesc (K₁ := Y.intChainComplex X)
    (K₂ := Y'.intChainComplex X') (F := curriedTensor _) (c := ComplexShape.down ℕ) _ _ _ _

/-- The cross product of complexes sends the element `[g, z] ⊗ [g', w]` of the summand of degrees
`(p, q)` of the tensor product to the product of generators `g.prod g'`, read in degree `n`, at
the product orientation of `z` and `w`. -/
theorem intChainComplexCross_f_ιTensorObj_tmul {p q n : ℕ} (h : p + q = n) (g : Y.Generator X p)
    (g' : Y'.Generator X' q) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    ((intChainComplexCross Y Y' X X').f n).hom
        ((HomologicalComplex.ιTensorObj (Y.intChainComplex X) (Y'.intChainComplex X') p q n h).hom
          (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w)) =
      (Y.prod Y').intChainsLof ((g.prod g').cast h)
        ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) :=
  (congrArg (fun φ => φ.hom (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w))
    (ιTensorObj_intChainComplexCross_f p q n h)).trans (intChainsCross_tmul h g g' z w)

end Complex

end MFSet

end SymplecticGeometry

end
