/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Morphisms out of a tensor product of chain complexes, from the Leibniz rule

For chain complexes `K`, `L` and `M` indexed by `ℕ` in a preadditive monoidal category whose
tensor product is additive in each variable, a family of maps
`φ p q n h : K.X p ⊗ L.X q ⟶ M.X n`, one for each `p + q = n`, is a morphism of complexes
from the tensor product `HomologicalComplex.tensorObj K L` to `M` as soon as it satisfies the
Leibniz rule `d (φ (x ⊗ y)) = φ (d x ⊗ y) + (-1) ^ p φ (x ⊗ d y)` for `x` of degree `p`, with the
Koszul sign of Mathlib's tensor product of complexes. The rule is stated in three cases: both
degrees positive, and one of them `0`, where the differential of that factor does not appear
(`ChainComplex.tensorDesc`). On the summand of degrees `(p, q)` the morphism is `φ p q n h`
(`ChainComplex.ιTensorObj_tensorDesc_f`). When the complexes form Mathlib's monoidal category,
`HomologicalComplex.tensorObj K L` is their tensor product `K ⊗ L`, so the construction gives
morphisms `K ⊗ L ⟶ M`.

The construction is natural (`ChainComplex.tensorDesc_naturality`): for morphisms of complexes
`a : K ⟶ K'`, `b : L ⟶ L'` and `c : M ⟶ M'`, if the families `φ` and `ψ` commute with `c` and
`a.f p ⊗ₘ b.f q` on each summand, then the morphism built from `φ` followed by `c` is the tensor
product of `a` and `b` followed by the morphism built from `ψ`.

For complexes of modules over a commutative ring `R`, `ChainComplex.linearTensorDesc` takes the
maps as `R`-linear maps `φ p q n h : K.X p ⊗[R] L.X q →ₗ[R] M.X n` and the Leibniz rule as
equations of linear maps, with `LinearMap.rTensor` and `LinearMap.lTensor` of the differentials
in place of the whiskerings. Its summands and its naturality are
`ChainComplex.ιTensorObj_linearTensorDesc_f` and `ChainComplex.linearTensorDesc_naturality`, the
latter with the square of linear maps `(c.f n).hom ∘ₗ φ = ψ ∘ₗ TensorProduct.map (a.f p).hom
(b.f q).hom` on each summand.

For morphisms out of a triple tensor product `(X ⊗ Y) ⊗ Z` of homological complexes of any
shape with tensor signs, `HomologicalComplex.tensor_tensor_hom_ext` reduces an equation to the
summands `(X.X p ⊗ Y.X q) ⊗ Z.X r`, and `HomologicalComplex.eq_associator_hom_comp` reduces an
associativity statement `f = (α_ X Y Z).hom ≫ g` to the identity on those summands that the
associator of the three objects gives, through Tau Ceti's `HomologicalComplex.ι_ι_associator_hom`.

The morphism is built summand by summand by `HomologicalComplex.mapBifunctorDesc`, and the check
of the differentials splits the differential of the tensor product into its two parts
`HomologicalComplex.mapBifunctor.D₁` and `HomologicalComplex.mapBifunctor.D₂`, computed on a
summand by Tau Ceti's `ChainComplex.ιTensorObj_D₁_succ`, `ChainComplex.ιTensorObj_D₂_succ`,
`ChainComplex.ιTensorObj_D₁_zero` and `ChainComplex.ιTensorObj_D₂_zero`. This is the argument of
the proof that Tau Ceti's `cubicalCrossProduct`
(`TauCeti/AlgebraicTopology/Singular/Cubical/CrossProduct/Complex.lean`) commutes with the
differentials, for any family satisfying the Leibniz rule. The proof of naturality is that of
Tau Ceti's `cubicalCrossProduct_naturality` (same file), for any two such families.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {K L M : ChainComplex C ℕ} [K.HasTensor L]

/-- The morphism of complexes from the tensor product of the chain complexes `K` and `L` to `M`
that is `φ p q n h : K.X p ⊗ L.X q ⟶ M.X n` on the summand of degrees `(p, q)`, given that the
maps `φ` satisfy the Leibniz rule with the Koszul sign `(-1) ^ p`: `hφ` when both degrees are
positive, `hφ₀` when the first degree is `0` and `hφ₀'` when the second one is. -/
def tensorDesc (φ : ∀ p q n, p + q = n → (K.X p ⊗ L.X q ⟶ M.X n))
    (hφ : ∀ p q n (h : p + 1 + (q + 1) = n + 1),
      φ (p + 1) (q + 1) (n + 1) h ≫ M.d (n + 1) n =
        (K.d (p + 1) p ▷ L.X (q + 1)) ≫ φ p (q + 1) n (by omega) +
          ((-1 : ℤ) ^ (p + 1)) • (K.X (p + 1) ◁ L.d (q + 1) q) ≫ φ (p + 1) q n (by omega))
    (hφ₀ : ∀ q n (h : 0 + (q + 1) = n + 1),
      φ 0 (q + 1) (n + 1) h ≫ M.d (n + 1) n = (K.X 0 ◁ L.d (q + 1) q) ≫ φ 0 q n (by omega))
    (hφ₀' : ∀ p n (h : p + 1 + 0 = n + 1),
      φ (p + 1) 0 (n + 1) h ≫ M.d (n + 1) n = (K.d (p + 1) p ▷ L.X 0) ≫ φ p 0 n (by omega)) :
    tensorObj K L ⟶ M where
  f n := mapBifunctorDesc fun p q h => φ p q n h
  comm' := by
    rintro _ n rfl
    refine mapBifunctor.hom_ext fun p q h => ?_
    have hd : (tensorObj K L).d (n + 1) n =
        mapBifunctor.D₁ K L (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n +
          mapBifunctor.D₂ K L (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n :=
      mapBifunctor.d_eq _ _ _ _ _ _
    have h' : p + q = n + 1 := h
    rw [ι_mapBifunctorDesc_assoc, hd, Preadditive.add_comp, Preadditive.comp_add]
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = n := by omega
      rw [ιTensorObj_D₁_zero_assoc, zero_comp, zero_add, ιTensorObj_D₂_succ_assoc, pow_zero,
        one_smul, Category.assoc, ι_mapBifunctorDesc]
      exact hφ₀ q q h'
    · obtain rfl : p = n := by omega
      rw [ιTensorObj_D₂_zero_assoc, zero_comp, add_zero, ιTensorObj_D₁_succ_assoc,
        ι_mapBifunctorDesc]
      exact hφ₀' p p h'
    · rw [ιTensorObj_D₁_succ_assoc, ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp,
        Category.assoc, ι_mapBifunctorDesc, ι_mapBifunctorDesc]
      exact hφ p q n h'

/-- On the summand of degrees `(p, q)` of the tensor product, `ChainComplex.tensorDesc` is the
map `φ p q n h`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_tensorDesc_f (φ : ∀ p q n, p + q = n → (K.X p ⊗ L.X q ⟶ M.X n))
    (hφ : ∀ p q n (h : p + 1 + (q + 1) = n + 1),
      φ (p + 1) (q + 1) (n + 1) h ≫ M.d (n + 1) n =
        (K.d (p + 1) p ▷ L.X (q + 1)) ≫ φ p (q + 1) n (by omega) +
          ((-1 : ℤ) ^ (p + 1)) • (K.X (p + 1) ◁ L.d (q + 1) q) ≫ φ (p + 1) q n (by omega))
    (hφ₀ : ∀ q n (h : 0 + (q + 1) = n + 1),
      φ 0 (q + 1) (n + 1) h ≫ M.d (n + 1) n = (K.X 0 ◁ L.d (q + 1) q) ≫ φ 0 q n (by omega))
    (hφ₀' : ∀ p n (h : p + 1 + 0 = n + 1),
      φ (p + 1) 0 (n + 1) h ≫ M.d (n + 1) n = (K.d (p + 1) p ▷ L.X 0) ≫ φ p 0 n (by omega))
    (p q n : ℕ) (h : p + q = n) :
    ιTensorObj K L p q n h ≫ (tensorDesc φ hφ hφ₀ hφ₀').f n = φ p q n h := by
  rw [tensorDesc]
  dsimp only
  rw [ι_mapBifunctorDesc]

/-- **Naturality of `ChainComplex.tensorDesc`**: for morphisms of complexes `a : K ⟶ K'`,
`b : L ⟶ L'` and `c : M ⟶ M'`, if the families `φ` and `ψ` satisfy
`φ p q n h ≫ c.f n = (a.f p ⊗ₘ b.f q) ≫ ψ p q n h` on every summand, then the morphism built from
`φ` followed by `c` is the tensor product of `a` and `b` followed by the morphism built from
`ψ`. -/
@[reassoc]
theorem tensorDesc_naturality {K' L' M' : ChainComplex C ℕ} [K'.HasTensor L'] {a : K ⟶ K'}
    {b : L ⟶ L'} {c : M ⟶ M'} {φ : ∀ p q n, p + q = n → (K.X p ⊗ L.X q ⟶ M.X n)}
    {hφ : ∀ p q n (h : p + 1 + (q + 1) = n + 1),
      φ (p + 1) (q + 1) (n + 1) h ≫ M.d (n + 1) n =
        (K.d (p + 1) p ▷ L.X (q + 1)) ≫ φ p (q + 1) n (by omega) +
          ((-1 : ℤ) ^ (p + 1)) • (K.X (p + 1) ◁ L.d (q + 1) q) ≫ φ (p + 1) q n (by omega)}
    {hφ₀ : ∀ q n (h : 0 + (q + 1) = n + 1),
      φ 0 (q + 1) (n + 1) h ≫ M.d (n + 1) n = (K.X 0 ◁ L.d (q + 1) q) ≫ φ 0 q n (by omega)}
    {hφ₀' : ∀ p n (h : p + 1 + 0 = n + 1),
      φ (p + 1) 0 (n + 1) h ≫ M.d (n + 1) n = (K.d (p + 1) p ▷ L.X 0) ≫ φ p 0 n (by omega)}
    {ψ : ∀ p q n, p + q = n → (K'.X p ⊗ L'.X q ⟶ M'.X n)}
    {hψ : ∀ p q n (h : p + 1 + (q + 1) = n + 1),
      ψ (p + 1) (q + 1) (n + 1) h ≫ M'.d (n + 1) n =
        (K'.d (p + 1) p ▷ L'.X (q + 1)) ≫ ψ p (q + 1) n (by omega) +
          ((-1 : ℤ) ^ (p + 1)) • (K'.X (p + 1) ◁ L'.d (q + 1) q) ≫ ψ (p + 1) q n (by omega)}
    {hψ₀ : ∀ q n (h : 0 + (q + 1) = n + 1),
      ψ 0 (q + 1) (n + 1) h ≫ M'.d (n + 1) n = (K'.X 0 ◁ L'.d (q + 1) q) ≫ ψ 0 q n (by omega)}
    {hψ₀' : ∀ p n (h : p + 1 + 0 = n + 1),
      ψ (p + 1) 0 (n + 1) h ≫ M'.d (n + 1) n = (K'.d (p + 1) p ▷ L'.X 0) ≫ ψ p 0 n (by omega)}
    (hsq : ∀ p q n (h : p + q = n), φ p q n h ≫ c.f n = (a.f p ⊗ₘ b.f q) ≫ ψ p q n h) :
    tensorDesc φ hφ hφ₀ hφ₀' ≫ c = tensorHom a b ≫ tensorDesc ψ hψ hψ₀ hψ₀' := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q h => ?_
  rw [comp_f, comp_f, ιTensorObj_tensorDesc_f_assoc, ι_tensorHom_assoc, ιTensorObj_tensorDesc_f]
  exact hsq p q n h

section ModuleCat

universe u

open TensorProduct

variable {R : Type u} [CommRing R] {K L M : ChainComplex (ModuleCat.{u} R) ℕ} [K.HasTensor L]

/-- The morphism of complexes of `R`-modules from the tensor product of `K` and `L` to `M` that
is the linear map `φ p q n h : K.X p ⊗[R] L.X q →ₗ[R] M.X n` on the summand of degrees `(p, q)`,
given that the maps `φ` satisfy the Leibniz rule with the Koszul sign `(-1) ^ p`, stated as
equations of linear maps: `hφ` when both degrees are positive, `hφ₀` when the first degree is `0`
and `hφ₀'` when the second one is. It is `ChainComplex.tensorDesc` of the maps `φ` read as
morphisms of `ModuleCat R`. -/
def linearTensorDesc (φ : ∀ p q n, p + q = n → (K.X p ⊗[R] L.X q →ₗ[R] M.X n))
    (hφ : ∀ p q n (h : p + 1 + (q + 1) = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ (p + 1) (q + 1) (n + 1) h =
        φ p (q + 1) n (by omega) ∘ₗ (K.d (p + 1) p).hom.rTensor (L.X (q + 1)) +
          (-1 : ℤ) ^ (p + 1) • φ (p + 1) q n (by omega) ∘ₗ
            (L.d (q + 1) q).hom.lTensor (K.X (p + 1)))
    (hφ₀ : ∀ q n (h : 0 + (q + 1) = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ 0 (q + 1) (n + 1) h =
        φ 0 q n (by omega) ∘ₗ (L.d (q + 1) q).hom.lTensor (K.X 0))
    (hφ₀' : ∀ p n (h : p + 1 + 0 = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ (p + 1) 0 (n + 1) h =
        φ p 0 n (by omega) ∘ₗ (K.d (p + 1) p).hom.rTensor (L.X 0)) :
    tensorObj K L ⟶ M :=
  tensorDesc (fun p q n h => ModuleCat.ofHom (φ p q n h))
    (fun p q n h => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_zsmul, ModuleCat.hom_comp,
        ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_whiskerLeft, ModuleCat.hom_whiskerRight]
      exact hφ p q n h))
    (fun q n h => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_whiskerLeft]
      exact hφ₀ q n h))
    (fun p n h => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_whiskerRight]
      exact hφ₀' p n h))

/-- On the summand of degrees `(p, q)` of the tensor product, `ChainComplex.linearTensorDesc` is
the linear map `φ p q n h`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_linearTensorDesc_f (φ : ∀ p q n, p + q = n → (K.X p ⊗[R] L.X q →ₗ[R] M.X n))
    (hφ : ∀ p q n (h : p + 1 + (q + 1) = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ (p + 1) (q + 1) (n + 1) h =
        φ p (q + 1) n (by omega) ∘ₗ (K.d (p + 1) p).hom.rTensor (L.X (q + 1)) +
          (-1 : ℤ) ^ (p + 1) • φ (p + 1) q n (by omega) ∘ₗ
            (L.d (q + 1) q).hom.lTensor (K.X (p + 1)))
    (hφ₀ : ∀ q n (h : 0 + (q + 1) = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ 0 (q + 1) (n + 1) h =
        φ 0 q n (by omega) ∘ₗ (L.d (q + 1) q).hom.lTensor (K.X 0))
    (hφ₀' : ∀ p n (h : p + 1 + 0 = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ (p + 1) 0 (n + 1) h =
        φ p 0 n (by omega) ∘ₗ (K.d (p + 1) p).hom.rTensor (L.X 0))
    (p q n : ℕ) (h : p + q = n) :
    ιTensorObj K L p q n h ≫ (linearTensorDesc φ hφ hφ₀ hφ₀').f n =
      ModuleCat.ofHom (φ p q n h) := by
  rw [linearTensorDesc, ιTensorObj_tensorDesc_f]

/-- **Naturality of `ChainComplex.linearTensorDesc`**: for morphisms of complexes of `R`-modules
`a : K ⟶ K'`, `b : L ⟶ L'` and `c : M ⟶ M'`, if the families of linear maps `φ` and `ψ` satisfy
`(c.f n).hom ∘ₗ φ p q n h = ψ p q n h ∘ₗ TensorProduct.map (a.f p).hom (b.f q).hom` on every
summand, then the morphism built from `φ` followed by `c` is the tensor product of `a` and `b`
followed by the morphism built from `ψ`. -/
@[reassoc]
theorem linearTensorDesc_naturality {K' L' M' : ChainComplex (ModuleCat.{u} R) ℕ}
    [K'.HasTensor L'] {a : K ⟶ K'} {b : L ⟶ L'} {c : M ⟶ M'}
    {φ : ∀ p q n, p + q = n → (K.X p ⊗[R] L.X q →ₗ[R] M.X n)}
    {hφ : ∀ p q n (h : p + 1 + (q + 1) = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ (p + 1) (q + 1) (n + 1) h =
        φ p (q + 1) n (by omega) ∘ₗ (K.d (p + 1) p).hom.rTensor (L.X (q + 1)) +
          (-1 : ℤ) ^ (p + 1) • φ (p + 1) q n (by omega) ∘ₗ
            (L.d (q + 1) q).hom.lTensor (K.X (p + 1))}
    {hφ₀ : ∀ q n (h : 0 + (q + 1) = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ 0 (q + 1) (n + 1) h =
        φ 0 q n (by omega) ∘ₗ (L.d (q + 1) q).hom.lTensor (K.X 0)}
    {hφ₀' : ∀ p n (h : p + 1 + 0 = n + 1),
      (M.d (n + 1) n).hom ∘ₗ φ (p + 1) 0 (n + 1) h =
        φ p 0 n (by omega) ∘ₗ (K.d (p + 1) p).hom.rTensor (L.X 0)}
    {ψ : ∀ p q n, p + q = n → (K'.X p ⊗[R] L'.X q →ₗ[R] M'.X n)}
    {hψ : ∀ p q n (h : p + 1 + (q + 1) = n + 1),
      (M'.d (n + 1) n).hom ∘ₗ ψ (p + 1) (q + 1) (n + 1) h =
        ψ p (q + 1) n (by omega) ∘ₗ (K'.d (p + 1) p).hom.rTensor (L'.X (q + 1)) +
          (-1 : ℤ) ^ (p + 1) • ψ (p + 1) q n (by omega) ∘ₗ
            (L'.d (q + 1) q).hom.lTensor (K'.X (p + 1))}
    {hψ₀ : ∀ q n (h : 0 + (q + 1) = n + 1),
      (M'.d (n + 1) n).hom ∘ₗ ψ 0 (q + 1) (n + 1) h =
        ψ 0 q n (by omega) ∘ₗ (L'.d (q + 1) q).hom.lTensor (K'.X 0)}
    {hψ₀' : ∀ p n (h : p + 1 + 0 = n + 1),
      (M'.d (n + 1) n).hom ∘ₗ ψ (p + 1) 0 (n + 1) h =
        ψ p 0 n (by omega) ∘ₗ (K'.d (p + 1) p).hom.rTensor (L'.X 0)}
    (hsq : ∀ p q n (h : p + q = n),
      (c.f n).hom ∘ₗ φ p q n h = ψ p q n h ∘ₗ TensorProduct.map (a.f p).hom (b.f q).hom) :
    linearTensorDesc φ hφ hφ₀ hφ₀' ≫ c = tensorHom a b ≫ linearTensorDesc ψ hψ hψ₀ hψ₀' := by
  rw [linearTensorDesc, linearTensorDesc]
  refine tensorDesc_naturality fun p q n h => ModuleCat.hom_ext ?_
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_tensorHom]
  exact hsq p q n h

end ModuleCat

end ChainComplex

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

-- Mathlib's monoidal structure assumes that tensoring preserves the empty colimit; here this
-- follows from the zero object and the additivity of the tensor product, as in Tau Ceti's
-- `TauCeti/Algebra/Homology/Monoidal/Summand.lean`.
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ X₁ X₂ : GradedObject I C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- Two morphisms of homological complexes out of `(X ⊗ Y) ⊗ Z` are equal once they agree on
every summand `(X.X p ⊗ Y.X q) ⊗ Z.X r`, included through `HomologicalComplex.ιTensorObj` twice. -/
theorem tensor_tensor_hom_ext {X Y Z A : HomologicalComplex C c} {f g : (X ⊗ Y) ⊗ Z ⟶ A}
    (h : ∀ p q r j (h : p + q + r = j),
      (ιTensorObj X Y p q (p + q) rfl ▷ Z.X r) ≫ ιTensorObj (X ⊗ Y) Z (p + q) r j h ≫ f.f j =
        (ιTensorObj X Y p q (p + q) rfl ▷ Z.X r) ≫ ιTensorObj (X ⊗ Y) Z (p + q) r j h ≫ g.f j) :
    f = g := by
  ext j : 1
  refine mapBifunctor₁₂.hom_ext fun p q r hj => ?_
  have hj' : p + q + r = j := hj
  rw [mapBifunctor₁₂.ι_eq_whiskerRight X Y Z p q r (p + q) j rfl hj', Category.assoc,
    Category.assoc]
  exact h p q r j hj'

/-- A morphism `f` out of `(X ⊗ Y) ⊗ Z` is the associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` followed
by a morphism `g` out of `X ⊗ (Y ⊗ Z)` once, in all degrees `p`, `q` and `r`, `f` on the summand
`(X.X p ⊗ Y.X q) ⊗ Z.X r` is the associator of the three objects followed by `g` on the summand
`X.X p ⊗ (Y.X q ⊗ Z.X r)`. This reduces an associativity statement for morphisms out of a triple
tensor product of complexes to an identity on homogeneous summands. -/
theorem eq_associator_hom_comp {X Y Z A : HomologicalComplex C c} {f : (X ⊗ Y) ⊗ Z ⟶ A}
    {g : X ⊗ (Y ⊗ Z) ⟶ A}
    (h : ∀ p q r j (h : p + q + r = j),
      (ιTensorObj X Y p q (p + q) rfl ▷ Z.X r) ≫ ιTensorObj (X ⊗ Y) Z (p + q) r j h ≫ f.f j =
        (α_ (X.X p) (Y.X q) (Z.X r)).hom ≫ (X.X p ◁ ιTensorObj Y Z q r (q + r) rfl) ≫
          ιTensorObj X (Y ⊗ Z) p (q + r) j ((add_assoc p q r).symm.trans h) ≫ g.f j) :
    f = (α_ X Y Z).hom ≫ g :=
  tensor_tensor_hom_ext fun p q r j hj => by
    rw [h p q r j hj, comp_f, ι_ι_associator_hom_assoc X Y Z p q r (p + q) (q + r) j rfl rfl hj
      ((add_assoc p q r).symm.trans hj)]

end HomologicalComplex

end
