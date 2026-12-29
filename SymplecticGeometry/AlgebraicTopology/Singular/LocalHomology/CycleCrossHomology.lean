/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CrossAt
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CycleCross

/-!
# The cross product with a relative cycle on local homology

Let `c : 𝟙_ C ⟶ C_b(X, X ∖ T; R₀)` be a relative cycle of degree `b`, with class
`[c] ∈ H_b(X, X ∖ T; R₀)`, and let `μ : R₀ ⊗ R ⟶ R` be a map of coefficients. This file computes
on homology the cross product with `c` of `SymplecticGeometry.localChainCycleCross` and of
`SymplecticGeometry.localChainKPresheafCycleCross`: it is `(-1)^(b n)` times the cross product
with `[c]`

`H_n(Y, Y ∖ S; R) ⟶ H_(n+b)(X × Y, X × Y ∖ T × S; R)`,  `x ↦ (-1)^(b n) μ_*([c] × x)`,

that is, Tau Ceti's homology cross product `HomologicalComplex.homologyCross` of the relative
chain complexes followed by the map induced by `SymplecticGeometry.localChainCross`. For
`R₀ = R` this is the library's cross product of local homology
`SymplecticGeometry.localHomologyMulCross`
(`SymplecticGeometry.homologyCross_comp_homologyMap_localChainCross`).

* For the chain map `SymplecticGeometry.localChainCycleCross`, the homology of its target in
  degree `n` is read as `H_(n+b)(X × Y, X × Y ∖ T × S; R)` through Mathlib's
  `HomologicalComplex.restrictionHomologyIso`, in the degrees where it applies (`n ≥ 1`, or
  `b = 0`): `SymplecticGeometry.homologyMap_localChainCycleCross_comp_restrictionHomologyIso_hom`
  and `SymplecticGeometry.homologyMap_localChainCycleCross_comp_restrictionHomologyIso_hom_eq`.
  This is the library's `ChainComplex.homologyMap_cycleTensor_comp_restrictionHomologyIso_hom`,
  followed by the map induced by the cross product of chains.
* For the morphism of K-presheaves `SymplecticGeometry.localChainKPresheafCycleCross`, the
  cohomology of both sides in a cochain degree `i = p - k` is read as local homology through
  `TauCeti.localChainKPresheafHomologyIsoOf`, as `H_k(Y, Y ∖ Z K; R)` and
  `H_(k+b)(X × Y, X × Y ∖ T × Z K; R)`, in every degree:
  `SymplecticGeometry.localChainKPresheafCycleCross_homologyMap_app` and
  `SymplecticGeometry.localChainKPresheafCycleCross_homologyMap_app_eq`.

Both rest on the form on cycles,
`SymplecticGeometry.iCycles_localChainCycleCross_f_comp_restrictionXIso_hom`: on a relative cycle
`x` of degree `n`, the cross product with `c` is `(-1)^(b n)` times the cycle `μ_*(c × x)`.

## Main results

* `SymplecticGeometry.homologyMap_localChainCycleCross_comp_restrictionHomologyIso_hom_eq`: the
  cross product with a relative cycle, on homology, is `(-1)^(b n)` times the cross product of
  local homology with its class.
* `SymplecticGeometry.localChainKPresheafCycleCross_homologyMap_app_eq`: the same for the morphism
  of K-presheaves of relative chains.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti TopologicalSpace

universe u

namespace SymplecticGeometry

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a multiplication `μ : R ⊗ R ⟶ R` of the coefficients, the homology cross product of the
relative chain complexes followed by the map induced by the cross product of relative chains
`SymplecticGeometry.localChainCross` is the cross product of local homology
`SymplecticGeometry.localHomologyMulCross`. -/
theorem homologyCross_comp_homologyMap_localChainCross {R : C} (μ : R ⊗ R ⟶ R) (T : Set X)
    (S : Set Y) (p q n : ℕ) (h : p + q = n) :
    homologyCross (localChainComplex R T) (localChainComplex R S) p q n h ≫
        homologyMap (localChainCross μ T S) n =
      localHomologyMulCross μ T S p q n h := by
  rw [localHomologyMulCross_def, TopCat.singularHomologyCrossRelPair_def, localChainCross_def,
    TopPair.shufflePairMap_def, homologyMap_comp, homologyMap_comp, Category.assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    TopPair.singularHomologyCoefficientMap_def]

variable {R₀ R : C} (μ : R₀ ⊗ R ⟶ R) {T : Set X} {b : ℕ}
  (c : 𝟙_ C ⟶ (localChainComplex R₀ T).X b) (hc : ∀ j, c ≫ (localChainComplex R₀ T).d b j = 0)

omit [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)] in
/-- **The cross product with a relative cycle on cycles.** On a relative cycle `x` of degree `n`
of `(Y, Y ∖ S)`, the component of `SymplecticGeometry.localChainCycleCross` in degree `n`, read in
the chains of degree `n + b`, is `(-1)^(b n)` times the cycle `μ_*(c × x)`: the tensor product of
cycles of `c` with `x`, followed by the cross product of relative chains. -/
@[reassoc]
lemma iCycles_localChainCycleCross_f_comp_restrictionXIso_hom (S : Set Y) (n : ℕ) :
    (localChainComplex R S).iCycles n ≫ (localChainCycleCross μ c hc S).f n ≫
        ((localChainComplex R (T ×ˢ S)).restrictionXIso _
          (ComplexShape.embeddingDownAdd_f b n)).hom =
      ((-1 : ℤ) ^ (b * n)) • ((λ_ _).inv ≫
        ((localChainComplex R₀ T).liftCycles c _ rfl (hc _) ▷ _) ≫
        cyclesCross _ _ b n (n + b) (Nat.add_comm b n) ≫
        cyclesMap (localChainCross μ T S) (n + b) ≫
        (localChainComplex R (T ×ˢ S)).iCycles (n + b)) := by
  simp only [localChainCycleCross_def, comp_f,
    restrictionMap_f' _ _ (ComplexShape.embeddingDownAdd_f b n), Category.assoc, Iso.inv_hom_id,
    Category.comp_id, cyclesMap_i]
  -- `K ⊗ L` and `tensorObj K L` agree only up to unfolding, so `rw` does not see the lemma
  refine (ChainComplex.iCycles_cycleTensor_f_comp_restrictionXIso_hom_assoc _ _ c hc n _).trans ?_
  rw [Preadditive.zsmul_comp]
  simp only [Category.assoc]
  -- the cycles of `K ⊗ L` are, by definition, those of `tensorObj K L`
  rfl

/-- **The cross product with a relative cycle on homology.** The map induced on homology in degree
`n` by `SymplecticGeometry.localChainCycleCross`, read in `H_(n+b)(X × Y, X × Y ∖ T × S; R)`
through `HomologicalComplex.restrictionHomologyIso`, is `(-1)^(b n)` times the homology cross
product with the class `[c]` of `c`, followed by the map induced by the cross product of relative
chains. The hypotheses on `k` and `k'` say that the degree after `n`, raised by `b`, is the degree
after `n + b`, which holds for `n ≥ 1`, and for `b = 0`. -/
theorem homologyMap_localChainCycleCross_comp_restrictionHomologyIso_hom (S : Set Y) (n k : ℕ)
    (hk : (ComplexShape.down ℕ).next n = k) {k' : ℕ}
    (hk' : (ComplexShape.embeddingDownAdd b).f k = k')
    (hk'' : (ComplexShape.down ℕ).next (n + b) = k') :
    homologyMap (localChainCycleCross μ c hc S) n ≫
        ((localChainComplex R (T ×ˢ S)).restrictionHomologyIso _ (n + 1) n k (by simp) hk
          (ComplexShape.embeddingDownAdd_f b (n + 1)) (ComplexShape.embeddingDownAdd_f b n) hk'
          (by simp; omega) hk'').hom =
      ((-1 : ℤ) ^ (b * n)) • ((λ_ _).inv ≫
        (((localChainComplex R₀ T).liftCycles c _ rfl (hc _) ≫
          (localChainComplex R₀ T).homologyπ b) ▷ _) ≫
        homologyCross _ _ b n (n + b) (Nat.add_comm b n) ≫
        homologyMap (localChainCross μ T S) (n + b)) := by
  rw [localChainCycleCross_def, homologyMap_comp, Category.assoc,
    restrictionHomologyIso_hom_naturality, ← Category.assoc]
  -- `K ⊗ L` and `tensorObj K L` agree only up to unfolding, so `rw` does not see the lemma
  refine (congrArg (· ≫ _) (ChainComplex.homologyMap_cycleTensor_comp_restrictionHomologyIso_hom
    _ _ c hc n k hk hk' hk'')).trans ?_
  rw [Preadditive.zsmul_comp]
  simp only [Category.assoc]

/-- **The cross product with a relative cycle on homology**, for coefficients `R` with a
multiplication `μ : R ⊗ R ⟶ R`: the map induced on homology in degree `n` by
`SymplecticGeometry.localChainCycleCross`, read in `H_(n+b)(X × Y, X × Y ∖ T × S; R)` through
`HomologicalComplex.restrictionHomologyIso`, is `x ↦ (-1)^(b n) [c] × x`, for the cross product
of local homology `SymplecticGeometry.localHomologyMulCross`. The hypotheses on `k` and `k'` hold
for `n ≥ 1`, and for `b = 0`. -/
theorem homologyMap_localChainCycleCross_comp_restrictionHomologyIso_hom_eq (μ : R ⊗ R ⟶ R)
    (c : 𝟙_ C ⟶ (localChainComplex R T).X b) (hc : ∀ j, c ≫ (localChainComplex R T).d b j = 0)
    (S : Set Y) (n k : ℕ) (hk : (ComplexShape.down ℕ).next n = k) {k' : ℕ}
    (hk' : (ComplexShape.embeddingDownAdd b).f k = k')
    (hk'' : (ComplexShape.down ℕ).next (n + b) = k') :
    homologyMap (localChainCycleCross μ c hc S) n ≫
        ((localChainComplex R (T ×ˢ S)).restrictionHomologyIso _ (n + 1) n k (by simp) hk
          (ComplexShape.embeddingDownAdd_f b (n + 1)) (ComplexShape.embeddingDownAdd_f b n) hk'
          (by simp; omega) hk'').hom =
      ((-1 : ℤ) ^ (b * n)) • ((λ_ _).inv ≫
        (((localChainComplex R T).liftCycles c _ rfl (hc _) ≫
          (localChainComplex R T).homologyπ b) ▷ _) ≫
        localHomologyMulCross μ T S b n (n + b) (Nat.add_comm b n)) := by
  rw [homologyMap_localChainCycleCross_comp_restrictionHomologyIso_hom μ c hc S n k hk hk' hk'',
    homologyCross_comp_homologyMap_localChainCross]

section KPresheaf

variable {W : TopCat.{u}}

/-- A step of `SymplecticGeometry.localChainKPresheafCycleCross_homologyMap_app`, stated on the
extended chain complexes, whose objects the K-presheaves give only after unfolding. -/
private lemma homologyMap_descExtend_localChainCycleCrossRestriction (Z : Compacts W →o Set Y)
    (p : ℤ) (K : (Compacts W)ᵒᵖ) (k : ℕ) {i : ℤ} (hi : p - k = i)
    (hi' : b + p - (k + b : ℕ) = i) :
    ((localChainComplex R (Z K.unop)).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hi).inv ≫
        homologyMap ((ComplexShape.embeddingUpIntLE p).descExtend _
          (hasDesc_localChainCycleCrossRestriction μ c hc (Z K.unop) p)) i ≫
        ((localChainComplex R (T ×ˢ Z K.unop)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE (b + p)) hi').hom =
      ((-1 : ℤ) ^ (b * k)) • ((λ_ _).inv ≫
        (((localChainComplex R₀ T).liftCycles c _ rfl (hc _) ≫
          (localChainComplex R₀ T).homologyπ b) ▷ _) ≫
        homologyCross _ _ b k (k + b) (Nat.add_comm b k) ≫
        homologyMap (localChainCross μ T (Z K.unop)) (k + b)) := by
  -- stated in the type of the target along `T ×ˢ Z K`, which the component's lemma gives along
  -- `prodSupportOf T Z`, equal by unfolding
  have hf : ((ComplexShape.embeddingUpIntLE p).descExtend _
      (hasDesc_localChainCycleCrossRestriction μ c hc (Z K.unop) p)).f i =
      ((localChainComplex R (Z K.unop)).extendXIso _ hi).hom ≫
        (((-1 : ℤ) ^ (b * k)) • ((λ_ _).inv ≫ (c ▷ _) ≫
          ιTensorObj _ _ b k (k + b) (Nat.add_comm b k) ≫
          (localChainCross μ T (Z K.unop)).f (k + b))) ≫
        ((localChainComplex R (T ×ˢ Z K.unop)).extendXIso _ hi').inv :=
    (congrArg (fun φ ↦ φ.f i) (localChainKPresheafCycleCross_app μ c hc Z p K)).symm.trans
      (localChainKPresheafCycleCross_app_f μ c hc Z p K hi hi')
  have key : ((localChainComplex R (Z K.unop)).extendCyclesIso _ hi).inv ≫
      cyclesMap ((ComplexShape.embeddingUpIntLE p).descExtend _
        (hasDesc_localChainCycleCrossRestriction μ c hc (Z K.unop) p)) i ≫
        ((localChainComplex R (T ×ˢ Z K.unop)).extendCyclesIso _ hi').hom =
      ((-1 : ℤ) ^ (b * k)) • ((λ_ _).inv ≫
        ((localChainComplex R₀ T).liftCycles c _ rfl (hc _) ▷ _) ≫
        cyclesCross _ _ b k (k + b) (Nat.add_comm b k) ≫
        cyclesMap (localChainCross μ T (Z K.unop)) (k + b)) := by
    rw [← cancel_mono ((localChainComplex R (T ×ˢ Z K.unop)).iCycles (k + b))]
    simp only [Category.assoc, extendCyclesIso_hom_iCycles, cyclesMap_i_assoc,
      extendCyclesIso_inv_iCycles_assoc]
    rw [hf]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Iso.inv_hom_id, Category.comp_id]
    rw [← Preadditive.comp_zsmul, ← localChainCycleCross_f_comp_restrictionXIso_hom μ c hc,
      iCycles_localChainCycleCross_f_comp_restrictionXIso_hom]
  rw [← cancel_epi ((localChainComplex R (Z K.unop)).homologyπ k),
    homologyπ_extendHomologyIso_inv_assoc, homologyπ_naturality_assoc,
    homologyπ_extendHomologyIso_hom, reassoc_of% key, Preadditive.comp_zsmul,
    HomologicalComplex.homologyπ_leftUnitor_inv_whiskerRight_homologyCross_assoc,
    homologyπ_naturality, Preadditive.zsmul_comp]
  simp only [Category.assoc]


/-- **The cross product with a relative cycle on the cohomology of K-presheaves.** In the cochain
degree `i = p - k`, the map induced on cohomology by
`SymplecticGeometry.localChainKPresheafCycleCross` at a compact set `K`, read through
`TauCeti.localChainKPresheafHomologyIsoOf` as a map
`H_k(Y, Y ∖ Z K; R) ⟶ H_(k+b)(X × Y, X × Y ∖ T × Z K; R)`, is `(-1)^(b k)` times the homology
cross product with the class `[c]` of `c`, followed by the map induced by the cross product of
relative chains. -/
theorem localChainKPresheafCycleCross_homologyMap_app (Z : Compacts W →o Set Y) (p : ℤ)
    (K : (Compacts W)ᵒᵖ) (k : ℕ) {i : ℤ} (hi : p - k = i) (hi' : b + p - (k + b : ℕ) = i) :
    (localChainKPresheafHomologyIsoOf R Z p k hi).inv.app K ≫
        homologyMap ((localChainKPresheafCycleCross μ c hc Z p).app K) i ≫
        (localChainKPresheafHomologyIsoOf R (prodSupportOf T Z) (b + p) (k + b) hi').hom.app K =
      ((-1 : ℤ) ^ (b * k)) • ((λ_ _).inv ≫
        (((localChainComplex R₀ T).liftCycles c _ rfl (hc _) ≫
          (localChainComplex R₀ T).homologyπ b) ▷ _) ≫
        homologyCross _ _ b k (k + b) (Nat.add_comm b k) ≫
        homologyMap (localChainCross μ T (Z K.unop)) (k + b)) :=
  -- the objects of the K-presheaves are the extended chain complexes only after unfolding
    (congrArg₂ (· ≫ ·) (localChainKPresheafHomologyIsoOf_inv_app R Z p k hi K)
      (congrArg₂ (fun φ g ↦ homologyMap φ i ≫ g) (localChainKPresheafCycleCross_app μ c hc Z p K)
        (localChainKPresheafHomologyIsoOf_hom_app R (prodSupportOf T Z) (b + p) (k + b) hi'
          K))).trans
    (homologyMap_descExtend_localChainCycleCrossRestriction μ c hc Z p K k hi hi')

/-- **The cross product with a relative cycle on the cohomology of K-presheaves**, for
coefficients `R` with a multiplication `μ : R ⊗ R ⟶ R`: in the cochain degree `i = p - k`, the
map induced on cohomology by `SymplecticGeometry.localChainKPresheafCycleCross` at a compact set
`K`, read through `TauCeti.localChainKPresheafHomologyIsoOf` as a map
`H_k(Y, Y ∖ Z K; R) ⟶ H_(k+b)(X × Y, X × Y ∖ T × Z K; R)`, is `x ↦ (-1)^(b k) [c] × x`, for the
cross product of local homology `SymplecticGeometry.localHomologyMulCross`. -/
theorem localChainKPresheafCycleCross_homologyMap_app_eq (μ : R ⊗ R ⟶ R)
    (c : 𝟙_ C ⟶ (localChainComplex R T).X b) (hc : ∀ j, c ≫ (localChainComplex R T).d b j = 0)
    (Z : Compacts W →o Set Y) (p : ℤ) (K : (Compacts W)ᵒᵖ) (k : ℕ) {i : ℤ} (hi : p - k = i)
    (hi' : b + p - (k + b : ℕ) = i) :
    (localChainKPresheafHomologyIsoOf R Z p k hi).inv.app K ≫
        homologyMap ((localChainKPresheafCycleCross μ c hc Z p).app K) i ≫
        (localChainKPresheafHomologyIsoOf R (prodSupportOf T Z) (b + p) (k + b) hi').hom.app K =
      ((-1 : ℤ) ^ (b * k)) • ((λ_ _).inv ≫
        (((localChainComplex R T).liftCycles c _ rfl (hc _) ≫
          (localChainComplex R T).homologyπ b) ▷ _) ≫
        localHomologyMulCross μ T (Z K.unop) b k (k + b) (Nat.add_comm b k)) := by
  rw [localChainKPresheafCycleCross_homologyMap_app μ c hc Z p K k hi hi',
    homologyCross_comp_homologyMap_localChainCross]

end KPresheaf

end SymplecticGeometry
