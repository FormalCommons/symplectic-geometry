/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber

/-!
# Models for three factors of simplicial chains

This file gives the two halves of the method of acyclic models for the triple tensor products
`(C(K; R) ⊗ C(L; S)) ⊗ C(M; T)` of simplicial chains, in the form of Tau Ceti's two-factor
statements of `TauCeti/AlgebraicTopology/SimplicialSet/EilenbergZilber.lean`.

The source is free on models, as in `SSet.tensorChainComplexHomotopy`: the summand of a triple of
simplices `x`, `y`, `z` of dimensions `p`, `q`, `r` is the image of the summand of the triple of
top simplices of `Δ[p]`, `Δ[q]` and `Δ[r]` under the maps classifying `x`, `y` and `z`.  So a
natural family of maps out of the triple tensor product is determined by its values on these
models (`SSet.ιTripleTensorChainComplex_comp_eq_model`, with
`SSet.tripleTensorChainComplex_X_hom_ext`).  The chain-level associativity of the shuffle map,
`SSet.shuffle_assoc` in `SimplicialSet/ShuffleAssoc.lean`, is proved this way.

The target is acyclic on models, as in `SSet.prodChainComplexHomotopy`: on the simplicial chains
of `(Δ[p] × Δ[q]) × Δ[r]`, the cone from the vertex `((0, 0), 0)`
(`SSet.stdSimplex.tripleProdConeChain`) is a contracting homotopy in positive degrees
(`SSet.stdSimplex.tripleProdConeChain_d`).  This cone is the cone `SSet.stdSimplex.prodCone` of
Tau Ceti on the first two factors together with the cone `SSet.stdSimplex.cone` on the third; the
product `Δ[p] × Δ[q]` is not a standard simplex, so the existing cone
`SSet.stdSimplex.prodConeChain` does not apply to the triple product as it stands.  The triple
shuffle chain `SSet.tripleShuffleChain` of `SimplicialSet/TripleShuffleChain.lean` is built from
this cone.

The proofs adapt those of the auxiliary lemmas of Tau Ceti's `SSet.tensorChainComplexHomotopy`,
and the cone and its boundary formula adapt Tau Ceti's `SSet.stdSimplex.prodConeChain` and
`SSet.stdSimplex.prodConeChain_d`, and its naturality in the coefficient object
(`SSet.stdSimplex.tripleProdConeChain_chainComplexFunctor_map_app_f`) adapts
`SSet.stdSimplex.prodConeChain_chainComplexFunctor_map_app_f`.  Maps out of the triple tensor
products of chain groups are described as in Tau Ceti's `SSet.tensorChainComplexXDesc`.

## Main definitions and results

* `SSet.stdSimplex.tripleProdConeChain`: the cone from `((0, 0), 0)` on the simplicial chains of
  `(Δ[a] × Δ[b]) × Δ[c]`, with `SSet.stdSimplex.tripleProdConeChain_d` its boundary formula.
* `SSet.tripleTensorChainComplexXDesc`: the morphism out of
  `(Cₚ(K; R) ⊗ C_q(L; S)) ⊗ C_r(M; T)` given on the summand of each triple of simplices, with
  `SSet.tripleTensorChainComplexX_hom_ext`.
* `SSet.ιTripleTensorChainComplex`: the summand of a triple of simplices in the chains of degree `n`
  of `(C(K; R) ⊗ C(L; S)) ⊗ C(M; T)`, with the extensionality lemma
  `SSet.tripleTensorChainComplex_X_hom_ext`.
* `SSet.ιTripleTensorChainComplex_comp_eq_model`: a natural family of maps out of the triple
  tensor product is determined by its values on the models.

## References

* [S. Eilenberg and S. Mac Lane, *Acyclic models*][EilenbergMacLane1953Acyclic],
  Amer. J. Math. 75 (1953).
* [C. Weibel, *An Introduction to Homological Algebra*][Weibel1994], Section 8.6.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial HomologicalComplex

universe w v u

namespace SSet

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace stdSimplex

/-- The cone from the vertex `((0, 0), 0)` on a simplex of the product `(Δ[a] ⊗ Δ[b]) ⊗ Δ[c]`:
the cone `SSet.stdSimplex.prodCone` on the first two components and the cone
`SSet.stdSimplex.cone` on the third. -/
def tripleProdCone {a b c m : ℕ} (x : (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]) _⦋m⦌) :
    (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]) _⦋m + 1⦌ :=
  (prodCone x.1, cone x.2)

lemma tripleProdCone_def {a b c m : ℕ} (x : (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]) _⦋m⦌) :
    tripleProdCone x = (prodCone x.1, cone x.2) :=
  (rfl)

/-- The zeroth face of the cone on a simplex `x` of `(Δ[a] ⊗ Δ[b]) ⊗ Δ[c]` is `x`. -/
lemma δ_zero_tripleProdCone {a b c m : ℕ} (x : (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]) _⦋m⦌) :
    (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).δ 0 (tripleProdCone x) = x :=
  Prod.ext (δ_zero_prodCone _) (δ_zero_cone _)

/-- The `(i + 1)`-st face of the cone on a simplex `x` of `(Δ[a] ⊗ Δ[b]) ⊗ Δ[c]` is the cone on
the `i`-th face of `x`. -/
lemma δ_succ_tripleProdCone {a b c m : ℕ} (x : (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]) _⦋m + 1⦌)
    (i : Fin (m + 2)) :
    (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).δ i.succ (tripleProdCone x) =
      tripleProdCone ((((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).δ i x) :=
  Prod.ext (δ_succ_prodCone _ _) (δ_succ_cone _ _)

section Chain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

variable (a b c : ℕ) (T : C)

/-- The cone from the vertex `((0, 0), 0)`, as a map raising the degree of the simplicial chains of
`(Δ[a] ⊗ Δ[b]) ⊗ Δ[c]` by one.  It is a contracting homotopy in positive degrees
(`SSet.stdSimplex.tripleProdConeChain_d`). -/
def tripleProdConeChain (m : ℕ) :
    ((((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).chainComplex T).X m ⟶
      ((((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).chainComplex T).X (m + 1) :=
  Cofan.IsColimit.desc (isColimitChainComplexXCofan _ T m) fun x ↦
    (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).ιChainComplex (tripleProdCone x)

@[reassoc (attr := simp)]
lemma ιChainComplex_tripleProdConeChain {m : ℕ}
    (x : (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]) _⦋m⦌) :
    (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).ιChainComplex (R := T) x ≫ tripleProdConeChain a b c T m =
      (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).ιChainComplex (tripleProdCone x) :=
  Cofan.IsColimit.fac _ _ x

/-- The cone on the simplicial chains of `(Δ[a] ⊗ Δ[b]) ⊗ Δ[c]` is a contracting homotopy in
positive degrees: `∂ (c ∘ σ) = σ - c ∘ ∂ σ` for a chain `σ` of positive degree. -/
lemma tripleProdConeChain_d (m : ℕ) :
    tripleProdConeChain a b c T (m + 1) ≫
        ((((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).chainComplex T).d (m + 1 + 1) (m + 1) =
      𝟙 _ - ((((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c]).chainComplex T).d (m + 1) m ≫
        tripleProdConeChain a b c T m := by
  ext x
  simp only [ιChainComplex_tripleProdConeChain_assoc, ιChainComplex_d, Preadditive.comp_sub,
    Category.comp_id, ιChainComplex_d_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
    ιChainComplex_tripleProdConeChain]
  rw [Fin.sum_univ_succ, δ_zero_tripleProdCone, Fin.val_zero, pow_zero, one_smul]
  simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg, δ_succ_tripleProdCone]

variable {T} in
/-- The cone on the simplicial chains of `(Δ[a] ⊗ Δ[b]) ⊗ Δ[c]` is natural in the coefficient
object. -/
@[reassoc]
lemma tripleProdConeChain_chainComplexFunctor_map_app_f {T' : C} (u : T ⟶ T') (m : ℕ) :
    tripleProdConeChain a b c T m ≫
        (((chainComplexFunctor C).map u).app (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c])).f (m + 1) =
      (((chainComplexFunctor C).map u).app (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c])).f m ≫
        tripleProdConeChain a b c T' m := by
  ext x
  rw [ιChainComplex_tripleProdConeChain_assoc, SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, ιChainComplex_tripleProdConeChain]

end Chain

end stdSimplex

section TripleTensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  {K L M : SSet.{w}} {R S T A : C} {p q r : ℕ}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft R)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft (R ⊗ S))]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]

/-- The morphism out of `(Cₚ(K; R) ⊗ C_q(L; S)) ⊗ C_r(M; T)` given by a morphism
`φ x y z : (R ⊗ S) ⊗ T ⟶ A` for each `p`-simplex `x` of `K`, `q`-simplex `y` of `L` and
`r`-simplex `z` of `M` (`SSet.ιChainComplex_tensorHom_tensorHom_tripleTensorChainComplexXDesc`).
When tensoring preserves coproducts, `(Cₚ(K; R) ⊗ C_q(L; S)) ⊗ C_r(M; T)` is the coproduct of one
copy of `(R ⊗ S) ⊗ T` for each such triple. -/
def tripleTensorChainComplexXDesc (φ : K _⦋p⦌ → L _⦋q⦌ → M _⦋r⦌ → ((R ⊗ S) ⊗ T ⟶ A)) :
    ((K.chainComplex R).X p ⊗ (L.chainComplex S).X q) ⊗ (M.chainComplex T).X r ⟶ A :=
  Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit
    (tensorRight ((L.chainComplex S).X q) ⋙ tensorRight ((M.chainComplex T).X r)) _ _
      (K.isColimitChainComplexXCofan R p)) fun x ↦
    Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit
      (tensorLeft R ⋙ tensorRight ((M.chainComplex T).X r)) _ _
        (L.isColimitChainComplexXCofan S q)) fun y ↦
      Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit (tensorLeft (R ⊗ S)) _ _
        (M.isColimitChainComplexXCofan T r)) (φ x y)

/-- The morphism `SSet.tripleTensorChainComplexXDesc φ` on the summand of a triple of simplices
`(x, y, z)` is `φ x y z`. -/
@[reassoc]
lemma ιChainComplex_tensorHom_tensorHom_tripleTensorChainComplexXDesc
    (φ : K _⦋p⦌ → L _⦋q⦌ → M _⦋r⦌ → ((R ⊗ S) ⊗ T ⟶ A)) (x : K _⦋p⦌) (y : L _⦋q⦌)
    (z : M _⦋r⦌) :
    ((K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ⊗ₘ M.ιChainComplex z) ≫
        tripleTensorChainComplexXDesc φ = φ x y z := by
  have h₁ := Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit
    (tensorRight ((L.chainComplex S).X q) ⋙ tensorRight ((M.chainComplex T).X r)) _ _
      (K.isColimitChainComplexXCofan R p)) (fun x ↦
    Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit
      (tensorLeft R ⋙ tensorRight ((M.chainComplex T).X r)) _ _
        (L.isColimitChainComplexXCofan S q)) fun y ↦
      Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit (tensorLeft (R ⊗ S)) _ _
        (M.isColimitChainComplexXCofan T r)) (φ x y)) x
  have h₂ := Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit
      (tensorLeft R ⋙ tensorRight ((M.chainComplex T).X r)) _ _
        (L.isColimitChainComplexXCofan S q)) (fun y ↦
      Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit (tensorLeft (R ⊗ S)) _ _
        (M.isColimitChainComplexXCofan T r)) (φ x y)) y
  have h₃ := Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit (tensorLeft (R ⊗ S)) _ _
        (M.isColimitChainComplexXCofan T r)) (φ x y) z
  simp only [cofan_mk_inj, Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app,
    curriedTensor_obj_map] at h₁ h₂ h₃
  rw [tensorHom_def', tensorHom_def', comp_whiskerRight, Category.assoc, Category.assoc,
    tripleTensorChainComplexXDesc, h₁, h₂, h₃]

/-- Morphisms out of `(Cₚ(K; R) ⊗ C_q(L; S)) ⊗ C_r(M; T)` are determined on the summands of
triples of simplices. -/
lemma tripleTensorChainComplexX_hom_ext
    {f g : ((K.chainComplex R).X p ⊗ (L.chainComplex S).X q) ⊗ (M.chainComplex T).X r ⟶ A}
    (h : ∀ (x : K _⦋p⦌) (y : L _⦋q⦌) (z : M _⦋r⦌),
      ((K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ⊗ₘ M.ιChainComplex z) ≫ f =
        ((K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ⊗ₘ M.ιChainComplex z) ≫ g) :
    f = g := by
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit
    (tensorRight ((L.chainComplex S).X q) ⋙ tensorRight ((M.chainComplex T).X r)) _ _
      (K.isColimitChainComplexXCofan R p)) _ _ fun x ↦ Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (tensorLeft R ⋙ tensorRight ((M.chainComplex T).X r)) _ _
      (L.isColimitChainComplexXCofan S q)) _ _ fun y ↦ Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (tensorLeft (R ⊗ S)) _ _
      (M.isColimitChainComplexXCofan T r)) _ _ fun z ↦ ?_
  simpa [tensorHom_def', comp_whiskerRight] using h x y z

omit [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft R)] in
/-- Maps out of `Cₘ(K; R) ⊗ T` are determined on the summands of the `m`-simplices of `K`. -/
lemma chainComplexX_whiskerRight_hom_ext {B : C} {m : ℕ}
    {f g : (K.chainComplex R).X m ⊗ T ⟶ B}
    (H : ∀ x : K _⦋m⦌, (K.ιChainComplex x ▷ T) ≫ f = (K.ιChainComplex x ▷ T) ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (tensorRight T) _ _
    (K.isColimitChainComplexXCofan R m)) _ _ fun x ↦ by simpa using H x

omit [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft (R ⊗ S))]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)] in
/-- Maps out of `R ⊗ Cₘ(K; S)` are determined on the summands of the `m`-simplices of `K`. -/
lemma chainComplexX_whiskerLeft_hom_ext {B : C} {m : ℕ}
    {f g : R ⊗ (K.chainComplex S).X m ⟶ B}
    (H : ∀ x : K _⦋m⦌, (R ◁ K.ιChainComplex x) ≫ f = (R ◁ K.ιChainComplex x) ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (tensorLeft R) _ _
    (K.isColimitChainComplexXCofan S m)) _ _ fun x ↦ by simpa using H x

end TripleTensor

section TripleTensorModels

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T U : C}

/-- The inclusion of the summand `(R ⊗ S) ⊗ T` of a triple of simplices `(x, y, z)` of
dimensions `p`, `q` and `r`, with `p + q + r = n`, into the chains of degree `n` of
`(C(K; R) ⊗ C(L; S)) ⊗ C(M; T)`.  These inclusions determine maps out of that object
(`SSet.tripleTensorChainComplex_X_hom_ext`). -/
def ιTripleTensorChainComplex {K L M : SSet.{w}} {p q r : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌)
    (z : M _⦋r⦌) (n : ℕ) (h : p + q + r = n) :
    (R ⊗ S) ⊗ T ⟶ ((K.chainComplex R ⊗ L.chainComplex S) ⊗ M.chainComplex T).X n :=
  ((K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ⊗ₘ M.ιChainComplex z) ≫
    (ιTensorObj _ _ p q (p + q) rfl ▷ _) ≫
      ιTensorObj (K.chainComplex R ⊗ L.chainComplex S) (M.chainComplex T) (p + q) r n h

lemma ιTripleTensorChainComplex_def {K L M : SSet.{w}} {p q r : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌)
    (z : M _⦋r⦌) (n : ℕ) (h : p + q + r = n) :
    ιTripleTensorChainComplex (R := R) (S := S) (T := T) x y z n h =
      ((K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ⊗ₘ M.ιChainComplex z) ≫
        (ιTensorObj _ _ p q (p + q) rfl ▷ _) ≫
          ιTensorObj (K.chainComplex R ⊗ L.chainComplex S) (M.chainComplex T) (p + q) r n h :=
  (rfl)

/-- The tensor product of the chain maps of `f`, `g` and `h'` sends the summand of a triple of
simplices `(x, y, z)` to the summand of `(f x, g y, h' z)`. -/
@[reassoc]
lemma ιTripleTensorChainComplex_tensorHom_f {K K' L L' M M' : SSet.{w}} (f : K ⟶ K') (g : L ⟶ L')
    (h' : M ⟶ M') {p q r : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌) (z : M _⦋r⦌) (n : ℕ)
    (h : p + q + r = n) :
    ιTripleTensorChainComplex (R := R) (S := S) (T := T) x y z n h ≫
        ((chainComplexMap f R ⊗ₘ chainComplexMap g S) ⊗ₘ chainComplexMap h' T).f n =
      ιTripleTensorChainComplex (f.app _ x) (g.app _ y) (h'.app _ z) n h := by
  rw [ιTripleTensorChainComplex_def, ιTripleTensorChainComplex_def, Category.assoc, Category.assoc,
    tensorHom_eq_mapBifunctorMap (f₁ := chainComplexMap f R ⊗ₘ chainComplexMap g S),
    HomologicalComplex.ι_tensorHom, whiskerRight_comp_tensorHom_assoc,
    tensorHom_eq_mapBifunctorMap (f₁ := chainComplexMap f R),
    HomologicalComplex.ι_tensorHom,
    ← tensorHom_comp_whiskerRight_assoc, ← Category.assoc, ← Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ι_chainComplexMap_f, ι_chainComplexMap_f,
    ι_chainComplexMap_f, Category.assoc]

/-- The summand of a triple of simplices `(x, y, z)` is the image of the summand of the triple of
top simplices of the models `Δ[p]`, `Δ[q]` and `Δ[r]` under the maps classifying `x`, `y`
and `z`. -/
private lemma ιTripleTensorChainComplex_eq_model {K L M : SSet.{w}} {p q r : ℕ} (x : K _⦋p⦌)
    (y : L _⦋q⦌) (z : M _⦋r⦌) (n : ℕ) (h : p + q + r = n) :
    ιTripleTensorChainComplex (R := R) (S := S) (T := T) x y z n h =
      ιTripleTensorChainComplex (yonedaEquiv (𝟙 Δ[p])) (yonedaEquiv (𝟙 Δ[q]))
          (yonedaEquiv (𝟙 Δ[r])) n h ≫
        ((chainComplexMap (yonedaEquiv.symm x) R ⊗ₘ chainComplexMap (yonedaEquiv.symm y) S) ⊗ₘ
          chainComplexMap (yonedaEquiv.symm z) T).f n := by
  rw [ιTripleTensorChainComplex_tensorHom_f, yonedaEquiv_symm_app_id, yonedaEquiv_symm_app_id,
    yonedaEquiv_symm_app_id]

/-- A natural family of maps out of `(C(K; R) ⊗ C(L; S)) ⊗ C(M; T)` is determined by its values on
the models: on the summand of a triple of simplices `(x, y, z)` it is the image of its value on
the triple of top simplices of `Δ[p]`, `Δ[q]` and `Δ[r]` under the map classifying
`((x, y), z)`. -/
lemma ιTripleTensorChainComplex_comp_eq_model {n m : ℕ}
    (u : ∀ K L M : SSet.{w}, ((K.chainComplex R ⊗ L.chainComplex S) ⊗ M.chainComplex T).X n ⟶
      (((K ⊗ L) ⊗ M).chainComplex U).X m)
    (hu : ∀ ⦃K K' L L' M M' : SSet.{w}⦄ (f : K ⟶ K') (g : L ⟶ L') (h' : M ⟶ M'),
      ((chainComplexMap f R ⊗ₘ chainComplexMap g S) ⊗ₘ chainComplexMap h' T).f n ≫ u K' L' M' =
        u K L M ≫ (chainComplexMap ((f ⊗ₘ g) ⊗ₘ h') U).f m)
    {K L M : SSet.{w}} {p q r : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌) (z : M _⦋r⦌) (h : p + q + r = n) :
    ιTripleTensorChainComplex x y z n h ≫ u K L M =
      ιTripleTensorChainComplex (yonedaEquiv (𝟙 Δ[p])) (yonedaEquiv (𝟙 Δ[q]))
          (yonedaEquiv (𝟙 Δ[r])) n h ≫ u _ _ _ ≫
        (chainComplexMap ((yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) ⊗ₘ yonedaEquiv.symm z) U).f
          m := by
  rw [ιTripleTensorChainComplex_eq_model, Category.assoc, hu]

variable [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft R)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft (R ⊗ S))]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)] in
/-- Morphisms out of the chains of degree `n` of `(C(K; R) ⊗ C(L; S)) ⊗ C(M; T)` are equal if
they agree on the summand `SSet.ιTripleTensorChainComplex` of each triple of simplices whose
dimensions add up to `n`. -/
lemma tripleTensorChainComplex_X_hom_ext {K L M : SSet.{w}} {n : ℕ} {A : C}
    {f g : ((K.chainComplex R ⊗ L.chainComplex S) ⊗ M.chainComplex T).X n ⟶ A}
    (H : ∀ (p q r : ℕ) (h : p + q + r = n) (x : K _⦋p⦌) (y : L _⦋q⦌) (z : M _⦋r⦌),
      ιTripleTensorChainComplex x y z n h ≫ f = ιTripleTensorChainComplex x y z n h ≫ g) :
    f = g := by
  refine mapBifunctor₁₂.hom_ext fun p q r h ↦ tripleTensorChainComplexX_hom_ext fun x y z ↦ ?_
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p + q) n rfl h]
  simpa only [ιTripleTensorChainComplex_def, Category.assoc] using H p q r h x y z

end TripleTensorModels

end SSet

end
