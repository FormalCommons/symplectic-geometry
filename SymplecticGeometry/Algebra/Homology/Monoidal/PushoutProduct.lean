/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import SymplecticGeometry.CategoryTheory.Monoidal.PushoutProduct
public import TauCeti.Algebra.Homology.Monoidal.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import SymplecticGeometry.Algebra.Homology.Monoidal.Projective

/-!
# Pushout-products of degreewise monomorphisms of complexes with projective cokernels

Let `S₁ = (A ⟶ B ⟶ Q)` and `S₂ = (X ⟶ Y ⟶ Q')` be short complexes of homological complexes whose
images in each degree split; the splittings need not commute with the differentials. For a
pushout `P` of `S₁.f ▷ X` and `A ◁ S₂.f`, the short complex `P ⟶ B ⊗ Y ⟶ Q ⊗ Q'` of
`CategoryTheory.ShortComplex.pushoutProduct` then splits in each degree
(`HomologicalComplex.pushoutProductEvalSplitting`). In degree `n`, the retraction and the section
are, on each summand `B.X p ⊗ Y.X q` and `Q.X p ⊗ Q'.X q` with `p + q = n`, the maps that
`CategoryTheory.ShortComplex.Splitting.pushoutProduct` builds from the splittings in degrees `p`
and `q`.

## Main definitions

* `HomologicalComplex.pushoutProductEvalSplitting`: the splitting in degree `n` described above.
* `HomologicalComplex.pushoutProductCokernelEvalSplitting`: for morphisms `f` and `g` that are
  monomorphisms with projective cokernels in each degree, the splitting in degree `n` of the short
  complex whose maps are `(Arrow.mk f □ Arrow.mk g).hom` and `cokernel.π f ⊗ₘ cokernel.π g`.

## Main results

* `HomologicalComplex.mono_pushoutProduct_hom_f`: in an abelian monoidal category whose tensor
  product is additive in each variable, if `f : A ⟶ B` and `g : X ⟶ Y` are morphisms of
  complexes that are monomorphisms with projective cokernels in each degree, then their
  pushout-product `(Arrow.mk f □ Arrow.mk g).hom` is a monomorphism in each degree.
* `HomologicalComplex.cokernelPushoutProductHomFIso`: its cokernel in degree `n` is the degree
  `n` part of `cokernel f ⊗ cokernel g`.
* `HomologicalComplex.projective_cokernel_pushoutProduct_hom_f`: for complexes of modules over a
  commutative ring, that cokernel is projective in each degree.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §7.4, where the
  statement for complexes of modules is used without proof.
* [M. Hovey, *Model categories*][Hovey1999], §4.2, for the pushout-product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace HomologicalComplex

section Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasPushouts C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

-- Mathlib's monoidal structure on complexes assumes that tensoring preserves the empty colimit;
-- this follows from the zero object and the additivity of the tensor product.
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  {S₁ S₂ : ShortComplex (HomologicalComplex C c)}
  (s₁ : ∀ p, (S₁.map (eval C c p)).Splitting) (s₂ : ∀ q, (S₂.map (eval C c q)).Splitting)
  (sq : (curriedTensor (HomologicalComplex C c)).PushoutObjObj S₁.f S₂.f) (n : I)

-- The splittings `s₁ p` and `s₂ q` have the objects of `S₁.map (eval C c p)` and
-- `S₂.map (eval C c q)`, such as `(S₁.map (eval C c p)).X₂`, which are `S₁.X₂.X p` only up to
-- unfolding; the `show`s below state the type of each summand so that `+` can add them.
/-- In degree `n`, the retraction of the pushout-product: on the summand `B.X p ⊗ Y.X q` it is
`(r₁ ▷ Y.X q) ≫ inr + ((g₁ ≫ s₁) ⊗ₘ r₂) ≫ inl`, for the splittings `(r₁, s₁)` of `S₁` in degree
`p` and `(r₂, s₂)` of `S₂` in degree `q`. -/
private def pushoutProductEvalR : (S₁.X₂ ⊗ S₂.X₂).X n ⟶ sq.pt.X n :=
  mapBifunctorDesc fun p q h ↦
    (show S₁.X₂.X p ⊗ S₂.X₂.X q ⟶ sq.pt.X n from
      ((s₁ p).r ▷ S₂.X₂.X q) ≫ ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n) +
    (show S₁.X₂.X p ⊗ S₂.X₂.X q ⟶ sq.pt.X n from
      ((S₁.g.f p ≫ (s₁ p).s) ⊗ₘ (s₂ q).r) ≫ ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n)

/-- In degree `n`, the section of `S₁.g ⊗ₘ S₂.g`: on the summand `Q.X p ⊗ Q'.X q` it is
`s₁ ⊗ₘ s₂`. -/
private def pushoutProductEvalS : (S₁.X₃ ⊗ S₂.X₃).X n ⟶ (S₁.X₂ ⊗ S₂.X₂).X n :=
  mapBifunctorDesc fun p q h ↦
    (show S₁.X₃.X p ⊗ S₂.X₃.X q ⟶ S₁.X₂.X p ⊗ S₂.X₂.X q from (s₁ p).s ⊗ₘ (s₂ q).s) ≫
      ιTensorObj S₁.X₂ S₂.X₂ p q n h

omit [HasPushouts C] in
@[reassoc]
private lemma ι_pushoutProductEvalR (p q : I) (h : p + q = n) :
    ιTensorObj S₁.X₂ S₂.X₂ p q n h ≫ pushoutProductEvalR s₁ s₂ sq n =
      (show S₁.X₂.X p ⊗ S₂.X₂.X q ⟶ sq.pt.X n from
        ((s₁ p).r ▷ S₂.X₂.X q) ≫ ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n) +
      (show S₁.X₂.X p ⊗ S₂.X₂.X q ⟶ sq.pt.X n from
        ((S₁.g.f p ≫ (s₁ p).s) ⊗ₘ (s₂ q).r) ≫ ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n) :=
  ι_mapBifunctorDesc _ _ _ _

omit [HasPushouts C] [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  in
@[reassoc]
private lemma ι_pushoutProductEvalS (p q : I) (h : p + q = n) :
    ιTensorObj S₁.X₃ S₂.X₃ p q n h ≫ pushoutProductEvalS s₁ s₂ n =
      (show S₁.X₃.X p ⊗ S₂.X₃.X q ⟶ S₁.X₂.X p ⊗ S₂.X₂.X q from (s₁ p).s ⊗ₘ (s₂ q).s) ≫
        ιTensorObj S₁.X₂ S₂.X₂ p q n h :=
  ι_mapBifunctorDesc _ _ _ _

omit [HasPushouts C] [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  in
private lemma pushoutProductEvalS_comp :
    pushoutProductEvalS s₁ s₂ n ≫ (S₁.g ⊗ₘ S₂.g).f n = 𝟙 _ := by
  refine mapBifunctor.hom_ext fun p q (h : p + q = n) ↦ ?_
  have h₁ : (s₁ p).s ≫ S₁.g.f p = 𝟙 (S₁.X₃.X p) := (s₁ p).s_g
  have h₂ : (s₂ q).s ≫ S₂.g.f q = 𝟙 (S₂.X₃.X q) := (s₂ q).s_g
  rw [ι_pushoutProductEvalS_assoc, ι_tensorHom_f, tensorHom_comp_tensorHom_assoc, h₁, h₂,
    id_tensorHom_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

omit [HasPushouts C] in
private lemma pushoutProductEvalR_comp_add :
    (show (S₁.X₂ ⊗ S₂.X₂).X n ⟶ (S₁.X₂ ⊗ S₂.X₂).X n from
      pushoutProductEvalR s₁ s₂ sq n ≫ sq.ι.f n) +
      (S₁.g ⊗ₘ S₂.g).f n ≫ pushoutProductEvalS s₁ s₂ n = 𝟙 _ := by
  refine mapBifunctor.hom_ext fun p q (h : p + q = n) ↦ ?_
  have i₁ : (show S₁.X₂.X p ⟶ S₁.X₂.X p from (s₁ p).r ≫ S₁.f.f p) +
      (show S₁.X₂.X p ⟶ S₁.X₂.X p from S₁.g.f p ≫ (s₁ p).s) = 𝟙 (S₁.X₂.X p) := (s₁ p).id
  have i₂ : (show S₂.X₂.X q ⟶ S₂.X₂.X q from (s₂ q).r ≫ S₂.f.f q) +
      (show S₂.X₂.X q ⟶ S₂.X₂.X q from S₂.g.f q ≫ (s₂ q).s) = 𝟙 (S₂.X₂.X q) := (s₂ q).id
  have hl : sq.inl.f n ≫ sq.ι.f n = (S₁.X₂ ◁ S₂.f).f n := by
    rw [← comp_f, sq.inl_ι, curriedTensor_obj_map]
  have hr : sq.inr.f n ≫ sq.ι.f n = (S₁.f ▷ S₂.X₂).f n := by
    rw [← comp_f, sq.inr_ι, curriedTensor_map_app]
  have h₁ : ((s₁ p).r ▷ S₂.X₂.X q) ≫ (S₁.f.f p ▷ S₂.X₂.X q) =
      ((s₁ p).r ≫ S₁.f.f p) ⊗ₘ 𝟙 _ := by
    rw [← comp_whiskerRight, tensorHom_id]
  have h₂ : ((S₁.g.f p ≫ (s₁ p).s) ⊗ₘ (s₂ q).r) ≫ (S₁.X₂.X p ◁ S₂.f.f q) =
      (S₁.g.f p ≫ (s₁ p).s) ⊗ₘ ((s₂ q).r ≫ S₂.f.f q) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom]
    simp
  simp only [Preadditive.comp_add, ι_pushoutProductEvalR_assoc, Preadditive.add_comp,
    Category.assoc, hl, hr, ι_whiskerLeft, ι_whiskerRight, ι_tensorHom_f_assoc,
    ι_pushoutProductEvalS, reassoc_of% h₁, reassoc_of% h₂, tensorHom_comp_tensorHom_assoc]
  rw [← Preadditive.add_comp, ← Preadditive.add_comp, add_assoc, ← MonoidalPreadditive.tensor_add,
    i₂, ← MonoidalPreadditive.add_tensor, i₁]
  simp only [curriedTensor_obj_obj, ShortComplex.map_X₂, eval_obj, tensorHom_id, id_whiskerRight,
    Category.id_comp]
  exact (Category.comp_id _).symm

private lemma ι_f_comp_pushoutProductEvalR :
    sq.ι.f n ≫ pushoutProductEvalR s₁ s₂ sq n = 𝟙 _ := by
  have hw : (S₁.f ▷ S₂.X₁).f n ≫ sq.inl.f n = (S₁.X₁ ◁ S₂.f).f n ≫ sq.inr.f n := by
    have hw' : (S₁.f ▷ S₂.X₁) ≫ sq.inl = (S₁.X₁ ◁ S₂.f) ≫ sq.inr := by
      simpa using sq.isPushout.w
    rw [← comp_f, ← comp_f, hw']
  refine (sq.isPushout.map (eval C c n)).hom_ext ?_ ?_
  · refine mapBifunctor.hom_ext fun p q (h : p + q = n) ↦ ?_
    have hl : sq.inl.f n ≫ sq.ι.f n = (S₁.X₂ ◁ S₂.f).f n := by
      rw [← comp_f, sq.inl_ι, curriedTensor_obj_map]
    have r₂ : S₂.f.f q ≫ (s₂ q).r = 𝟙 (S₂.X₁.X q) := (s₂ q).f_r
    have i₁ : (show S₁.X₂.X p ⟶ S₁.X₂.X p from (s₁ p).r ≫ S₁.f.f p) +
        (show S₁.X₂.X p ⟶ S₁.X₂.X p from S₁.g.f p ≫ (s₁ p).s) = 𝟙 (S₁.X₂.X p) := (s₁ p).id
    have hwpq : (S₁.X₁.X p ◁ S₂.f.f q) ≫ ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n =
        (S₁.f.f p ▷ S₂.X₁.X q) ≫ ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n := by
      rw [← ι_whiskerLeft_assoc, ← hw, ι_whiskerRight_assoc]
    have e₁ : (S₁.X₂.X p ◁ S₂.f.f q) ≫ ((s₁ p).r ▷ S₂.X₂.X q) ≫
        ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n =
          (((s₁ p).r ≫ S₁.f.f p) ▷ S₂.X₁.X q) ≫ ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n := by
      symm
      rw [comp_whiskerRight_assoc, ← hwpq]
      exact (whisker_exchange_assoc _ _ _).symm
    have e₂ : (S₁.X₂.X p ◁ S₂.f.f q) ≫ ((S₁.g.f p ≫ (s₁ p).s) ⊗ₘ (s₂ q).r) =
        (S₁.g.f p ≫ (s₁ p).s) ▷ S₂.X₁.X q := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, r₂]
      simp
    simp only [eval_map, reassoc_of% hl, ι_whiskerLeft_assoc,
      ι_pushoutProductEvalR, Preadditive.comp_add]
    rw [e₁, reassoc_of% e₂, ← Preadditive.add_comp, ← MonoidalPreadditive.add_whiskerRight, i₁]
    simp
  · refine mapBifunctor.hom_ext fun p q (h : p + q = n) ↦ ?_
    have hr : sq.inr.f n ≫ sq.ι.f n = (S₁.f ▷ S₂.X₂).f n := by
      rw [← comp_f, sq.inr_ι, curriedTensor_map_app]
    have r₁ : S₁.f.f p ≫ (s₁ p).r = 𝟙 (S₁.X₁.X p) := (s₁ p).f_r
    have z : S₁.f.f p ≫ S₁.g.f p = 0 := by rw [← comp_f, S₁.zero, zero_f]
    have e₃ : (S₁.f.f p ▷ S₂.X₂.X q) ≫ ((s₁ p).r ▷ S₂.X₂.X q) = 𝟙 _ := by
      rw [← comp_whiskerRight, r₁, id_whiskerRight]
    have e₄ : (S₁.f.f p ▷ S₂.X₂.X q) ≫ ((S₁.g.f p ≫ (s₁ p).s) ⊗ₘ (s₂ q).r) = 0 := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, reassoc_of% z, zero_comp,
        MonoidalPreadditive.zero_tensor]
    simp only [eval_map, reassoc_of% hr, ι_whiskerRight_assoc,
      ι_pushoutProductEvalR, Preadditive.comp_add, reassoc_of% e₃, reassoc_of% e₄, zero_comp,
      add_zero]
    exact (congrArg _ (Category.comp_id _)).symm

/-- If the short complexes `S₁` and `S₂` of complexes split in each degree, then so does the short
complex `ShortComplex.pushoutProduct sq`, whose first map is the pushout-product of `S₁.f` and
`S₂.f` and whose second map is `S₁.g ⊗ₘ S₂.g`. The splittings in degree `n` are built from those of
`S₁` and `S₂` in the degrees `p` and `q` with `p + q = n`, as in
`CategoryTheory.ShortComplex.Splitting.pushoutProduct`; they need not commute with the
differentials. -/
def pushoutProductEvalSplitting :
    ((ShortComplex.pushoutProduct sq).map (eval C c n)).Splitting where
  r := pushoutProductEvalR s₁ s₂ sq n
  s := pushoutProductEvalS s₁ s₂ n
  -- The maps of `(ShortComplex.pushoutProduct sq).map (eval C c n)` are by definition the
  -- degree `n` components of `sq.ι` and of `S₁.g ⊗ₘ S₂.g`.
  f_r := ι_f_comp_pushoutProductEvalR s₁ s₂ sq n
  s_g := pushoutProductEvalS_comp s₁ s₂ n
  id := pushoutProductEvalR_comp_add s₁ s₂ sq n

@[reassoc]
lemma ι_pushoutProductEvalSplitting_r (p q : I) (h : p + q = n) :
    ιTensorObj S₁.X₂ S₂.X₂ p q n h ≫ (pushoutProductEvalSplitting s₁ s₂ sq n).r =
      (show S₁.X₂.X p ⊗ S₂.X₂.X q ⟶ sq.pt.X n from
        ((s₁ p).r ▷ S₂.X₂.X q) ≫ ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n) +
      (show S₁.X₂.X p ⊗ S₂.X₂.X q ⟶ sq.pt.X n from
        ((S₁.g.f p ≫ (s₁ p).s) ⊗ₘ (s₂ q).r) ≫ ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n) :=
  ι_pushoutProductEvalR s₁ s₂ sq n p q h

@[reassoc]
lemma ι_pushoutProductEvalSplitting_s (p q : I) (h : p + q = n) :
    ιTensorObj S₁.X₃ S₂.X₃ p q n h ≫ (pushoutProductEvalSplitting s₁ s₂ sq n).s =
      (show S₁.X₃.X p ⊗ S₂.X₃.X q ⟶ S₁.X₂.X p ⊗ S₂.X₂.X q from (s₁ p).s ⊗ₘ (s₂ q).s) ≫
        ιTensorObj S₁.X₂ S₂.X₂ p q n h :=
  ι_pushoutProductEvalS s₁ s₂ n p q h

end Splitting

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  {A B X Y : HomologicalComplex C c} (f : A ⟶ B) (g : X ⟶ Y)
  [∀ n, Mono (f.f n)] [∀ n, Mono (g.f n)]
  [∀ n, Projective (cokernel (f.f n))] [∀ n, Projective (cokernel (g.f n))]

/-- For a morphism of complexes `f` that is a monomorphism with projective cokernel in each
degree, the splitting in degree `p` of the short exact sequence `A ⟶ B ⟶ cokernel f`. -/
private def cokernelSequenceEvalSplitting (p : I) :
    ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map (eval C c p)).Splitting :=
  have : Mono f := mono_of_mono_f f inferInstance
  have : Projective ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map
      (eval C c p)).X₃ :=
    Projective.of_iso (PreservesCokernel.iso (eval C c p) f).symm (inferInstanceAs
      (Projective (cokernel (f.f p))))
  ShortComplex.ShortExact.splittingOfProjective
    (ShortComplex.ShortExact.map_of_exact
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) } (eval C c p))

/-- For morphisms of complexes `f` and `g` that are monomorphisms with projective cokernels in each
degree, the splitting in degree `n` of the short complex whose first map is the pushout-product
of `f` and `g` and whose second map is `cokernel.π f ⊗ₘ cokernel.π g`. -/
def pushoutProductCokernelEvalSplitting (n : I) :
    ((ShortComplex.pushoutProduct (S₁ := .mk f (cokernel.π f) (cokernel.condition f))
      (S₂ := .mk g (cokernel.π g) (cokernel.condition g))
      (Functor.PushoutObjObj.ofHasPushout _ f g)).map (eval C c n)).Splitting :=
  pushoutProductEvalSplitting (cokernelSequenceEvalSplitting f) (cokernelSequenceEvalSplitting g)
    _ n

/-- If two morphisms of complexes are monomorphisms with projective cokernels in each degree,
their pushout-product is a monomorphism in each degree. -/
theorem mono_pushoutProduct_hom_f (n : I) : Mono ((Arrow.mk f □ Arrow.mk g).hom.f n) :=
  -- `(Arrow.mk f □ Arrow.mk g).hom` is by definition the map `Functor.PushoutObjObj.ι` of the
  -- chosen pushout, the first map of the short complex that is split
  (pushoutProductCokernelEvalSplitting f g n).mono_f

/-- If two morphisms of complexes `f` and `g` are monomorphisms with projective cokernels in each
degree, the cokernel of their pushout-product in degree `n` is the degree `n` part of
`cokernel f ⊗ cokernel g`. -/
def cokernelPushoutProductHomFIso (n : I) :
    cokernel ((Arrow.mk f □ Arrow.mk g).hom.f n) ≅ (cokernel f ⊗ cokernel g).X n :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (pushoutProductCokernelEvalSplitting f g n).gIsCokernel

@[reassoc (attr := simp)]
lemma π_cokernelPushoutProductHomFIso_hom (n : I) :
    cokernel.π ((Arrow.mk f □ Arrow.mk g).hom.f n) ≫ (cokernelPushoutProductHomFIso f g n).hom =
      (cokernel.π f ⊗ₘ cokernel.π g).f n :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom _ Limits.WalkingParallelPair.one

end Abelian

section ModuleCat

variable {R : Type u} [CommRing R] {A B X Y : CochainComplex (ModuleCat.{u} R) ℤ}
  (f : A ⟶ B) (g : X ⟶ Y) [∀ n, Mono (f.f n)] [∀ n, Mono (g.f n)]
  [∀ n, Projective (cokernel (f.f n))] [∀ n, Projective (cokernel (g.f n))]

/-- If two morphisms of complexes of modules over a commutative ring are monomorphisms with
projective cokernels in each degree, the cokernel of their pushout-product is projective in each
degree. Together with `HomologicalComplex.mono_pushoutProduct_hom_f`, the pushout-product is a
monomorphism with projective cokernel in each degree. -/
theorem projective_cokernel_pushoutProduct_hom_f (n : ℤ) :
    Projective (cokernel ((Arrow.mk f □ Arrow.mk g).hom.f n)) :=
  have (p : ℤ) : Projective ((cokernel f).X p) :=
    Projective.of_iso (PreservesCokernel.iso (eval _ _ p) f).symm (inferInstanceAs
      (Projective (cokernel (f.f p))))
  have (p : ℤ) : Projective ((cokernel g).X p) :=
    Projective.of_iso (PreservesCokernel.iso (eval _ _ p) g).symm (inferInstanceAs
      (Projective (cokernel (g.f p))))
  have : Module.Projective R ((cokernel f ⊗ cokernel g).X n) :=
    projective_tensorObj_X (cokernel f) (cokernel g) n
  Projective.of_iso (cokernelPushoutProductHomFIso f g n).symm inferInstance

end ModuleCat

end HomologicalComplex

end
