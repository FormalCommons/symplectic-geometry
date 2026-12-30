/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.HomologicalComplexLimits
public import SymplecticGeometry.CategoryTheory.Monoidal.PushoutProduct
public import TauCeti.Algebra.Homology.Monoidal.Preadditive
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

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

For complexes of modules, the projectivity of that cokernel is
`HomologicalComplex.projective_cokernel_pushoutProduct_hom_f`, in
`SymplecticGeometry.Algebra.Homology.Monoidal.Projective`.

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

/-- In degree `n`, the retraction of the pushout-product: on the summand `B.X p ⊗ Y.X q` it is
`(s₁ p).pushoutProductRetraction (s₂ q)` applied to the restrictions of the pushout inclusions
to the summands `B.X p ⊗ X.X q` and `A.X p ⊗ Y.X q`. -/
private def pushoutProductEvalR : (S₁.X₂ ⊗ S₂.X₂).X n ⟶ sq.pt.X n :=
  mapBifunctorDesc fun p q h ↦
    (s₁ p).pushoutProductRetraction (s₂ q) (ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n)
      (ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n)

/-- In degree `n`, the section of `S₁.g ⊗ₘ S₂.g`: on the summand `Q.X p ⊗ Q'.X q` it is
`s₁ ⊗ₘ s₂`. -/
private def pushoutProductEvalS : (S₁.X₃ ⊗ S₂.X₃).X n ⟶ (S₁.X₂ ⊗ S₂.X₂).X n :=
  mapBifunctorDesc fun p q h ↦
    ((s₁ p).s ⊗ₘ (s₂ q).s) ≫ ιTensorObj S₁.X₂ S₂.X₂ p q n h

omit [HasPushouts C] in
@[reassoc]
private lemma ι_pushoutProductEvalR (p q : I) (h : p + q = n) :
    ιTensorObj S₁.X₂ S₂.X₂ p q n h ≫ pushoutProductEvalR s₁ s₂ sq n =
      (s₁ p).pushoutProductRetraction (s₂ q) (ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n)
        (ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n) :=
  ι_mapBifunctorDesc _ _ _ _

-- The objects of `S₁.map (eval C c p)` are those of `S₁` in degree `p` only up to unfolding. The
-- `show` states the type of `(s₁ p).s ⊗ₘ (s₂ q).s` in terms of `S₁.X₃.X p` and the like, so that
-- lemmas such as `id_tensorHom_id` can rewrite it after `(s₁ p).s_g`.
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

-- `sq.ι.f n` has codomain `(((curriedTensor _).obj S₁.X₂).obj S₂.X₂).X n`, on which `+` finds
-- no `HAdd` instance; the `show` restates the first summand as an endomorphism of
-- `(S₁.X₂ ⊗ S₂.X₂).X n`.
omit [HasPushouts C] in
private lemma pushoutProductEvalR_comp_add :
    (show (S₁.X₂ ⊗ S₂.X₂).X n ⟶ (S₁.X₂ ⊗ S₂.X₂).X n from
      pushoutProductEvalR s₁ s₂ sq n ≫ sq.ι.f n) +
      (S₁.g ⊗ₘ S₂.g).f n ≫ pushoutProductEvalS s₁ s₂ n = 𝟙 _ := by
  refine mapBifunctor.hom_ext fun p q (h : p + q = n) ↦ ?_
  have hl : (ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n) ≫ sq.ι.f n =
      (S₁.X₂.X p ◁ S₂.f.f q) ≫ ιTensorObj S₁.X₂ S₂.X₂ p q n h := by
    rw [Category.assoc, ← comp_f, sq.inl_ι, curriedTensor_obj_map, ι_whiskerLeft]
  have hr : (ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n) ≫ sq.ι.f n =
      (S₁.f.f p ▷ S₂.X₂.X q) ≫ ιTensorObj S₁.X₂ S₂.X₂ p q n h := by
    rw [Category.assoc, ← comp_f, sq.inr_ι, curriedTensor_map_app, ι_whiskerRight]
  rw [Preadditive.comp_add, ι_pushoutProductEvalR_assoc, ι_tensorHom_f_assoc,
    ι_pushoutProductEvalS]
  exact ((s₁ p).pushoutProductRetraction_comp_add (s₂ q) _ _ (sq.ι.f n) _ hl hr).trans
    (Category.comp_id _).symm

private lemma ι_f_comp_pushoutProductEvalR :
    sq.ι.f n ≫ pushoutProductEvalR s₁ s₂ sq n = 𝟙 _ := by
  refine (sq.isPushout.map (eval C c n)).hom_ext ?_ ?_
  · refine mapBifunctor.hom_ext fun p q (h : p + q = n) ↦ ?_
    have hw : (S₁.f ▷ S₂.X₁) ≫ sq.inl = (S₁.X₁ ◁ S₂.f) ≫ sq.inr := by
      simpa using sq.isPushout.w
    have hwpq : (S₁.f.f p ▷ S₂.X₁.X q) ≫ ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n =
        (S₁.X₁.X p ◁ S₂.f.f q) ≫ ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n := by
      rw [← ι_whiskerRight_assoc, ← ι_whiskerLeft_assoc, ← comp_f, ← comp_f, hw]
    have hl : sq.inl.f n ≫ sq.ι.f n = (S₁.X₂ ◁ S₂.f).f n := by
      rw [← comp_f, sq.inl_ι, curriedTensor_obj_map]
    simp only [eval_map, reassoc_of% hl, ι_whiskerLeft_assoc, ι_pushoutProductEvalR]
    exact ((s₁ p).whiskerLeft_comp_pushoutProductRetraction (s₂ q) _ _ hwpq).trans
      (by simp)
  · refine mapBifunctor.hom_ext fun p q (h : p + q = n) ↦ ?_
    have hr : sq.inr.f n ≫ sq.ι.f n = (S₁.f ▷ S₂.X₂).f n := by
      rw [← comp_f, sq.inr_ι, curriedTensor_map_app]
    simp only [eval_map, reassoc_of% hr, ι_whiskerRight_assoc, ι_pushoutProductEvalR]
    exact ((s₁ p).whiskerRight_comp_pushoutProductRetraction (s₂ q) _ _).trans
      (by simp)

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

-- The `_assoc` forms are stated by hand. In these lemmas the codomain of `ιTensorObj` is the
-- domain of the splitting's map only after unfolding `ShortComplex.pushoutProduct`, so
-- `Category.assoc` does not apply and `reassoc` would leave its `_assoc` forms left-associated,
-- where `simp` cannot use them on `f ≫ g ≫ h`.
@[simp]
lemma ι_pushoutProductEvalSplitting_r (p q : I) (h : p + q = n) :
    ιTensorObj S₁.X₂ S₂.X₂ p q n h ≫ (pushoutProductEvalSplitting s₁ s₂ sq n).r =
      (s₁ p).pushoutProductRetraction (s₂ q) (ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n)
        (ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n) :=
  ι_pushoutProductEvalR s₁ s₂ sq n p q h

@[simp]
lemma ι_pushoutProductEvalSplitting_r_assoc (p q : I) (h : p + q = n) {Z : C}
    (g : ((ShortComplex.pushoutProduct sq).map (eval C c n)).X₁ ⟶ Z) :
    ιTensorObj S₁.X₂ S₂.X₂ p q n h ≫ (pushoutProductEvalSplitting s₁ s₂ sq n).r ≫ g =
      (s₁ p).pushoutProductRetraction (s₂ q) (ιTensorObj S₁.X₂ S₂.X₁ p q n h ≫ sq.inl.f n)
        (ιTensorObj S₁.X₁ S₂.X₂ p q n h ≫ sq.inr.f n) ≫ g :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (ι_pushoutProductEvalSplitting_r ..))

@[simp]
lemma ι_pushoutProductEvalSplitting_s (p q : I) (h : p + q = n) :
    ιTensorObj S₁.X₃ S₂.X₃ p q n h ≫ (pushoutProductEvalSplitting s₁ s₂ sq n).s =
      ((s₁ p).s ⊗ₘ (s₂ q).s) ≫ ιTensorObj S₁.X₂ S₂.X₂ p q n h :=
  ι_pushoutProductEvalS s₁ s₂ n p q h

@[simp]
lemma ι_pushoutProductEvalSplitting_s_assoc (p q : I) (h : p + q = n) {Z : C}
    (g : ((ShortComplex.pushoutProduct sq).map (eval C c n)).X₂ ⟶ Z) :
    ιTensorObj S₁.X₃ S₂.X₃ p q n h ≫ (pushoutProductEvalSplitting s₁ s₂ sq n).s ≫ g =
      ((s₁ p).s ⊗ₘ (s₂ q).s) ≫ ιTensorObj S₁.X₂ S₂.X₂ p q n h ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (ι_pushoutProductEvalSplitting_s ..)).trans (Category.assoc _ _ _))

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
    ((ShortComplex.cokernelSequence f).map (eval C c p)).Splitting :=
  have : Mono f := mono_of_mono_f f inferInstance
  -- the third object of `(ShortComplex.cokernelSequence f).map (eval C c p)` is
  -- `(cokernel f).X p` by definition
  have : Projective ((ShortComplex.cokernelSequence f).map (eval C c p)).X₃ :=
    projective_cokernel_X f p
  ((TauCeti.cokernelSequence_shortExact f).map_of_exact (eval C c p)).splittingOfProjective

/-- For morphisms of complexes `f` and `g` that are monomorphisms with projective cokernels in each
degree, the splitting in degree `n` of the short complex whose first map is the pushout-product
of `f` and `g` and whose second map is `cokernel.π f ⊗ₘ cokernel.π g`. -/
def pushoutProductCokernelEvalSplitting (n : I) :
    ((ShortComplex.pushoutProduct (S₁ := ShortComplex.cokernelSequence f)
      (S₂ := ShortComplex.cokernelSequence g)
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

end HomologicalComplex

end
