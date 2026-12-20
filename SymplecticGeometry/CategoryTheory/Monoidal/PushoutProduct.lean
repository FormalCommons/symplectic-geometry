/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Pushout-products of split short exact sequences

This file shows that pushout-products preserve split short complexes, and deduces that in an
abelian monoidal category the pushout-product of two monomorphisms with projective cokernels is a
monomorphism whose cokernel is the tensor product of their cokernels.

Let `S₁ = (A ⟶ B ⟶ Q)` and `S₂ = (X ⟶ Y ⟶ Q')` be short complexes in a preadditive monoidal
category whose tensor product is additive in each variable. Given a pushout `P` of
`S₁.f ▷ X` and `A ◁ S₂.f`, the pushout-product of `S₁.f` and `S₂.f` is the map `P ⟶ B ⊗ Y`
(`Functor.PushoutObjObj.ι` for the bifunctor `curriedTensor C`); for `P` the chosen
pushout it is the arrow `(Arrow.mk S₁.f □ Arrow.mk S₂.f).hom` of
`CategoryTheory.MonoidalCategory.Arrow.pushoutProduct`.

## Main definitions

* `CategoryTheory.ShortComplex.pushoutProduct sq`: the short complex
  `P ⟶ B ⊗ Y ⟶ Q ⊗ Q'`, whose first map is the pushout-product and whose second map is
  `S₁.g ⊗ₘ S₂.g`.
* `CategoryTheory.ShortComplex.Splitting.pushoutProductRetraction`: for splittings of `S₁` and
  `S₂` and maps `jl : B ⊗ X ⟶ P`, `jr : A ⊗ Y ⟶ P`, the map `B ⊗ Y ⟶ P` given by the formula below;
  for the inclusions of a pushout it is a retraction of the pushout-product.
* `CategoryTheory.ShortComplex.Splitting.pushoutProduct`: if `S₁` and `S₂` split, so does
  `ShortComplex.pushoutProduct sq`. In particular the pushout-product of the first maps of two
  split short complexes has a retraction, and its cokernel is the tensor product of their third
  objects.
* `CategoryTheory.MonoidalCategory.pushoutProductCokernelSplitting`: in an abelian monoidal
  category, for monomorphisms `f` and `g` with projective cokernels, the splitting of the short
  complex whose first map is `(Arrow.mk f □ Arrow.mk g).hom` and whose second map is
  `cokernel.π f ⊗ₘ cokernel.π g`.

## Main results

* `CategoryTheory.MonoidalCategory.mono_pushoutProduct_hom`: in that setting, the
  pushout-product `(Arrow.mk f □ Arrow.mk g).hom` is a monomorphism.
* `CategoryTheory.MonoidalCategory.cokernelPushoutProductHomIso`: its cokernel is
  `cokernel f ⊗ cokernel g`.

Writing `B = A ⊕ Q` and `Y = X ⊕ Q'`, the object `B ⊗ Y` is the sum of `A ⊗ X`, `A ⊗ Q'`,
`Q ⊗ X` and `Q ⊗ Q'`, and `P` is the sum of the first three; the retraction is
`(r₁ ▷ Y) ≫ inr + ((g₁ ≫ s₁) ⊗ₘ r₂) ≫ inl`, in terms of the splittings `(r₁, s₁)` of `S₁` and
`(r₂, s₂)` of `S₂`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §7.4, where the
  module case is used without proof.
* [M. Hovey, *Model categories*][Hovey1999], §4.2, for the pushout-product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {S₁ S₂ : ShortComplex C}

/-- The short complex `P ⟶ S₁.X₂ ⊗ S₂.X₂ ⟶ S₁.X₃ ⊗ S₂.X₃`, where `P` is a pushout of
`S₁.f ▷ S₂.X₁` and `S₁.X₁ ◁ S₂.f`, the first map is the pushout-product of `S₁.f` and `S₂.f` and
the second one is `S₁.g ⊗ₘ S₂.g`. -/
@[expose, simps]
def pushoutProduct (sq : (curriedTensor C).PushoutObjObj S₁.f S₂.f) : ShortComplex C where
  X₁ := sq.pt
  X₂ := S₁.X₂ ⊗ S₂.X₂
  X₃ := S₁.X₃ ⊗ S₂.X₃
  f := sq.ι
  g := S₁.g ⊗ₘ S₂.g
  zero := sq.hom_ext
    (by simp [tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc])
    (by simp [tensorHom_def, ← comp_whiskerRight_assoc])

namespace Splitting

variable (s₁ : S₁.Splitting) (s₂ : S₂.Splitting)

section Retraction

variable {P : C} (jl : S₁.X₂ ⊗ S₂.X₁ ⟶ P) (jr : S₁.X₁ ⊗ S₂.X₂ ⟶ P)

/-- For maps `jl : S₁.X₂ ⊗ S₂.X₁ ⟶ P` and `jr : S₁.X₁ ⊗ S₂.X₂ ⟶ P`, the map
`(s₁.r ▷ S₂.X₂) ≫ jr + ((S₁.g ≫ s₁.s) ⊗ₘ s₂.r) ≫ jl`. For the inclusions of a pushout of
`S₁.f ▷ S₂.X₁` and `S₁.X₁ ◁ S₂.f`, it is the retraction of `Splitting.pushoutProduct`. -/
def pushoutProductRetraction : S₁.X₂ ⊗ S₂.X₂ ⟶ P :=
  (s₁.r ▷ S₂.X₂) ≫ jr + ((S₁.g ≫ s₁.s) ⊗ₘ s₂.r) ≫ jl

omit [MonoidalPreadditive C] in
lemma pushoutProductRetraction_def :
    s₁.pushoutProductRetraction s₂ jl jr = (s₁.r ▷ S₂.X₂) ≫ jr + ((S₁.g ≫ s₁.s) ⊗ₘ s₂.r) ≫ jl :=
  (rfl)

/-- If `jl` and `jr` agree on `S₁.X₁ ⊗ S₂.X₁`, then `s₁.pushoutProductRetraction s₂ jl jr`
restricts along `S₁.X₂ ◁ S₂.f` to `jl`. -/
lemma whiskerLeft_comp_pushoutProductRetraction
    (hw : (S₁.f ▷ S₂.X₁) ≫ jl = (S₁.X₁ ◁ S₂.f) ≫ jr) :
    (S₁.X₂ ◁ S₂.f) ≫ s₁.pushoutProductRetraction s₂ jl jr = jl := by
  have h₁ : (S₁.X₂ ◁ S₂.f) ≫ (s₁.r ▷ S₂.X₂) ≫ jr = ((s₁.r ≫ S₁.f) ▷ S₂.X₁) ≫ jl := by
    rw [whisker_exchange_assoc, ← hw, comp_whiskerRight_assoc]
  have h₂ : (S₁.X₂ ◁ S₂.f) ≫ ((S₁.g ≫ s₁.s) ⊗ₘ s₂.r) ≫ jl =
      ((S₁.g ≫ s₁.s) ▷ S₂.X₁) ≫ jl := by
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
    simp
  rw [pushoutProductRetraction_def, Preadditive.comp_add, h₁, h₂, ← Preadditive.add_comp,
    ← MonoidalPreadditive.add_whiskerRight, s₁.id, id_whiskerRight, Category.id_comp]

/-- For any maps `jl` and `jr`, `s₁.pushoutProductRetraction s₂ jl jr` restricts along
`S₁.f ▷ S₂.X₂` to `jr`. -/
lemma whiskerRight_comp_pushoutProductRetraction :
    (S₁.f ▷ S₂.X₂) ≫ s₁.pushoutProductRetraction s₂ jl jr = jr := by
  have h : (S₁.f ▷ S₂.X₂) ≫ ((S₁.g ≫ s₁.s) ⊗ₘ s₂.r) = 0 := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, S₁.zero_assoc, zero_comp,
      MonoidalPreadditive.zero_tensor]
  simp [pushoutProductRetraction_def, Preadditive.comp_add, reassoc_of% h,
    ← comp_whiskerRight_assoc]

/-- If `ι : P ⟶ Z` restricts along `jl` and `jr` to `(S₁.X₂ ◁ S₂.f) ≫ k` and
`(S₁.f ▷ S₂.X₂) ≫ k`, then `s₁.pushoutProductRetraction s₂ jl jr ≫ ι`, plus
`(S₁.g ⊗ₘ S₂.g) ≫ (s₁.s ⊗ₘ s₂.s) ≫ k`, is `k`. -/
lemma pushoutProductRetraction_comp_add {Z : C} (ι : P ⟶ Z) (k : S₁.X₂ ⊗ S₂.X₂ ⟶ Z)
    (hl : jl ≫ ι = (S₁.X₂ ◁ S₂.f) ≫ k) (hr : jr ≫ ι = (S₁.f ▷ S₂.X₂) ≫ k) :
    s₁.pushoutProductRetraction s₂ jl jr ≫ ι + (S₁.g ⊗ₘ S₂.g) ≫ (s₁.s ⊗ₘ s₂.s) ≫ k = k := by
  have h₁ : (s₁.r ▷ S₂.X₂) ≫ (S₁.f ▷ S₂.X₂) = (s₁.r ≫ S₁.f) ⊗ₘ 𝟙 _ := by
    rw [← comp_whiskerRight, tensorHom_id]
  have h₂ : ((S₁.g ≫ s₁.s) ⊗ₘ s₂.r) ≫ (S₁.X₂ ◁ S₂.f) = (S₁.g ≫ s₁.s) ⊗ₘ (s₂.r ≫ S₂.f) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [pushoutProductRetraction_def, Preadditive.add_comp, Category.assoc, hl, hr,
    reassoc_of% h₁, reassoc_of% h₂, tensorHom_comp_tensorHom_assoc]
  rw [← Preadditive.add_comp, ← Preadditive.add_comp, add_assoc,
    ← MonoidalPreadditive.tensor_add, s₂.id, ← MonoidalPreadditive.add_tensor, s₁.id,
    id_tensorHom_id, Category.id_comp]

end Retraction

variable (sq : (curriedTensor C).PushoutObjObj S₁.f S₂.f)

/-- If `S₁` and `S₂` split, so does `ShortComplex.pushoutProduct sq`: the pushout-product of
`S₁.f` and `S₂.f` has a retraction, and `S₁.g ⊗ₘ S₂.g` has the section `s₁.s ⊗ₘ s₂.s`. -/
def pushoutProduct : (ShortComplex.pushoutProduct sq).Splitting where
  r := s₁.pushoutProductRetraction s₂ sq.inl sq.inr
  s := s₁.s ⊗ₘ s₂.s
  f_r := by
    have hl : sq.inl ≫ sq.ι ≫ s₁.pushoutProductRetraction s₂ sq.inl sq.inr = sq.inl := by
      rw [Functor.PushoutObjObj.inl_ι_assoc, curriedTensor_obj_map]
      exact whiskerLeft_comp_pushoutProductRetraction s₁ s₂ _ _ (by simpa using sq.isPushout.w)
    have hr : sq.inr ≫ sq.ι ≫ s₁.pushoutProductRetraction s₂ sq.inl sq.inr = sq.inr := by
      rw [Functor.PushoutObjObj.inr_ι_assoc, curriedTensor_map_app]
      exact whiskerRight_comp_pushoutProductRetraction s₁ s₂ _ _
    exact sq.hom_ext (hl.trans (Category.comp_id _).symm) (hr.trans (Category.comp_id _).symm)
  s_g := by
    have h : (s₁.s ⊗ₘ s₂.s) ≫ (S₁.g ⊗ₘ S₂.g) = 𝟙 (S₁.X₃ ⊗ S₂.X₃) := by
      rw [tensorHom_comp_tensorHom, s₁.s_g, s₂.s_g, id_tensorHom_id]
    -- by definition, `ShortComplex.pushoutProduct sq` has third object `S₁.X₃ ⊗ S₂.X₃`
    -- and second map `S₁.g ⊗ₘ S₂.g`
    exact h
  id := by
    have := pushoutProductRetraction_comp_add s₁ s₂ sq.inl sq.inr sq.ι (𝟙 _)
      (by simp) (by simp)
    simp only [Category.comp_id] at this
    exact this

@[simp]
lemma pushoutProduct_r :
    (pushoutProduct s₁ s₂ sq).r = s₁.pushoutProductRetraction s₂ sq.inl sq.inr :=
  (rfl)

@[simp]
lemma pushoutProduct_s : (pushoutProduct s₁ s₂ sq).s = s₁.s ⊗ₘ s₂.s :=
  (rfl)

end Splitting

end CategoryTheory.ShortComplex

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Mono f] [Mono g]
  [Projective (cokernel f)] [Projective (cokernel g)]

/-- For monomorphisms `f` and `g` with projective cokernels, the splitting of the short complex
whose first map is the pushout-product of `f` and `g` and whose second map is
`cokernel.π f ⊗ₘ cokernel.π g`. -/
def pushoutProductCokernelSplitting :
    (ShortComplex.pushoutProduct (S₁ := .mk f (cokernel.π f) (cokernel.condition f))
      (S₂ := .mk g (cokernel.π g) (cokernel.condition g))
      (Functor.PushoutObjObj.ofHasPushout _ f g)).Splitting :=
  haveI : Projective (ShortComplex.cokernelSequence f).X₃ := by
    rw [ShortComplex.cokernelSequence_X₃]; infer_instance
  haveI : Projective (ShortComplex.cokernelSequence g).X₃ := by
    rw [ShortComplex.cokernelSequence_X₃]; infer_instance
  .pushoutProduct (TauCeti.cokernelSequence_shortExact f).splittingOfProjective
    (TauCeti.cokernelSequence_shortExact g).splittingOfProjective _

/-- The pushout-product of two monomorphisms with projective cokernels is a monomorphism. -/
theorem mono_pushoutProduct_hom : Mono (Arrow.mk f □ Arrow.mk g).hom := by
  have := (pushoutProductCokernelSplitting f g).mono_f
  rw [ShortComplex.pushoutProduct_f] at this
  -- `Arrow.mk f □ Arrow.mk g` is `Arrow.mk (Functor.PushoutObjObj.ofHasPushout _ f g).ι` by
  -- `Functor.leibnizPushout_obj_obj`, which cannot be rewritten under `Mono`, whose implicit
  -- arguments depend on it
  exact this

/-- The cokernel of the pushout-product of two monomorphisms with projective cokernels is the
tensor product of their cokernels. -/
def cokernelPushoutProductHomIso :
    cokernel (Arrow.mk f □ Arrow.mk g).hom ≅ cokernel f ⊗ cokernel g :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (pushoutProductCokernelSplitting f g).gIsCokernel

@[reassoc (attr := simp)]
lemma π_cokernelPushoutProductHomIso_hom :
    cokernel.π (Arrow.mk f □ Arrow.mk g).hom ≫ (cokernelPushoutProductHomIso f g).hom =
      cokernel.π f ⊗ₘ cokernel.π g :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom _ Limits.WalkingParallelPair.one

end CategoryTheory.MonoidalCategory

end
