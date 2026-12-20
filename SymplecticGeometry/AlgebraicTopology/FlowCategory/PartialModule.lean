/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.Algebra.Homology.Monoidal.Preadditive
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Partial flow modules and their extension by zero

A partial flow module on a set `S` of triples has objects only at the triples of `S`, and product
and face maps only where the source triples and the target triple all lie in `S`; the identities
of a flow module hold wherever all the triples they involve lie in `S`. The recursion that builds
the cofibrant replacement of a flow module [Pardon2016, §7.4] produces such partial modules, one
step at a time.

When `S` contains, with the outer triples of each identity of a flow module, the triples in the
middle (`Triple.IsFactorConvex S`), a partial flow module on `S` extends by zero to a flow module:
its object is `0` off `S`, and its product and face maps are `0` unless all their triples lie in
`S`. This lets constructions on flow modules, such as the boundary colimit, apply to partial ones.

## Main definitions and results

* `Triple.IsFactorConvex S`: the condition on `S` under which the extension by zero exists.
  `Triple.isFactorConvex_of_subset`: it holds when `S` contains the factors of the product maps
  and the sources of the face maps into its triples whose sources lie in a set `U ⊇ S` closed
  under these maps; hence `Triple.isFactorConvex_of_forall_mem_factors`: it holds when `S`
  contains every factor of every stratum of each of its triples.
* `PartialFlowModule P C S`: a flow module defined on the triples of `S`, with
  `PartialFlowModule.ext`, the restriction `PartialFlowModule.restrict` to a subset, and
  `FlowModule.toPartial`, the restriction of a flow module.
* `PartialFlowModule.Hom M M'`: the maps of partial flow modules on `S`, with their restriction
  `PartialFlowModule.Hom.restrict`.
* `PartialFlowModule.extend M hS`: the extension by zero of `M`, a flow module in a category with
  a zero object whose tensor products preserve zero morphisms in each variable, such as cochain
  complexes of modules (by Tau Ceti's `HomologicalComplex.monoidalPreadditive`). Its objects
  and maps are `PartialFlowModule.extendObj`, `PartialFlowModule.extendProd` and
  `PartialFlowModule.extendFace`; `PartialFlowModule.extendObjIso`,
  `PartialFlowModule.isZero_extendObj`, `PartialFlowModule.extendProd_of_mem`,
  `PartialFlowModule.extendProd_of_notMem`, `PartialFlowModule.extendFace_of_mem` and
  `PartialFlowModule.extendFace_of_notMem` give them on and off `S`.
* `PartialFlowModule.toPartial_extend`: restricting the extension to a subset `T` of `S` gives
  the restriction of `M` to `T`; hence `PartialFlowModule.toPartial_extend_restrict`: extending
  the restriction to `T` and extending `M` agree on `T`.
* `PartialFlowModule.support_extend_subset`: the support of the extension by zero lies in the
  support of every flow module whose support contains `S`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

/-! ### Factor-convex sets of triples -/

/-- A set `S` of triples is factor-convex when, for each identity of a flow module whose target
triple and outer source triples lie in `S`, the triples in the middle lie in `S` too. This is
what makes the extension by zero of a partial flow module on `S` a flow module. -/
structure Triple.IsFactorConvex (S : Set (Triple P)) : Prop where
  /-- The front part of two successive products. -/
  prod_left {t t₁ t₂ t₃ t₁₂ : Triple P} : t.IsProd t₁₂ t₃ → t₁₂.IsProd t₁ t₂ → t ∈ S →
    t₁ ∈ S → t₂ ∈ S → t₃ ∈ S → t₁₂ ∈ S
  /-- The back part of two successive products. -/
  prod_right {t t₁ t₂ t₃ t₂₃ : Triple P} : t.IsProd t₁ t₂₃ → t₂₃.IsProd t₂ t₃ → t ∈ S →
    t₁ ∈ S → t₂ ∈ S → t₃ ∈ S → t₂₃ ∈ S
  /-- The triple between two face maps. -/
  face_face {t t₁ t₂ : Triple P} {j k : ℕ} : t.IsFace k t₁ → t₁.IsFace j t₂ → t ∈ S →
    t₂ ∈ S → t₁ ∈ S
  /-- The left factor of a product, between a face map into it and the product. -/
  prod_face_left {t t₁ t₂ t₁' : Triple P} {j : ℕ} : t.IsProd t₁ t₂ → t₁.IsFace j t₁' → t ∈ S →
    t₁' ∈ S → t₂ ∈ S → t₁ ∈ S
  /-- The right factor of a product, between a face map into it and the product. -/
  prod_face_right {t t₁ t₂ t₂' : Triple P} {j : ℕ} : t.IsProd t₁ t₂ → t₂.IsFace j t₂' →
    t ∈ S → t₁ ∈ S → t₂' ∈ S → t₂ ∈ S
  /-- The triple between a product map and a face map. -/
  face_prod {t t' t₁ t₂ : Triple P} {j : ℕ} : t.IsFace j t' → t'.IsProd t₁ t₂ → t ∈ S →
    t₁ ∈ S → t₂ ∈ S → t' ∈ S

namespace Triple

/-- A criterion for factor-convexity relative to a set `U ⊇ S` of triples that contains the
target of each product map and face map whose sources lie in `U`: `S` is factor-convex when the
factors `t₁` and `t₂` of each product `t.IsProd t₁ t₂` with `t ∈ S` and `t₁, t₂ ∈ U` lie in `S`,
and the source `t'` of each face `t.IsFace k t'` with `t ∈ S` and `t' ∈ U` lies in `S`. The
triples in the middle of an identity of a flow module lie in `U`, by the closure of `U`, and are
the factors of a product map or the source of a face map into its target. -/
theorem isFactorConvex_of_subset {S U : Set (Triple P)} (hSU : S ⊆ U)
    (hprodU : ∀ {t t₁ t₂ : Triple P}, t.IsProd t₁ t₂ → t₁ ∈ U → t₂ ∈ U → t ∈ U)
    (hfaceU : ∀ {t t' : Triple P} {k : ℕ}, t.IsFace k t' → t' ∈ U → t ∈ U)
    (hprod : ∀ {t t₁ t₂ : Triple P}, t.IsProd t₁ t₂ → t ∈ S → t₁ ∈ U → t₂ ∈ U →
      t₁ ∈ S ∧ t₂ ∈ S)
    (hface : ∀ {t t' : Triple P} {k : ℕ}, t.IsFace k t' → t ∈ S → t' ∈ U → t' ∈ S) :
    IsFactorConvex S where
  prod_left h h' ht h₁ h₂ h₃ := (hprod h ht (hprodU h' (hSU h₁) (hSU h₂)) (hSU h₃)).1
  prod_right h h' ht h₁ h₂ h₃ := (hprod h ht (hSU h₁) (hprodU h' (hSU h₂) (hSU h₃))).2
  face_face h h' ht h₂ := hface h ht (hfaceU h' (hSU h₂))
  prod_face_left h h' ht h₁' h₂ := (hprod h ht (hfaceU h' (hSU h₁')) (hSU h₂)).1
  prod_face_right h h' ht h₁ h₂' := (hprod h ht (hSU h₁) (hfaceU h' (hSU h₂'))).2
  face_prod h h' ht h₁ h₂ := hface h ht (hprodU h' (hSU h₁) (hSU h₂))

/-- A set of triples that contains every factor of every stratum of each of its triples is
factor-convex: the triples in the middle of an identity are factors of a stratum of its target,
the product of the top strata of the factors of a product map or the face of the top stratum of
the source of a face map. -/
theorem isFactorConvex_of_forall_mem_factors {S : Set (Triple P)}
    (hS : ∀ t ∈ S, ∀ s : Stratum t, ∀ t' ∈ s.factors, t' ∈ S) : IsFactorConvex S :=
  isFactorConvex_of_subset (Set.subset_univ S) (fun _ _ _ ↦ Set.mem_univ _)
    (fun _ _ ↦ Set.mem_univ _)
    (fun h ht _ _ ↦
      ⟨hS _ ht (.prod h (.top _) (.top _)) _ (by simp [Stratum.factors_prod, Stratum.factors_top]),
        hS _ ht (.prod h (.top _) (.top _)) _
          (by simp [Stratum.factors_prod, Stratum.factors_top])⟩)
    fun h ht _ ↦
      hS _ ht ((Stratum.top _).face h) _ (by simp [Stratum.factors_face, Stratum.factors_top])

end Triple

/-! ### Partial flow modules -/

/-- A flow module defined on a set `S` of triples: objects at the triples of `S`, product and face
maps whose source and target triples lie in `S`, and the identities of `FlowModule` wherever all
the triples involved lie in `S`. -/
structure PartialFlowModule (P : Generators.{v, u} Z) (C : Type*) [Category C]
    [MonoidalCategory C] (S : Set (Triple P)) where
  /-- The object of a triple of `S`. -/
  obj (t : Triple P) : t ∈ S → C
  /-- The product map that breaks `t` at the vertex `t₁.n`. -/
  prod {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (ht : t ∈ S) (h₁ : t₁ ∈ S) (h₂ : t₂ ∈ S) :
    obj t₁ h₁ ⊗ obj t₂ h₂ ⟶ obj t ht
  /-- The face map of `t` at the interior vertex `k`. -/
  face {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (ht : t ∈ S) (h' : t' ∈ S) :
    obj t' h' ⟶ obj t ht
  /-- The identity `FlowModule.prod_assoc`, on `S`. -/
  prod_assoc {t t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃)
    (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) (ht : t ∈ S) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (ht₃ : t₃ ∈ S) (ht₁₂ : t₁₂ ∈ S) (ht₂₃ : t₂₃ ∈ S) :
    (prod h₁₂ ht₁₂ ht₁ ht₂ ▷ obj t₃ ht₃) ≫ prod h ht ht₁₂ ht₃ =
      (α_ _ _ _).hom ≫ (obj t₁ ht₁ ◁ prod h₂₃ ht₂₃ ht₂ ht₃) ≫ prod h' ht ht₁ ht₂₃
  /-- The identity `FlowModule.face_face`, on `S`. -/
  face_face {t t₁ t₂ t₃ : Triple P} {j k : ℕ} (hjk : j < k) (h₁ : t.IsFace k t₁)
    (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂) (ht : t ∈ S)
    (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht₃ : t₃ ∈ S) :
    face h₂ ht₁ ht₂ ≫ face h₁ ht ht₁ = face h₄ ht₃ ht₂ ≫ face h₃ ht ht₃
  /-- The identity `FlowModule.prod_face_left`, on `S`. -/
  prod_face_left {t t₁ t₂ t' t₁' : Triple P} {j : ℕ} (h₁ : t₁.IsFace j t₁')
    (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') (ht : t ∈ S)
    (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht' : t' ∈ S) (ht₁' : t₁' ∈ S) :
    (face h₁ ht₁ ht₁' ▷ obj t₂ ht₂) ≫ prod h ht ht₁ ht₂ =
      prod h' ht' ht₁' ht₂ ≫ face hf ht ht'
  /-- The identity `FlowModule.prod_face_right`, on `S`. -/
  prod_face_right {t t₁ t₂ t' t₂' : Triple P} {j : ℕ} (h₂ : t₂.IsFace j t₂')
    (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂') (hf : t.IsFace (t₁.n + j) t') (ht : t ∈ S)
    (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht' : t' ∈ S) (ht₂' : t₂' ∈ S) :
    (obj t₁ ht₁ ◁ face h₂ ht₂ ht₂') ≫ prod h ht ht₁ ht₂ =
      prod h' ht' ht₁ ht₂' ≫ face hf ht ht'

namespace PartialFlowModule

variable {C : Type*} [Category C] [MonoidalCategory C] {S T U : Set (Triple P)}

/-- Two partial flow modules are equal when they have the same objects, and the same product and
face maps up to the identification of their sources and targets. -/
@[ext]
theorem ext {M M' : PartialFlowModule P C S} (hobj : M.obj = M'.obj)
    (hprod : ∀ {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) ht h₁ h₂,
      M.prod h ht h₁ h₂ ≍ M'.prod h ht h₁ h₂)
    (hface : ∀ {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') ht h',
      M.face h ht h' ≍ M'.face h ht h') : M = M' := by
  obtain ⟨obj, prod, face, _, _, _, _⟩ := M
  obtain ⟨obj', prod', face', _, _, _, _⟩ := M'
  obtain rfl : obj = obj' := hobj
  have hp : @prod = @prod' := by
    funext t t₁ t₂ h ht h₁ h₂
    exact eq_of_heq (hprod h ht h₁ h₂)
  have hf : @face = @face' := by
    funext t t' k h ht h'
    exact eq_of_heq (hface h ht h')
  subst hp hf
  rfl

/-- The restriction of a partial flow module on `S` to a subset `T` of `S`. -/
@[expose, simps]
def restrict (M : PartialFlowModule P C S) (hTS : T ⊆ S) : PartialFlowModule P C T where
  obj t ht := M.obj t (hTS ht)
  prod h ht h₁ h₂ := M.prod h (hTS ht) (hTS h₁) (hTS h₂)
  face h ht h' := M.face h (hTS ht) (hTS h')
  prod_assoc _ _ _ _ _ _ _ _ _ _ := M.prod_assoc _ _ _ _ _ _ _ _ _ _
  face_face hjk _ _ _ _ _ _ _ _ := M.face_face hjk _ _ _ _ _ _ _ _
  prod_face_left _ _ _ _ _ _ _ _ _ := M.prod_face_left _ _ _ _ _ _ _ _ _
  prod_face_right _ _ _ _ _ _ _ _ _ := M.prod_face_right _ _ _ _ _ _ _ _ _

@[simp]
theorem restrict_rfl (M : PartialFlowModule P C S) : M.restrict subset_rfl = M := (rfl)

@[simp]
theorem restrict_restrict (M : PartialFlowModule P C S) (hTS : T ⊆ S) (hUT : U ⊆ T) :
    (M.restrict hTS).restrict hUT = M.restrict (hUT.trans hTS) := (rfl)

/-- A map of partial flow modules on `S`: maps between their objects at the triples of `S` that
commute with the product and face maps. -/
@[ext]
structure Hom (M M' : PartialFlowModule P C S) where
  /-- The map at a triple of `S`. -/
  app (t : Triple P) (ht : t ∈ S) : M.obj t ht ⟶ M'.obj t ht
  /-- The maps commute with the product maps. -/
  prod {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (ht : t ∈ S) (h₁ : t₁ ∈ S) (h₂ : t₂ ∈ S) :
    (app t₁ h₁ ⊗ₘ app t₂ h₂) ≫ M'.prod h ht h₁ h₂ = M.prod h ht h₁ h₂ ≫ app t ht
  /-- The maps commute with the face maps. -/
  face {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (ht : t ∈ S) (h' : t' ∈ S) :
    app t' h' ≫ M'.face h ht h' = M.face h ht h' ≫ app t ht

attribute [reassoc] Hom.prod Hom.face

/-- The restriction of a map of partial flow modules on `S` to a subset `T` of `S`. -/
@[expose, simps]
def Hom.restrict {M M' : PartialFlowModule P C S} (f : M.Hom M') (hTS : T ⊆ S) :
    (M.restrict hTS).Hom (M'.restrict hTS) where
  app t ht := f.app t (hTS ht)
  prod h _ _ _ := f.prod h _ _ _
  face h _ _ := f.face h _ _

end PartialFlowModule

namespace FlowModule

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The restriction of a flow module to a set `S` of triples, as a partial flow module on `S`. -/
-- Reducible, so that its objects are `W.obj t` at reducible transparency, and maps into them
-- compose with maps out of `W.obj t` in rewriting.
@[expose, reducible, simps]
def toPartial (W : FlowModule P C) (S : Set (Triple P)) : PartialFlowModule P C S where
  obj t _ := W.obj t
  prod h _ _ _ := W.prod h
  face h _ _ := W.face h
  prod_assoc _ _ _ _ _ _ _ _ _ _ := W.prod_assoc _ _ _ _
  face_face hjk _ _ _ _ _ _ _ _ := W.face_face hjk _ _ _ _
  prod_face_left _ _ _ _ _ _ _ _ _ := W.prod_face_left _ _ _ _
  prod_face_right _ _ _ _ _ _ _ _ _ := W.prod_face_right _ _ _ _

@[simp]
theorem toPartial_restrict (W : FlowModule P C) {S T : Set (Triple P)} (hTS : T ⊆ S) :
    (W.toPartial S).restrict hTS = W.toPartial T := (rfl)

end FlowModule

/-! ### The extension by zero -/

namespace PartialFlowModule

open ZeroObject

variable {C : Type*} [Category C] [MonoidalCategory C] [HasZeroObject C]
  {S T : Set (Triple P)} (M : PartialFlowModule P C S)

open Classical in
/-- The objects of the extension by zero: those of `M` on `S`, and `0` off `S`. -/
noncomputable def extendObj (t : Triple P) : C :=
  if h : t ∈ S then M.obj t h else 0

/-- On `S`, the object of the extension by zero is that of `M`. -/
theorem extendObj_of_mem {t : Triple P} (ht : t ∈ S) : M.extendObj t = M.obj t ht :=
  dite_eq_left ht

/-- The identification of the object of the extension by zero with that of `M`, on `S`. -/
noncomputable def extendObjIso {t : Triple P} (ht : t ∈ S) : M.extendObj t ≅ M.obj t ht :=
  eqToIso (M.extendObj_of_mem ht)

theorem extendObjIso_hom {t : Triple P} (ht : t ∈ S) :
    (M.extendObjIso ht).hom = eqToHom (M.extendObj_of_mem ht) := (rfl)

theorem extendObjIso_inv {t : Triple P} (ht : t ∈ S) :
    (M.extendObjIso ht).inv = eqToHom (M.extendObj_of_mem ht).symm := (rfl)

/-- Off `S`, the object of the extension by zero is zero. -/
theorem isZero_extendObj {t : Triple P} (ht : t ∉ S) : IsZero (M.extendObj t) := by
  rw [extendObj, dite_eq_right ht]
  exact isZero_zero C

variable [HasZeroMorphisms C]

open Classical in
/-- The product maps of the extension by zero: those of `M` when the three triples lie in `S`,
and `0` otherwise. -/
noncomputable def extendProd {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    M.extendObj t₁ ⊗ M.extendObj t₂ ⟶ M.extendObj t :=
  if hm : t ∈ S ∧ t₁ ∈ S ∧ t₂ ∈ S then
    ((M.extendObjIso hm.2.1).hom ⊗ₘ (M.extendObjIso hm.2.2).hom) ≫ M.prod h hm.1 hm.2.1 hm.2.2 ≫
      (M.extendObjIso hm.1).inv
  else 0

open Classical in
/-- The face maps of the extension by zero: those of `M` when both triples lie in `S`, and `0`
otherwise. -/
noncomputable def extendFace {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    M.extendObj t' ⟶ M.extendObj t :=
  if hm : t ∈ S ∧ t' ∈ S then
    (M.extendObjIso hm.2).hom ≫ M.face h hm.1 hm.2 ≫ (M.extendObjIso hm.1).inv
  else 0

variable {M}

/-- When its three triples lie in `S`, a product map of the extension by zero is that of `M`. -/
theorem extendProd_of_mem {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (ht : t ∈ S) (h₁ : t₁ ∈ S)
    (h₂ : t₂ ∈ S) :
    M.extendProd h = ((M.extendObjIso h₁).hom ⊗ₘ (M.extendObjIso h₂).hom) ≫ M.prod h ht h₁ h₂ ≫
      (M.extendObjIso ht).inv :=
  dite_eq_left ⟨ht, h₁, h₂⟩

/-- When both its triples lie in `S`, a face map of the extension by zero is that of `M`. -/
theorem extendFace_of_mem {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (ht : t ∈ S)
    (h' : t' ∈ S) :
    M.extendFace h = (M.extendObjIso h').hom ≫ M.face h ht h' ≫ (M.extendObjIso ht).inv :=
  dite_eq_left ⟨ht, h'⟩

/-- When one of its triples lies off `S`, a product map of the extension by zero is zero. -/
theorem extendProd_of_notMem {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂)
    (hm : ¬(t ∈ S ∧ t₁ ∈ S ∧ t₂ ∈ S)) : M.extendProd h = 0 :=
  dite_eq_right hm

/-- When one of its triples lies off `S`, a face map of the extension by zero is zero. -/
theorem extendFace_of_notMem {t t' : Triple P} {k : ℕ} (h : t.IsFace k t')
    (hm : ¬(t ∈ S ∧ t' ∈ S)) : M.extendFace h = 0 :=
  dite_eq_right hm

variable [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
  [∀ X : C, (tensorRight X).PreservesZeroMorphisms]

section Identities

variable (hS : Triple.IsFactorConvex S)
include hS

/-- The product maps of the extension by zero satisfy `FlowModule.prod_assoc`. -/
theorem extendProd_assoc {t t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂)
    (h : t.IsProd t₁₂ t₃) (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) :
    (M.extendProd h₁₂ ▷ M.extendObj t₃) ≫ M.extendProd h =
      (α_ _ _ _).hom ≫ (M.extendObj t₁ ◁ M.extendProd h₂₃) ≫ M.extendProd h' := by
  by_cases ht : t ∈ S
  swap; · exact (M.isZero_extendObj ht).eq_of_tgt _ _
  by_cases ht₁ : t₁ ∈ S
  swap; · exact ((tensorRight _).map_isZero ((tensorRight _).map_isZero
    (M.isZero_extendObj ht₁))).eq_of_src _ _
  by_cases ht₂ : t₂ ∈ S
  swap; · exact ((tensorRight _).map_isZero ((tensorLeft _).map_isZero
    (M.isZero_extendObj ht₂))).eq_of_src _ _
  by_cases ht₃ : t₃ ∈ S
  swap; · exact ((tensorLeft _).map_isZero (M.isZero_extendObj ht₃)).eq_of_src _ _
  have ht₁₂ := hS.prod_left h h₁₂ ht ht₁ ht₂ ht₃
  have ht₂₃ := hS.prod_right h' h₂₃ ht ht₁ ht₂ ht₃
  rw [extendProd_of_mem h₁₂ ht₁₂ ht₁ ht₂, extendProd_of_mem h ht ht₁₂ ht₃,
    extendProd_of_mem h₂₃ ht₂₃ ht₂ ht₃, extendProd_of_mem h' ht ht₁ ht₂₃]
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_whiskerRight_assoc,
    reassoc_of% (M.prod_assoc h₁₂ h h₂₃ h' ht ht₁ ht₂ ht₃ ht₁₂ ht₂₃),
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

omit [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
  [∀ X : C, (tensorRight X).PreservesZeroMorphisms] in
/-- The face maps of the extension by zero satisfy `FlowModule.face_face`. -/
theorem extendFace_extendFace {t t₁ t₂ t₃ : Triple P} {j k : ℕ} (hjk : j < k)
    (h₁ : t.IsFace k t₁) (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂) :
    M.extendFace h₂ ≫ M.extendFace h₁ = M.extendFace h₄ ≫ M.extendFace h₃ := by
  by_cases ht : t ∈ S
  swap; · exact (M.isZero_extendObj ht).eq_of_tgt _ _
  by_cases ht₂ : t₂ ∈ S
  swap; · exact (M.isZero_extendObj ht₂).eq_of_src _ _
  have ht₁ := hS.face_face h₁ h₂ ht ht₂
  have ht₃ := hS.face_face h₃ h₄ ht ht₂
  rw [extendFace_of_mem h₁ ht ht₁, extendFace_of_mem h₂ ht₁ ht₂, extendFace_of_mem h₃ ht ht₃,
    extendFace_of_mem h₄ ht₃ ht₂]
  simp [M.face_face hjk h₁ h₂ h₃ h₄ ht ht₁ ht₂ ht₃]

/-- The extension by zero satisfies `FlowModule.prod_face_left`. -/
theorem extendFace_whiskerRight_extendProd {t t₁ t₂ t' t₁' : Triple P} {j : ℕ}
    (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') :
    (M.extendFace h₁ ▷ M.extendObj t₂) ≫ M.extendProd h = M.extendProd h' ≫ M.extendFace hf := by
  by_cases ht : t ∈ S
  swap; · exact (M.isZero_extendObj ht).eq_of_tgt _ _
  by_cases ht₁' : t₁' ∈ S
  swap; · exact ((tensorRight _).map_isZero (M.isZero_extendObj ht₁')).eq_of_src _ _
  by_cases ht₂ : t₂ ∈ S
  swap; · exact ((tensorLeft _).map_isZero (M.isZero_extendObj ht₂)).eq_of_src _ _
  have ht₁ := hS.prod_face_left h h₁ ht ht₁' ht₂
  have ht' := hS.face_prod hf h' ht ht₁' ht₂
  rw [extendFace_of_mem h₁ ht₁ ht₁', extendProd_of_mem h ht ht₁ ht₂,
    extendProd_of_mem h' ht' ht₁' ht₂, extendFace_of_mem hf ht ht']
  rw [whiskerRight_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_whiskerRight_assoc,
    reassoc_of% (M.prod_face_left h₁ h h' hf ht ht₁ ht₂ ht' ht₁')]

/-- The extension by zero satisfies `FlowModule.prod_face_right`. -/
theorem whiskerLeft_extendFace_extendProd {t t₁ t₂ t' t₂' : Triple P} {j : ℕ}
    (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂')
    (hf : t.IsFace (t₁.n + j) t') :
    (M.extendObj t₁ ◁ M.extendFace h₂) ≫ M.extendProd h = M.extendProd h' ≫ M.extendFace hf := by
  by_cases ht : t ∈ S
  swap; · exact (M.isZero_extendObj ht).eq_of_tgt _ _
  by_cases ht₁ : t₁ ∈ S
  swap; · exact ((tensorRight _).map_isZero (M.isZero_extendObj ht₁)).eq_of_src _ _
  by_cases ht₂' : t₂' ∈ S
  swap; · exact ((tensorLeft _).map_isZero (M.isZero_extendObj ht₂')).eq_of_src _ _
  have ht₂ := hS.prod_face_right h h₂ ht ht₁ ht₂'
  have ht' := hS.face_prod hf h' ht ht₁ ht₂'
  rw [extendFace_of_mem h₂ ht₂ ht₂', extendProd_of_mem h ht ht₁ ht₂,
    extendProd_of_mem h' ht' ht₁ ht₂', extendFace_of_mem hf ht ht']
  rw [whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_whiskerLeft_assoc,
    reassoc_of% (M.prod_face_right h₂ h h' hf ht ht₁ ht₂ ht' ht₂')]

end Identities

variable (M) in
/-- The extension by zero of a partial flow module `M` on a factor-convex set `S` of triples:
the flow module whose object is that of `M` on `S` and `0` off `S`, and whose product and face
maps are those of `M` when all their triples lie in `S`, and `0` otherwise. -/
@[expose, simps]
noncomputable def extend (hS : Triple.IsFactorConvex S) : FlowModule P C where
  obj := M.extendObj
  prod := M.extendProd
  face := M.extendFace
  prod_assoc := extendProd_assoc hS
  face_face := extendFace_extendFace hS
  prod_face_left := extendFace_whiskerRight_extendProd hS
  prod_face_right := whiskerLeft_extendFace_extendProd hS

/-- Restricting the extension by zero of `M` to a subset `T` of `S` gives the restriction of `M`
to `T`. -/
theorem toPartial_extend (hS : Triple.IsFactorConvex S) (hTS : T ⊆ S) :
    (M.extend hS).toPartial T = M.restrict hTS := by
  refine ext (funext fun t ↦ funext fun ht ↦ M.extendObj_of_mem (hTS ht)) (fun h ht h₁ h₂ ↦ ?_)
    (fun h ht h' ↦ ?_)
  · rw [FlowModule.toPartial_prod, extend_prod, restrict_prod,
      extendProd_of_mem h (hTS ht) (hTS h₁) (hTS h₂)]
    simp only [extendObjIso_hom, extendObjIso_inv, TauCeti.eqToHom_tensorHom_eqToHom]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  · rw [FlowModule.toPartial_face, extend_face, restrict_face,
      extendFace_of_mem h (hTS ht) (hTS h')]
    simp only [extendObjIso_hom, extendObjIso_inv]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

/-- Extending the restriction of `M` to a factor-convex subset `T` of `S`, and extending `M`,
give flow modules that agree on `T`. -/
theorem toPartial_extend_restrict (hS : Triple.IsFactorConvex S) (hTS : T ⊆ S)
    (hT : Triple.IsFactorConvex T) :
    ((M.restrict hTS).extend hT).toPartial T = (M.extend hS).toPartial T := by
  rw [toPartial_extend hS hTS, toPartial_extend hT subset_rfl, restrict_restrict]

/-- The support of the extension by zero of a partial flow module on `S` lies in the support
of every flow module whose support contains `S`. -/
theorem support_extend_subset (hS : Triple.IsFactorConvex S) {W : FlowModule P C}
    (hSW : S ⊆ W.support IsZero) :
    (M.extend hS).support IsZero ⊆ W.support IsZero :=
  (M.extend hS).support_subset IsZero
    (fun _ ht ↦ hSW (by_contra fun h ↦ ht (M.isZero_extendObj h)))
    (W.prod_mem_support IsZero) (W.face_mem_support IsZero)

/-- Partial flow modules of cochain complexes of modules extend by zero. -/
noncomputable example {R : Type v} [CommRing R] {S : Set (Triple P)}
    (M : PartialFlowModule P (CochainComplex (ModuleCat.{v} R) ℤ) S)
    (hS : Triple.IsFactorConvex S) : FlowModule P (CochainComplex (ModuleCat.{v} R) ℤ) :=
  M.extend hS

end PartialFlowModule

end SymplecticGeometry

end
