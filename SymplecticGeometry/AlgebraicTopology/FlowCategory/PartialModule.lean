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
# Partial flow modules: adding one triple, and the extension by zero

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
  `FlowModule.toPartial`, the restriction of a flow module. When two partial flow modules have
  equal restrictions to the intersection of their sets,
  `PartialFlowModule.obj_eq_of_restrict_eq`, `PartialFlowModule.prod_heq_of_restrict_eq` and
  `PartialFlowModule.face_heq_of_restrict_eq` compare their objects and maps there.
* `PartialFlowModule.Hom M M'`: the maps of partial flow modules on `S`, with their restriction
  `PartialFlowModule.Hom.restrict`; `PartialFlowModule.Hom.app_heq_of_restrict_heq` compares
  the components of two maps whose restrictions to an intersection agree.
* `PartialFlowModule.objOr M X`: the objects of `M` on `S`, completed by `X` off `S`, with the
  identifications `PartialFlowModule.objOrIso` and `PartialFlowModule.objOrIsoOfNotMem`.
* `PartialFlowModule.conj_prod_assoc`, `PartialFlowModule.conj_face_face`,
  `PartialFlowModule.conj_prod_face_left` and `PartialFlowModule.conj_prod_face_right` carry
  the identities of a flow module over to the maps of `M` conjugated by any family of
  isomorphisms onto its objects; both constructions below rest on them, with the
  identifications `objOrIso`, and so does the gluing of partial flow modules.
* `PartialFlowModule.InsertData M t`: an object to put at a triple `t`, with product and face
  maps into it from the objects of `M` and the identities of a flow module with target `t`.
  `PartialFlowModule.InsertData.toPartialFlowModule`: the partial flow module on `insert t S`
  that they give when `t` is a source of no product or face map within `insert t S`;
  `PartialFlowModule.InsertData.restrict_toPartialFlowModule` says that it restricts to `M`,
  and `PartialFlowModule.InsertData.toPartialFlowModule_obj_self`,
  `PartialFlowModule.InsertData.toPartialFlowModule_prod_self` and
  `PartialFlowModule.InsertData.toPartialFlowModule_face_self` give it at `t` for `t ∉ S`.
  `PartialFlowModule.InsertData.toPartialFlowModuleHom`: a map from it to a flow module `W` on
  `insert t S`, from a map to `W` on `S` and a map to `W.obj t` that commutes with the product
  and face maps into `t`; `PartialFlowModule.InsertData.homApp_of_mem` and
  `PartialFlowModule.InsertData.homApp_self` give its components.
* `PartialFlowModule.extend M hS`: the extension by zero of `M`, a flow module in a category with
  a zero object whose tensor products preserve zero morphisms in each variable, such as cochain
  complexes of modules (by Tau Ceti's `HomologicalComplex.monoidalPreadditive`). Its objects
  are `M.objOr 0`, and its maps `PartialFlowModule.extendProd` and
  `PartialFlowModule.extendFace`; `PartialFlowModule.objOrIso`,
  `PartialFlowModule.isZero_objOr_zero`, `PartialFlowModule.extendProd_of_mem`,
  `PartialFlowModule.extendProd_of_notMem`, `PartialFlowModule.extendFace_of_mem` and
  `PartialFlowModule.extendFace_of_notMem` give them on and off `S`.
  `PartialFlowModule.extendObjIso` identifies its objects on `S` with those of `M`, and
  `PartialFlowModule.extend_prod_of_mem` and `PartialFlowModule.extend_face_of_mem` give its
  product and face maps on `S` through it.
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

/-- Maps between equal pairs of partial flow modules are equal up to the identification of their
types exactly when their components are. -/
theorem Hom.heq_iff_app_heq {M₁ M₂ N₁ N₂ : PartialFlowModule P C S} (hM : M₁ = M₂) (hN : N₁ = N₂)
    {f₁ : M₁.Hom N₁} {f₂ : M₂.Hom N₂} : f₁ ≍ f₂ ↔ ∀ t ht, f₁.app t ht ≍ f₂.app t ht := by
  subst hM hN
  refine ⟨fun h ↦ by rw [eq_of_heq h]; exact fun _ _ ↦ .rfl, fun h ↦ heq_of_eq ?_⟩
  ext t ht
  exact eq_of_heq (h t ht)

/-! ### Partial flow modules that agree on an overlap -/

section Overlap

variable {S₁ S₂ : Set (Triple P)} {M₁ : PartialFlowModule P C S₁}
  {M₂ : PartialFlowModule P C S₂}
  (hM : M₁.restrict Set.inter_subset_left = M₂.restrict (Set.inter_subset_right : S₁ ∩ S₂ ⊆ S₂))
include hM

/-- Partial flow modules with equal restrictions to `S₁ ∩ S₂` have the same object at a triple
of `S₁ ∩ S₂`. -/
theorem obj_eq_of_restrict_eq {t : Triple P} (h₁ : t ∈ S₁) (h₂ : t ∈ S₂) :
    M₁.obj t h₁ = M₂.obj t h₂ :=
  congrFun (congrFun (congrArg PartialFlowModule.obj hM) t) ⟨h₁, h₂⟩

/-- Partial flow modules with equal restrictions to `S₁ ∩ S₂` have the same product maps between
triples of `S₁ ∩ S₂`, up to the identification of their sources and targets. -/
theorem prod_heq_of_restrict_eq {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (ht : t ∈ S₁)
    (ht₁ : t₁ ∈ S₁) (ht₂ : t₂ ∈ S₁) (ht' : t ∈ S₂) (ht₁' : t₁ ∈ S₂) (ht₂' : t₂ ∈ S₂) :
    M₁.prod h ht ht₁ ht₂ ≍ M₂.prod h ht' ht₁' ht₂' :=
  congr_arg_heq (fun N ↦ N.prod h ⟨ht, ht'⟩ ⟨ht₁, ht₁'⟩ ⟨ht₂, ht₂'⟩) hM

/-- Partial flow modules with equal restrictions to `S₁ ∩ S₂` have the same face maps between
triples of `S₁ ∩ S₂`, up to the identification of their sources and targets. -/
theorem face_heq_of_restrict_eq {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (ht : t ∈ S₁)
    (ht' : t' ∈ S₁) (hu : t ∈ S₂) (hu' : t' ∈ S₂) : M₁.face h ht ht' ≍ M₂.face h hu hu' :=
  congr_arg_heq (fun N ↦ N.face h ⟨ht, hu⟩ ⟨ht', hu'⟩) hM

/-- Take maps `f₁` and `f₂` out of partial flow modules with equal restrictions to `S₁ ∩ S₂`, into
partial flow modules with equal restrictions to `S₁ ∩ S₂`. If the restrictions of `f₁` and `f₂`
to `S₁ ∩ S₂` agree up to the identification of their types, then `f₁` and `f₂` have the same
component at each triple of `S₁ ∩ S₂`, up to the identification of its source and target. -/
theorem Hom.app_heq_of_restrict_heq {N₁ : PartialFlowModule P C S₁}
    {N₂ : PartialFlowModule P C S₂}
    (hN : N₁.restrict Set.inter_subset_left = N₂.restrict (Set.inter_subset_right : S₁ ∩ S₂ ⊆ S₂))
    {f₁ : M₁.Hom N₁} {f₂ : M₂.Hom N₂}
    (hf : f₁.restrict (Set.inter_subset_left : S₁ ∩ S₂ ⊆ S₁) ≍
      f₂.restrict (Set.inter_subset_right : S₁ ∩ S₂ ⊆ S₂)) {t : Triple P} (h₁ : t ∈ S₁)
    (h₂ : t ∈ S₂) : f₁.app t h₁ ≍ f₂.app t h₂ :=
  (Hom.heq_iff_app_heq hM hN).1 hf t ⟨h₁, h₂⟩

end Overlap

/-! ### Objects off `S` -/

section ObjOr

variable (M : PartialFlowModule P C S) (X : C)

open Classical in
/-- The objects of `M` at the triples of `S`, completed by `X` at the other triples. -/
noncomputable def objOr (u : Triple P) : C :=
  if h : u ∈ S then M.obj u h else X

variable {u : Triple P}

/-- On `S`, `M.objOr X` is the object of `M`. -/
theorem objOr_of_mem (hu : u ∈ S) : M.objOr X u = M.obj u hu :=
  dite_eq_left hu

/-- Off `S`, `M.objOr X` is `X`. -/
theorem objOr_of_notMem (hu : u ∉ S) : M.objOr X u = X :=
  dite_eq_right hu

/-- The identification of `M.objOr X u` with the object of `M` at `u ∈ S`. -/
noncomputable def objOrIso (hu : u ∈ S) : M.objOr X u ≅ M.obj u hu :=
  eqToIso (M.objOr_of_mem X hu)

/-- The identification of `M.objOr X u` with `X`, for `u ∉ S`. -/
noncomputable def objOrIsoOfNotMem (hu : u ∉ S) : M.objOr X u ≅ X :=
  eqToIso (M.objOr_of_notMem X hu)

theorem objOrIso_hom (hu : u ∈ S) : (M.objOrIso X hu).hom = eqToHom (M.objOr_of_mem X hu) :=
  (rfl)

theorem objOrIso_inv (hu : u ∈ S) :
    (M.objOrIso X hu).inv = eqToHom (M.objOr_of_mem X hu).symm := (rfl)

theorem objOrIsoOfNotMem_hom (hu : u ∉ S) :
    (M.objOrIsoOfNotMem X hu).hom = eqToHom (M.objOr_of_notMem X hu) := (rfl)

theorem objOrIsoOfNotMem_inv (hu : u ∉ S) :
    (M.objOrIsoOfNotMem X hu).inv = eqToHom (M.objOr_of_notMem X hu).symm := (rfl)

variable {M X}

/-- A product map of `M`, conjugated by the identifications `objOrIso`, is the product map of `M`
up to the identification of its source and target. -/
theorem objOrIso_prod_heq {u₁ u₂ : Triple P} (h : u.IsProd u₁ u₂) (hu : u ∈ S) (h₁ : u₁ ∈ S)
    (h₂ : u₂ ∈ S) :
    ((M.objOrIso X h₁).hom ⊗ₘ (M.objOrIso X h₂).hom) ≫ M.prod h hu h₁ h₂ ≫
      (M.objOrIso X hu).inv ≍ M.prod h hu h₁ h₂ := by
  simp only [objOrIso_hom, objOrIso_inv, TauCeti.eqToHom_tensorHom_eqToHom]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

/-- A face map of `M`, conjugated by the identifications `objOrIso`, is the face map of `M` up to
the identification of its source and target. -/
theorem objOrIso_face_heq {u' : Triple P} {k : ℕ} (h : u.IsFace k u') (hu : u ∈ S)
    (h' : u' ∈ S) :
    (M.objOrIso X h').hom ≫ M.face h hu h' ≫ (M.objOrIso X hu).inv ≍ M.face h hu h' := by
  simp only [objOrIso_hom, objOrIso_inv]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

end ObjOr

/-! ### Maps conjugated by isomorphisms

The four lemmas below say that the identities of a flow module, for maps `p`, `p'`, `f`, … into
an object `W` together with the maps of `M` between triples of `S`, carry over to the maps of `M`
conjugated by isomorphisms `e u hu : A u hu ≅ M.obj u hu`, composed with `g : W ⟶ Y`. The
extension of `M` across one triple and its extension by zero use them with `e := M.objOrIso X`,
and the glued partial flow module with the identifications of its objects with those of one
`M i`. -/

section Conj

variable {M : PartialFlowModule P C S} {A : ∀ u, u ∈ S → C} (e : ∀ u hu, A u hu ≅ M.obj u hu)

/-- The identity `FlowModule.prod_assoc` for maps `p`, `p'` into `W` carries over to their
conjugates by the isomorphisms `e` followed by `g : W ⟶ Y`. -/
theorem conj_prod_assoc {t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} {Y W : C} (g : W ⟶ Y)
    (h₁₂ : t₁₂.IsProd t₁ t₂) (h₂₃ : t₂₃.IsProd t₂ t₃) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (ht₃ : t₃ ∈ S) (ht₁₂ : t₁₂ ∈ S) (ht₂₃ : t₂₃ ∈ S) (p : M.obj t₁₂ ht₁₂ ⊗ M.obj t₃ ht₃ ⟶ W)
    (p' : M.obj t₁ ht₁ ⊗ M.obj t₂₃ ht₂₃ ⟶ W)
    (hp : (M.prod h₁₂ ht₁₂ ht₁ ht₂ ▷ M.obj t₃ ht₃) ≫ p =
      (α_ _ _ _).hom ≫ (M.obj t₁ ht₁ ◁ M.prod h₂₃ ht₂₃ ht₂ ht₃) ≫ p') :
    ((((e t₁ ht₁).hom ⊗ₘ (e t₂ ht₂).hom) ≫ M.prod h₁₂ ht₁₂ ht₁ ht₂ ≫
        (e t₁₂ ht₁₂).inv) ▷ A t₃ ht₃) ≫ ((e t₁₂ ht₁₂).hom ⊗ₘ (e t₃ ht₃).hom) ≫ p ≫ g =
      (α_ _ _ _).hom ≫ (A t₁ ht₁ ◁ (((e t₂ ht₂).hom ⊗ₘ (e t₃ ht₃).hom) ≫
        M.prod h₂₃ ht₂₃ ht₂ ht₃ ≫ (e t₂₃ ht₂₃).inv)) ≫
        ((e t₁ ht₁).hom ⊗ₘ (e t₂₃ ht₂₃).hom) ≫ p' ≫ g := by
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_whiskerRight_assoc, reassoc_of% hp, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- The identity `FlowModule.face_face` for maps `f₁`, `f₃` into `W` carries over to their
conjugates by the isomorphisms `e` followed by `g : W ⟶ Y`. -/
theorem conj_face_face {t₁ t₂ t₃ : Triple P} {j k : ℕ} {Y W : C} (g : W ⟶ Y)
    (h₂ : t₁.IsFace j t₂) (h₄ : t₃.IsFace k t₂) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht₃ : t₃ ∈ S)
    (f₁ : M.obj t₁ ht₁ ⟶ W) (f₃ : M.obj t₃ ht₃ ⟶ W)
    (hf : M.face h₂ ht₁ ht₂ ≫ f₁ = M.face h₄ ht₃ ht₂ ≫ f₃) :
    ((e t₂ ht₂).hom ≫ M.face h₂ ht₁ ht₂ ≫ (e t₁ ht₁).inv) ≫ (e t₁ ht₁).hom ≫ f₁ ≫ g =
      ((e t₂ ht₂).hom ≫ M.face h₄ ht₃ ht₂ ≫ (e t₃ ht₃).inv) ≫ (e t₃ ht₃).hom ≫ f₃ ≫ g := by
  simp [reassoc_of% hf]

/-- The identity `FlowModule.prod_face_left` for maps `p`, `f` into `W` carries over to their
conjugates by the isomorphisms `e` followed by `g : W ⟶ Y`. -/
theorem conj_prod_face_left {t₁ t₂ t' t₁' : Triple P} {j : ℕ} {Y W : C} (g : W ⟶ Y)
    (h₁ : t₁.IsFace j t₁') (h' : t'.IsProd t₁' t₂) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht' : t' ∈ S)
    (ht₁' : t₁' ∈ S) (p : M.obj t₁ ht₁ ⊗ M.obj t₂ ht₂ ⟶ W) (f : M.obj t' ht' ⟶ W)
    (hp : (M.face h₁ ht₁ ht₁' ▷ M.obj t₂ ht₂) ≫ p = M.prod h' ht' ht₁' ht₂ ≫ f) :
    (((e t₁' ht₁').hom ≫ M.face h₁ ht₁ ht₁' ≫ (e t₁ ht₁).inv) ▷ A t₂ ht₂) ≫
        ((e t₁ ht₁).hom ⊗ₘ (e t₂ ht₂).hom) ≫ p ≫ g =
      (((e t₁' ht₁').hom ⊗ₘ (e t₂ ht₂).hom) ≫ M.prod h' ht' ht₁' ht₂ ≫ (e t' ht').inv) ≫
        (e t' ht').hom ≫ f ≫ g := by
  rw [whiskerRight_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_whiskerRight_assoc, reassoc_of% hp]

/-- The identity `FlowModule.prod_face_right` for maps `p`, `f` into `W` carries over to their
conjugates by the isomorphisms `e` followed by `g : W ⟶ Y`. -/
theorem conj_prod_face_right {t₁ t₂ t' t₂' : Triple P} {j : ℕ} {Y W : C} (g : W ⟶ Y)
    (h₂ : t₂.IsFace j t₂') (h' : t'.IsProd t₁ t₂') (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht' : t' ∈ S)
    (ht₂' : t₂' ∈ S) (p : M.obj t₁ ht₁ ⊗ M.obj t₂ ht₂ ⟶ W) (f : M.obj t' ht' ⟶ W)
    (hp : (M.obj t₁ ht₁ ◁ M.face h₂ ht₂ ht₂') ≫ p = M.prod h' ht' ht₁ ht₂' ≫ f) :
    (A t₁ ht₁ ◁ ((e t₂' ht₂').hom ≫ M.face h₂ ht₂ ht₂' ≫ (e t₂ ht₂).inv)) ≫
        ((e t₁ ht₁).hom ⊗ₘ (e t₂ ht₂).hom) ≫ p ≫ g =
      (((e t₁ ht₁).hom ⊗ₘ (e t₂' ht₂').hom) ≫ M.prod h' ht' ht₁ ht₂' ≫ (e t' ht').inv) ≫
        (e t' ht').hom ≫ f ≫ g := by
  rw [whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_whiskerLeft_assoc, reassoc_of% hp]

end Conj

/-! ### Adding one triple -/

/-- The data that extends a partial flow module `M` on `S` across one more triple `t`: an object
`X` to sit at `t`, product maps and face maps into `X` from the objects of `M`, and the identities
of a flow module whose target triple is `t` and whose other triples lie in `S`. -/
structure InsertData (M : PartialFlowModule P C S) (t : Triple P) where
  /-- The object at the new triple. -/
  X : C
  /-- The product map into `X` that breaks `t` at the vertex `t₁.n`. -/
  prod {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ S) (h₂ : t₂ ∈ S) :
    M.obj t₁ h₁ ⊗ M.obj t₂ h₂ ⟶ X
  /-- The face map into `X` at the interior vertex `k`. -/
  face {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : t' ∈ S) : M.obj t' h' ⟶ X
  /-- The identity `FlowModule.prod_assoc`, with target `t`. -/
  prod_assoc {t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃)
    (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (ht₃ : t₃ ∈ S) (ht₁₂ : t₁₂ ∈ S) (ht₂₃ : t₂₃ ∈ S) :
    (M.prod h₁₂ ht₁₂ ht₁ ht₂ ▷ M.obj t₃ ht₃) ≫ prod h ht₁₂ ht₃ =
      (α_ _ _ _).hom ≫ (M.obj t₁ ht₁ ◁ M.prod h₂₃ ht₂₃ ht₂ ht₃) ≫ prod h' ht₁ ht₂₃
  /-- The identity `FlowModule.face_face`, with target `t`. -/
  face_face {t₁ t₂ t₃ : Triple P} {j k : ℕ} (hjk : j < k) (h₁ : t.IsFace k t₁)
    (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂) (ht₁ : t₁ ∈ S)
    (ht₂ : t₂ ∈ S) (ht₃ : t₃ ∈ S) :
    M.face h₂ ht₁ ht₂ ≫ face h₁ ht₁ = M.face h₄ ht₃ ht₂ ≫ face h₃ ht₃
  /-- The identity `FlowModule.prod_face_left`, with target `t`. -/
  prod_face_left {t₁ t₂ t' t₁' : Triple P} {j : ℕ} (h₁ : t₁.IsFace j t₁')
    (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') (ht₁ : t₁ ∈ S)
    (ht₂ : t₂ ∈ S) (ht' : t' ∈ S) (ht₁' : t₁' ∈ S) :
    (M.face h₁ ht₁ ht₁' ▷ M.obj t₂ ht₂) ≫ prod h ht₁ ht₂ = M.prod h' ht' ht₁' ht₂ ≫ face hf ht'
  /-- The identity `FlowModule.prod_face_right`, with target `t`. -/
  prod_face_right {t₁ t₂ t' t₂' : Triple P} {j : ℕ} (h₂ : t₂.IsFace j t₂')
    (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂') (hf : t.IsFace (t₁.n + j) t') (ht₁ : t₁ ∈ S)
    (ht₂ : t₂ ∈ S) (ht' : t' ∈ S) (ht₂' : t₂' ∈ S) :
    (M.obj t₁ ht₁ ◁ M.face h₂ ht₂ ht₂') ≫ prod h ht₁ ht₂ = M.prod h' ht' ht₁ ht₂' ≫ face hf ht'

namespace InsertData

variable {M : PartialFlowModule P C S} {t : Triple P} (D : M.InsertData t)

open Classical in
/-- The product maps of the extension of `M` across `t`, whose sources lie in `S`: those of `M`
when the target lies in `S`, and those of `D` when it is `t`. -/
noncomputable def insertProd {u u₁ u₂ : Triple P} (h : u.IsProd u₁ u₂) (hu : u ∈ insert t S)
    (h₁ : u₁ ∈ S) (h₂ : u₂ ∈ S) : M.objOr D.X u₁ ⊗ M.objOr D.X u₂ ⟶ M.objOr D.X u :=
  ((M.objOrIso D.X h₁).hom ⊗ₘ (M.objOrIso D.X h₂).hom) ≫
    if hS : u ∈ S then M.prod h hS h₁ h₂ ≫ (M.objOrIso D.X hS).inv
    else D.prod (((Set.mem_insert_iff.1 hu).resolve_right hS) ▸ h) h₁ h₂ ≫
      (M.objOrIsoOfNotMem D.X hS).inv

open Classical in
/-- The face maps of the extension of `M` across `t`, whose sources lie in `S`: those of `M`
when the target lies in `S`, and those of `D` when it is `t`. -/
noncomputable def insertFace {u u' : Triple P} {k : ℕ} (h : u.IsFace k u') (hu : u ∈ insert t S)
    (h' : u' ∈ S) : M.objOr D.X u' ⟶ M.objOr D.X u :=
  (M.objOrIso D.X h').hom ≫
    if hS : u ∈ S then M.face h hS h' ≫ (M.objOrIso D.X hS).inv
    else D.face (((Set.mem_insert_iff.1 hu).resolve_right hS) ▸ h) h' ≫
      (M.objOrIsoOfNotMem D.X hS).inv

/-- When its target lies in `S`, a product map of the extension of `M` across `t` is that of
`M`. -/
theorem insertProd_of_mem {u u₁ u₂ : Triple P} (h : u.IsProd u₁ u₂) (hu : u ∈ S) (h₁ : u₁ ∈ S)
    (h₂ : u₂ ∈ S) :
    D.insertProd h (Set.mem_insert_of_mem t hu) h₁ h₂ =
      ((M.objOrIso D.X h₁).hom ⊗ₘ (M.objOrIso D.X h₂).hom) ≫ M.prod h hu h₁ h₂ ≫
        (M.objOrIso D.X hu).inv := by
  rw [insertProd, dite_eq_left hu]

/-- A product map of the extension of `M` across `t ∉ S` into `t` is that of `D`. -/
theorem insertProd_of_notMem {u₁ u₂ : Triple P} (ht : t ∉ S) (h : t.IsProd u₁ u₂) (h₁ : u₁ ∈ S)
    (h₂ : u₂ ∈ S) :
    D.insertProd h (Set.mem_insert t S) h₁ h₂ =
      ((M.objOrIso D.X h₁).hom ⊗ₘ (M.objOrIso D.X h₂).hom) ≫ D.prod h h₁ h₂ ≫
        (M.objOrIsoOfNotMem D.X ht).inv := by
  rw [insertProd, dite_eq_right ht]

/-- When its target lies in `S`, a face map of the extension of `M` across `t` is that of `M`. -/
theorem insertFace_of_mem {u u' : Triple P} {k : ℕ} (h : u.IsFace k u') (hu : u ∈ S)
    (h' : u' ∈ S) :
    D.insertFace h (Set.mem_insert_of_mem t hu) h' =
      (M.objOrIso D.X h').hom ≫ M.face h hu h' ≫ (M.objOrIso D.X hu).inv := by
  rw [insertFace, dite_eq_left hu]

/-- A face map of the extension of `M` across `t ∉ S` into `t` is that of `D`. -/
theorem insertFace_of_notMem {u' : Triple P} {k : ℕ} (ht : t ∉ S) (h : t.IsFace k u')
    (h' : u' ∈ S) :
    D.insertFace h (Set.mem_insert t S) h' =
      (M.objOrIso D.X h').hom ≫ D.face h h' ≫ (M.objOrIsoOfNotMem D.X ht).inv := by
  rw [insertFace, dite_eq_right ht]

section Identities

variable {u : Triple P}

/-- The product maps of the extension of `M` across `t` satisfy `FlowModule.prod_assoc`. -/
theorem insertProd_assoc {t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂)
    (h : u.IsProd t₁₂ t₃) (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : u.IsProd t₁ t₂₃) (hu : u ∈ insert t S)
    (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht₃ : t₃ ∈ S) (ht₁₂ : t₁₂ ∈ S) (ht₂₃ : t₂₃ ∈ S) :
    (D.insertProd h₁₂ (Set.mem_insert_of_mem t ht₁₂) ht₁ ht₂ ▷ M.objOr D.X t₃) ≫
        D.insertProd h hu ht₁₂ ht₃ =
      (α_ _ _ _).hom ≫
        (M.objOr D.X t₁ ◁ D.insertProd h₂₃ (Set.mem_insert_of_mem t ht₂₃) ht₂ ht₃) ≫
        D.insertProd h' hu ht₁ ht₂₃ := by
  rw [D.insertProd_of_mem h₁₂ ht₁₂, D.insertProd_of_mem h₂₃ ht₂₃]
  by_cases hS : u ∈ S
  · rw [D.insertProd_of_mem h hS, D.insertProd_of_mem h' hS]
    exact conj_prod_assoc (fun _ ↦ M.objOrIso D.X) _ h₁₂ h₂₃ ht₁ ht₂ ht₃ ht₁₂ ht₂₃ _ _
      (M.prod_assoc h₁₂ h h₂₃ h' hS ht₁ ht₂ ht₃ ht₁₂ ht₂₃)
  · obtain rfl : u = t := (Set.mem_insert_iff.1 hu).resolve_right hS
    rw [D.insertProd_of_notMem hS h, D.insertProd_of_notMem hS h']
    exact conj_prod_assoc (fun _ ↦ M.objOrIso D.X) _ h₁₂ h₂₃ ht₁ ht₂ ht₃ ht₁₂ ht₂₃ _ _
      (D.prod_assoc h₁₂ h h₂₃ h' ht₁ ht₂ ht₃ ht₁₂ ht₂₃)

/-- The face maps of the extension of `M` across `t` satisfy `FlowModule.face_face`. -/
theorem insertFace_insertFace {t₁ t₂ t₃ : Triple P} {j k : ℕ} (hjk : j < k)
    (h₁ : u.IsFace k t₁) (h₂ : t₁.IsFace j t₂) (h₃ : u.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂)
    (hu : u ∈ insert t S) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht₃ : t₃ ∈ S) :
    D.insertFace h₂ (Set.mem_insert_of_mem t ht₁) ht₂ ≫ D.insertFace h₁ hu ht₁ =
      D.insertFace h₄ (Set.mem_insert_of_mem t ht₃) ht₂ ≫ D.insertFace h₃ hu ht₃ := by
  rw [D.insertFace_of_mem h₂ ht₁, D.insertFace_of_mem h₄ ht₃]
  by_cases hS : u ∈ S
  · rw [D.insertFace_of_mem h₁ hS, D.insertFace_of_mem h₃ hS]
    exact conj_face_face (fun _ ↦ M.objOrIso D.X) _ h₂ h₄ ht₁ ht₂ ht₃ _ _
      (M.face_face hjk h₁ h₂ h₃ h₄ hS ht₁ ht₂ ht₃)
  · obtain rfl : u = t := (Set.mem_insert_iff.1 hu).resolve_right hS
    rw [D.insertFace_of_notMem hS h₁, D.insertFace_of_notMem hS h₃]
    exact conj_face_face (fun _ ↦ M.objOrIso D.X) _ h₂ h₄ ht₁ ht₂ ht₃ _ _
      (D.face_face hjk h₁ h₂ h₃ h₄ ht₁ ht₂ ht₃)

/-- The extension of `M` across `t` satisfies `FlowModule.prod_face_left`. -/
theorem insertFace_whiskerRight_insertProd {t₁ t₂ t' t₁' : Triple P} {j : ℕ}
    (h₁ : t₁.IsFace j t₁') (h : u.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : u.IsFace j t')
    (hu : u ∈ insert t S) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht' : t' ∈ S) (ht₁' : t₁' ∈ S) :
    (D.insertFace h₁ (Set.mem_insert_of_mem t ht₁) ht₁' ▷ M.objOr D.X t₂) ≫
        D.insertProd h hu ht₁ ht₂ =
      D.insertProd h' (Set.mem_insert_of_mem t ht') ht₁' ht₂ ≫ D.insertFace hf hu ht' := by
  rw [D.insertFace_of_mem h₁ ht₁, D.insertProd_of_mem h' ht']
  by_cases hS : u ∈ S
  · rw [D.insertProd_of_mem h hS, D.insertFace_of_mem hf hS]
    exact conj_prod_face_left (fun _ ↦ M.objOrIso D.X) _ h₁ h' ht₁ ht₂ ht' ht₁' _ _
      (M.prod_face_left h₁ h h' hf hS ht₁ ht₂ ht' ht₁')
  · obtain rfl : u = t := (Set.mem_insert_iff.1 hu).resolve_right hS
    rw [D.insertProd_of_notMem hS h, D.insertFace_of_notMem hS hf]
    exact conj_prod_face_left (fun _ ↦ M.objOrIso D.X) _ h₁ h' ht₁ ht₂ ht' ht₁' _ _
      (D.prod_face_left h₁ h h' hf ht₁ ht₂ ht' ht₁')

/-- The extension of `M` across `t` satisfies `FlowModule.prod_face_right`. -/
theorem whiskerLeft_insertFace_insertProd {t₁ t₂ t' t₂' : Triple P} {j : ℕ}
    (h₂ : t₂.IsFace j t₂') (h : u.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂')
    (hf : u.IsFace (t₁.n + j) t') (hu : u ∈ insert t S) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (ht' : t' ∈ S) (ht₂' : t₂' ∈ S) :
    (M.objOr D.X t₁ ◁ D.insertFace h₂ (Set.mem_insert_of_mem t ht₂) ht₂') ≫
        D.insertProd h hu ht₁ ht₂ =
      D.insertProd h' (Set.mem_insert_of_mem t ht') ht₁ ht₂' ≫ D.insertFace hf hu ht' := by
  rw [D.insertFace_of_mem h₂ ht₂, D.insertProd_of_mem h' ht']
  by_cases hS : u ∈ S
  · rw [D.insertProd_of_mem h hS, D.insertFace_of_mem hf hS]
    exact conj_prod_face_right (fun _ ↦ M.objOrIso D.X) _ h₂ h' ht₁ ht₂ ht' ht₂' _ _
      (M.prod_face_right h₂ h h' hf hS ht₁ ht₂ ht' ht₂')
  · obtain rfl : u = t := (Set.mem_insert_iff.1 hu).resolve_right hS
    rw [D.insertProd_of_notMem hS h, D.insertFace_of_notMem hS hf]
    exact conj_prod_face_right (fun _ ↦ M.objOrIso D.X) _ h₂ h' ht₁ ht₂ ht' ht₂' _ _
      (D.prod_face_right h₂ h h' hf ht₁ ht₂ ht' ht₂')

end Identities

variable (hprod : ∀ {u u₁ u₂ : Triple P}, u.IsProd u₁ u₂ → u ∈ insert t S → u₁ ∈ insert t S →
    u₂ ∈ insert t S → u₁ ≠ t ∧ u₂ ≠ t)
  (hface : ∀ {u u' : Triple P} {k : ℕ}, u.IsFace k u' → u ∈ insert t S → u' ∈ insert t S →
    u' ≠ t)

/-- The extension of a partial flow module `M` on `S` across a triple `t` that is a source of no
product map or face map whose triples lie in `insert t S` (`hprod`, `hface`): the partial flow
module on `insert t S` with the objects and maps of `M` on `S`, and, when `t ∉ S`, the object
`D.X` at `t` and the product and face maps of `D` into `t`. -/
@[expose, simps]
noncomputable def toPartialFlowModule : PartialFlowModule P C (insert t S) where
  obj u _ := M.objOr D.X u
  prod h hu h₁ h₂ := D.insertProd h hu (Set.mem_of_mem_insert_of_ne h₁ (hprod h hu h₁ h₂).1)
    (Set.mem_of_mem_insert_of_ne h₂ (hprod h hu h₁ h₂).2)
  face h hu h' := D.insertFace h hu (Set.mem_of_mem_insert_of_ne h' (hface h hu h'))
  prod_assoc h₁₂ h h₂₃ h' hu _ _ _ _ _ :=
    D.insertProd_assoc h₁₂ h h₂₃ h' hu _ _ _ _ _
  face_face hjk h₁ h₂ h₃ h₄ hu _ _ _ := D.insertFace_insertFace hjk h₁ h₂ h₃ h₄ hu _ _ _
  prod_face_left h₁ h h' hf hu _ _ _ _ :=
    D.insertFace_whiskerRight_insertProd h₁ h h' hf hu _ _ _ _
  prod_face_right h₂ h h' hf hu _ _ _ _ :=
    D.whiskerLeft_insertFace_insertProd h₂ h h' hf hu _ _ _ _

/-- The extension of `M` across `t` restricts to `M` on `S`. -/
@[simp]
theorem restrict_toPartialFlowModule :
    (D.toPartialFlowModule hprod hface).restrict (Set.subset_insert t S) = M := by
  refine ext (funext fun u ↦ funext fun hu ↦ M.objOr_of_mem D.X hu) (fun h hu h₁ h₂ ↦ ?_)
    (fun h hu h' ↦ ?_)
  · rw [restrict_prod, toPartialFlowModule_prod, D.insertProd_of_mem h hu h₁ h₂]
    exact objOrIso_prod_heq h hu h₁ h₂
  · rw [restrict_face, toPartialFlowModule_face, D.insertFace_of_mem h hu h']
    exact objOrIso_face_heq h hu h'

/-- The object of the extension of `M` across `t ∉ S` at `t` is `D.X`. -/
theorem toPartialFlowModule_obj_self (ht : t ∉ S) :
    (D.toPartialFlowModule hprod hface).obj t (Set.mem_insert t S) = D.X := by
  rw [toPartialFlowModule_obj, M.objOr_of_notMem D.X ht]

/-- The product maps of the extension of `M` across `t ∉ S` into `t` are those of `D`, up to the
identification of the objects. -/
theorem toPartialFlowModule_prod_self (ht : t ∉ S) {u₁ u₂ : Triple P} (h : t.IsProd u₁ u₂)
    (h₁ : u₁ ∈ S) (h₂ : u₂ ∈ S) :
    (D.toPartialFlowModule hprod hface).prod h (Set.mem_insert t S) (Set.mem_insert_of_mem t h₁)
        (Set.mem_insert_of_mem t h₂) =
      ((M.objOrIso D.X h₁).hom ⊗ₘ (M.objOrIso D.X h₂).hom) ≫ D.prod h h₁ h₂ ≫
        (M.objOrIsoOfNotMem D.X ht).inv :=
  D.insertProd_of_notMem ht h h₁ h₂

/-- The face maps of the extension of `M` across `t ∉ S` into `t` are those of `D`, up to the
identification of the objects. -/
theorem toPartialFlowModule_face_self (ht : t ∉ S) {u' : Triple P} {k : ℕ} (h : t.IsFace k u')
    (h' : u' ∈ S) :
    (D.toPartialFlowModule hprod hface).face h (Set.mem_insert t S) (Set.mem_insert_of_mem t h') =
      (M.objOrIso D.X h').hom ≫ D.face h h' ≫ (M.objOrIsoOfNotMem D.X ht).inv :=
  D.insertFace_of_notMem ht h h'

end InsertData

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

/-! ### Maps out of a partial flow module extended across one triple -/

namespace PartialFlowModule.InsertData

variable {C : Type*} [Category C] [MonoidalCategory C] {S : Set (Triple P)}
  {M : PartialFlowModule P C S} {t : Triple P} (D : M.InsertData t)

section HomApp

variable {W : FlowModule P C} (g : M.Hom (W.toPartial S)) (x : D.X ⟶ W.obj t)

open Classical in
/-- The maps from the objects of the extension of `M` across `t` to those of a flow module `W`,
given by a map `g` from `M` to `W` on `S` and a map `x` from `D.X` to `W.obj t`: those of `g` on
`S`, and `x` at `t ∉ S`. -/
noncomputable def homApp (u : Triple P) (hu : u ∈ insert t S) : M.objOr D.X u ⟶ W.obj u :=
  if hS : u ∈ S then (M.objOrIso D.X hS).hom ≫ g.app u hS
  else (M.objOrIsoOfNotMem D.X hS).hom ≫ x ≫
    eqToHom (congrArg W.obj ((Set.mem_insert_iff.1 hu).resolve_right hS).symm)

variable {g x}

/-- On `S`, the maps `InsertData.homApp g x` are those of `g`. -/
theorem homApp_of_mem {u : Triple P} (hu : u ∈ S) :
    D.homApp g x u (Set.mem_insert_of_mem t hu) = (M.objOrIso D.X hu).hom ≫ g.app u hu :=
  dite_eq_left hu

/-- At `t ∉ S`, the map `InsertData.homApp g x` is `x`. -/
theorem homApp_self (ht : t ∉ S) :
    D.homApp g x t (Set.mem_insert t S) = (M.objOrIsoOfNotMem D.X ht).hom ≫ x := by
  rw [homApp, dite_eq_right ht, eqToHom_refl, Category.comp_id]

end HomApp

variable (hprod : ∀ {u u₁ u₂ : Triple P}, u.IsProd u₁ u₂ → u ∈ insert t S → u₁ ∈ insert t S →
    u₂ ∈ insert t S → u₁ ≠ t ∧ u₂ ≠ t)
  (hface : ∀ {u u' : Triple P} {k : ℕ}, u.IsFace k u' → u ∈ insert t S → u' ∈ insert t S →
    u' ≠ t)

section Hom

variable {W : FlowModule P C} {g : M.Hom (W.toPartial S)} {x : D.X ⟶ W.obj t}

/-- The maps `InsertData.homApp g x` commute with the product maps whose sources lie in `S`, when
`x` commutes with those into `t`. -/
private theorem homApp_insertProd
    (hxprod : ∀ {u₁ u₂ : Triple P} (h : t.IsProd u₁ u₂) (h₁ : u₁ ∈ S) (h₂ : u₂ ∈ S),
      (g.app u₁ h₁ ⊗ₘ g.app u₂ h₂) ≫ W.prod h = D.prod h h₁ h₂ ≫ x)
    {u u₁ u₂ : Triple P} (h : u.IsProd u₁ u₂) (hu : u ∈ insert t S) (h₁ : u₁ ∈ S) (h₂ : u₂ ∈ S) :
    (D.homApp g x u₁ (Set.mem_insert_of_mem t h₁) ⊗ₘ D.homApp g x u₂ (Set.mem_insert_of_mem t h₂)) ≫
        W.prod h =
      D.insertProd h hu h₁ h₂ ≫ D.homApp g x u hu := by
  rw [D.homApp_of_mem h₁, D.homApp_of_mem h₂]
  by_cases hS : u ∈ S
  · have := g.prod h hS h₁ h₂
    rw [D.insertProd_of_mem h hS h₁ h₂, D.homApp_of_mem hS]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← tensorHom_comp_tensorHom_assoc]
    exact congrArg (_ ≫ ·) this
  · obtain rfl := (Set.mem_insert_iff.1 hu).resolve_right hS
    rw [D.insertProd_of_notMem hS h h₁ h₂, D.homApp_self hS]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← tensorHom_comp_tensorHom_assoc]
    exact congrArg (_ ≫ ·) (hxprod h h₁ h₂)

/-- The maps `InsertData.homApp g x` commute with the face maps whose source lies in `S`, when `x`
commutes with those into `t`. -/
private theorem homApp_insertFace
    (hxface : ∀ {u' : Triple P} {k : ℕ} (h : t.IsFace k u') (h' : u' ∈ S),
      g.app u' h' ≫ W.face h = D.face h h' ≫ x)
    {u u' : Triple P} {k : ℕ} (h : u.IsFace k u') (hu : u ∈ insert t S) (h' : u' ∈ S) :
    D.homApp g x u' (Set.mem_insert_of_mem t h') ≫ W.face h =
      D.insertFace h hu h' ≫ D.homApp g x u hu := by
  rw [D.homApp_of_mem h']
  by_cases hS : u ∈ S
  · have := g.face h hS h'
    rw [D.insertFace_of_mem h hS h', D.homApp_of_mem hS]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) this
  · obtain rfl := (Set.mem_insert_iff.1 hu).resolve_right hS
    rw [D.insertFace_of_notMem hS h h', D.homApp_self hS]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) (hxface h h')

variable (g x)

/-- A map from the extension of `M` across `t` (`InsertData.toPartialFlowModule`) to a flow
module `W` on `insert t S`: a map `g` from `M` to `W` on `S`, and a map `x` from `D.X` to `W.obj t`
that commutes with the product maps (`hxprod`) and the face maps (`hxface`) into `t`, with `g` on
their sources. Its components are `InsertData.homApp`
(`InsertData.toPartialFlowModuleHom_app`). -/
noncomputable def toPartialFlowModuleHom
    (hxprod : ∀ {u₁ u₂ : Triple P} (h : t.IsProd u₁ u₂) (h₁ : u₁ ∈ S) (h₂ : u₂ ∈ S),
      (g.app u₁ h₁ ⊗ₘ g.app u₂ h₂) ≫ W.prod h = D.prod h h₁ h₂ ≫ x)
    (hxface : ∀ {u' : Triple P} {k : ℕ} (h : t.IsFace k u') (h' : u' ∈ S),
      g.app u' h' ≫ W.face h = D.face h h' ≫ x) :
    (D.toPartialFlowModule hprod hface).Hom (W.toPartial (insert t S)) where
  app := D.homApp g x
  prod h hu _ _ := D.homApp_insertProd hxprod h hu _ _
  face h hu _ := D.homApp_insertFace hxface h hu _

theorem toPartialFlowModuleHom_app {hxprod hxface} :
    (D.toPartialFlowModuleHom hprod hface g x hxprod hxface).app = D.homApp g x :=
  (rfl)

end Hom

end PartialFlowModule.InsertData

/-! ### The extension by zero -/

namespace PartialFlowModule

open ZeroObject

variable {C : Type*} [Category C] [MonoidalCategory C] [HasZeroObject C]
  {S T : Set (Triple P)} (M : PartialFlowModule P C S)

/-- Off `S`, the objects `M.objOr 0` of the extension by zero are zero. -/
theorem isZero_objOr_zero {t : Triple P} (ht : t ∉ S) : IsZero (M.objOr 0 t) := by
  rw [objOr_of_notMem _ _ ht]
  exact isZero_zero C

variable [HasZeroMorphisms C]

open Classical in
/-- The product maps of the extension by zero: those of `M` when the three triples lie in `S`,
and `0` otherwise. -/
noncomputable def extendProd {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    M.objOr 0 t₁ ⊗ M.objOr 0 t₂ ⟶ M.objOr 0 t :=
  if hm : t ∈ S ∧ t₁ ∈ S ∧ t₂ ∈ S then
    ((M.objOrIso 0 hm.2.1).hom ⊗ₘ (M.objOrIso 0 hm.2.2).hom) ≫ M.prod h hm.1 hm.2.1 hm.2.2 ≫
      (M.objOrIso 0 hm.1).inv
  else 0

open Classical in
/-- The face maps of the extension by zero: those of `M` when both triples lie in `S`, and `0`
otherwise. -/
noncomputable def extendFace {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    M.objOr 0 t' ⟶ M.objOr 0 t :=
  if hm : t ∈ S ∧ t' ∈ S then
    (M.objOrIso 0 hm.2).hom ≫ M.face h hm.1 hm.2 ≫ (M.objOrIso 0 hm.1).inv
  else 0

variable {M}

/-- When its three triples lie in `S`, a product map of the extension by zero is that of `M`. -/
theorem extendProd_of_mem {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (ht : t ∈ S) (h₁ : t₁ ∈ S)
    (h₂ : t₂ ∈ S) :
    M.extendProd h = ((M.objOrIso 0 h₁).hom ⊗ₘ (M.objOrIso 0 h₂).hom) ≫ M.prod h ht h₁ h₂ ≫
      (M.objOrIso 0 ht).inv :=
  dite_eq_left ⟨ht, h₁, h₂⟩

/-- When both its triples lie in `S`, a face map of the extension by zero is that of `M`. -/
theorem extendFace_of_mem {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (ht : t ∈ S)
    (h' : t' ∈ S) :
    M.extendFace h = (M.objOrIso 0 h').hom ≫ M.face h ht h' ≫ (M.objOrIso 0 ht).inv :=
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
    (M.extendProd h₁₂ ▷ M.objOr 0 t₃) ≫ M.extendProd h =
      (α_ _ _ _).hom ≫ (M.objOr 0 t₁ ◁ M.extendProd h₂₃) ≫ M.extendProd h' := by
  by_cases ht : t ∈ S
  swap; · exact (M.isZero_objOr_zero ht).eq_of_tgt _ _
  by_cases ht₁ : t₁ ∈ S
  swap; · exact ((tensorRight _).map_isZero ((tensorRight _).map_isZero
    (M.isZero_objOr_zero ht₁))).eq_of_src _ _
  by_cases ht₂ : t₂ ∈ S
  swap; · exact ((tensorRight _).map_isZero ((tensorLeft _).map_isZero
    (M.isZero_objOr_zero ht₂))).eq_of_src _ _
  by_cases ht₃ : t₃ ∈ S
  swap; · exact ((tensorLeft _).map_isZero (M.isZero_objOr_zero ht₃)).eq_of_src _ _
  have ht₁₂ := hS.prod_left h h₁₂ ht ht₁ ht₂ ht₃
  have ht₂₃ := hS.prod_right h' h₂₃ ht ht₁ ht₂ ht₃
  rw [extendProd_of_mem h₁₂ ht₁₂ ht₁ ht₂, extendProd_of_mem h ht ht₁₂ ht₃,
    extendProd_of_mem h₂₃ ht₂₃ ht₂ ht₃, extendProd_of_mem h' ht ht₁ ht₂₃]
  exact conj_prod_assoc (fun _ ↦ M.objOrIso 0) _ h₁₂ h₂₃ ht₁ ht₂ ht₃ ht₁₂ ht₂₃ _ _
    (M.prod_assoc h₁₂ h h₂₃ h' ht ht₁ ht₂ ht₃ ht₁₂ ht₂₃)

omit [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
  [∀ X : C, (tensorRight X).PreservesZeroMorphisms] in
/-- The face maps of the extension by zero satisfy `FlowModule.face_face`. -/
theorem extendFace_extendFace {t t₁ t₂ t₃ : Triple P} {j k : ℕ} (hjk : j < k)
    (h₁ : t.IsFace k t₁) (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂) :
    M.extendFace h₂ ≫ M.extendFace h₁ = M.extendFace h₄ ≫ M.extendFace h₃ := by
  by_cases ht : t ∈ S
  swap; · exact (M.isZero_objOr_zero ht).eq_of_tgt _ _
  by_cases ht₂ : t₂ ∈ S
  swap; · exact (M.isZero_objOr_zero ht₂).eq_of_src _ _
  have ht₁ := hS.face_face h₁ h₂ ht ht₂
  have ht₃ := hS.face_face h₃ h₄ ht ht₂
  rw [extendFace_of_mem h₁ ht ht₁, extendFace_of_mem h₂ ht₁ ht₂, extendFace_of_mem h₃ ht ht₃,
    extendFace_of_mem h₄ ht₃ ht₂]
  exact conj_face_face (fun _ ↦ M.objOrIso 0) _ h₂ h₄ ht₁ ht₂ ht₃ _ _
    (M.face_face hjk h₁ h₂ h₃ h₄ ht ht₁ ht₂ ht₃)

/-- The extension by zero satisfies `FlowModule.prod_face_left`. -/
theorem extendFace_whiskerRight_extendProd {t t₁ t₂ t' t₁' : Triple P} {j : ℕ}
    (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') :
    (M.extendFace h₁ ▷ M.objOr 0 t₂) ≫ M.extendProd h = M.extendProd h' ≫ M.extendFace hf := by
  by_cases ht : t ∈ S
  swap; · exact (M.isZero_objOr_zero ht).eq_of_tgt _ _
  by_cases ht₁' : t₁' ∈ S
  swap; · exact ((tensorRight _).map_isZero (M.isZero_objOr_zero ht₁')).eq_of_src _ _
  by_cases ht₂ : t₂ ∈ S
  swap; · exact ((tensorLeft _).map_isZero (M.isZero_objOr_zero ht₂)).eq_of_src _ _
  have ht₁ := hS.prod_face_left h h₁ ht ht₁' ht₂
  have ht' := hS.face_prod hf h' ht ht₁' ht₂
  rw [extendFace_of_mem h₁ ht₁ ht₁', extendProd_of_mem h ht ht₁ ht₂,
    extendProd_of_mem h' ht' ht₁' ht₂, extendFace_of_mem hf ht ht']
  exact conj_prod_face_left (fun _ ↦ M.objOrIso 0) _ h₁ h' ht₁ ht₂ ht' ht₁' _ _
    (M.prod_face_left h₁ h h' hf ht ht₁ ht₂ ht' ht₁')

/-- The extension by zero satisfies `FlowModule.prod_face_right`. -/
theorem whiskerLeft_extendFace_extendProd {t t₁ t₂ t' t₂' : Triple P} {j : ℕ}
    (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂')
    (hf : t.IsFace (t₁.n + j) t') :
    (M.objOr 0 t₁ ◁ M.extendFace h₂) ≫ M.extendProd h = M.extendProd h' ≫ M.extendFace hf := by
  by_cases ht : t ∈ S
  swap; · exact (M.isZero_objOr_zero ht).eq_of_tgt _ _
  by_cases ht₁ : t₁ ∈ S
  swap; · exact ((tensorRight _).map_isZero (M.isZero_objOr_zero ht₁)).eq_of_src _ _
  by_cases ht₂' : t₂' ∈ S
  swap; · exact ((tensorLeft _).map_isZero (M.isZero_objOr_zero ht₂')).eq_of_src _ _
  have ht₂ := hS.prod_face_right h h₂ ht ht₁ ht₂'
  have ht' := hS.face_prod hf h' ht ht₁ ht₂'
  rw [extendFace_of_mem h₂ ht₂ ht₂', extendProd_of_mem h ht ht₁ ht₂,
    extendProd_of_mem h' ht' ht₁ ht₂', extendFace_of_mem hf ht ht']
  exact conj_prod_face_right (fun _ ↦ M.objOrIso 0) _ h₂ h' ht₁ ht₂ ht' ht₂' _ _
    (M.prod_face_right h₂ h h' hf ht ht₁ ht₂ ht' ht₂')

end Identities

variable (M) in
/-- The extension by zero of a partial flow module `M` on a factor-convex set `S` of triples:
the flow module whose object is that of `M` on `S` and `0` off `S`, and whose product and face
maps are those of `M` when all their triples lie in `S`, and `0` otherwise. -/
@[expose, simps]
noncomputable def extend (hS : Triple.IsFactorConvex S) : FlowModule P C where
  obj := M.objOr 0
  prod := M.extendProd
  face := M.extendFace
  prod_assoc := extendProd_assoc hS
  face_face := extendFace_extendFace hS
  prod_face_left := extendFace_whiskerRight_extendProd hS
  prod_face_right := whiskerLeft_extendFace_extendProd hS

variable (M) in
/-- On `S`, the object of the extension by zero of `M` is that of `M`. -/
noncomputable def extendObjIso (hS : Triple.IsFactorConvex S) {t : Triple P} (ht : t ∈ S) :
    (M.extend hS).obj t ≅ M.obj t ht :=
  M.objOrIso 0 ht

theorem extendObjIso_def (hS : Triple.IsFactorConvex S) {t : Triple P} (ht : t ∈ S) :
    M.extendObjIso hS ht = M.objOrIso 0 ht :=
  (rfl)

/-- When its three triples lie in `S`, a product map of the extension by zero of `M` is that of
`M`, up to the identifications `PartialFlowModule.extendObjIso`. -/
theorem extend_prod_of_mem (hS : Triple.IsFactorConvex S) {t t₁ t₂ : Triple P}
    (h : t.IsProd t₁ t₂) (ht : t ∈ S) (h₁ : t₁ ∈ S) (h₂ : t₂ ∈ S) :
    (M.extend hS).prod h = ((M.extendObjIso hS h₁).hom ⊗ₘ (M.extendObjIso hS h₂).hom) ≫
      M.prod h ht h₁ h₂ ≫ (M.extendObjIso hS ht).inv :=
  -- The two sides are those of `extendProd_of_mem`, read through `extend_obj` and
  -- `extendObjIso_def`, which hold by definition.
  extendProd_of_mem h ht h₁ h₂

/-- When both its triples lie in `S`, a face map of the extension by zero of `M` is that of `M`,
up to the identifications `PartialFlowModule.extendObjIso`. -/
theorem extend_face_of_mem (hS : Triple.IsFactorConvex S) {t t' : Triple P} {k : ℕ}
    (h : t.IsFace k t') (ht : t ∈ S) (h' : t' ∈ S) :
    (M.extend hS).face h =
      (M.extendObjIso hS h').hom ≫ M.face h ht h' ≫ (M.extendObjIso hS ht).inv :=
  -- As above, through `extend_obj` and `extendObjIso_def`.
  extendFace_of_mem h ht h'

/-- Restricting the extension by zero of `M` to a subset `T` of `S` gives the restriction of `M`
to `T`. -/
theorem toPartial_extend (hS : Triple.IsFactorConvex S) (hTS : T ⊆ S) :
    (M.extend hS).toPartial T = M.restrict hTS := by
  refine ext (funext fun t ↦ funext fun ht ↦ M.objOr_of_mem 0 (hTS ht)) (fun h ht h₁ h₂ ↦ ?_)
    (fun h ht h' ↦ ?_)
  · rw [FlowModule.toPartial_prod, extend_prod, restrict_prod,
      extendProd_of_mem h (hTS ht) (hTS h₁) (hTS h₂)]
    exact objOrIso_prod_heq h (hTS ht) (hTS h₁) (hTS h₂)
  · rw [FlowModule.toPartial_face, extend_face, restrict_face,
      extendFace_of_mem h (hTS ht) (hTS h')]
    exact objOrIso_face_heq h (hTS ht) (hTS h')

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
    (fun _ ht ↦ hSW (by_contra fun h ↦ ht (M.isZero_objOr_zero h)))
    (W.prod_mem_support IsZero) (W.face_mem_support IsZero)

/-- Partial flow modules of cochain complexes of modules extend by zero. -/
noncomputable example {R : Type v} [CommRing R] {S : Set (Triple P)}
    (M : PartialFlowModule P (CochainComplex (ModuleCat.{v} R) ℤ) S)
    (hS : Triple.IsFactorConvex S) : FlowModule P (CochainComplex (ModuleCat.{v} R) ℤ) :=
  M.extend hS

end PartialFlowModule

end SymplecticGeometry

end
