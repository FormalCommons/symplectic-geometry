/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.OpenCover
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Glue

/-!
# Gluing smooth almost complex structures

Let `U : ι → Opens M` cover a manifold `M`, and let `J i` be a smooth almost complex structure on
each open submanifold `U i`, such that `J i` and `J j` take the same value at every point of
`U i ⊓ U j`. Then there is one smooth almost complex structure on `M`,
`TauCeti.SmoothAlmostComplexStructure.glueOfIsOpenCover hU hJ`, which is `J i` at every point of
`U i` (`glueOfIsOpenCover_apply`). Its restriction to `U i`, in the sense of Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.restrictOpen`, is `J i` (`restrictOpen_glueOfIsOpenCover`),
and it is the only structure on `M` with these restrictions (`eq_glueOfIsOpenCover_iff`). In
particular every structure is glued from its restrictions (`glueOfIsOpenCover_restrictOpen`).
Together with `restrictOpen`, this is the gluing property of smooth almost complex structures over
the open sets of `M`.

The glued structure is the special case of Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.glue`, which glues along a family of local diffeomorphisms,
in which the maps are the inclusions `Subtype.val : U i → M`; their differentials are the
canonical identifications of tangent spaces (`TauCeti.Manifold.mfderiv_subtype_val`). Like
`glue`, it needs the model space `E` to be finite-dimensional.

For a cover by two open sets, indexed by `Bool`, the agreement is a condition on the one overlap
(`agreeOnOverlaps_bool_iff`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (U : ι → Opens M) (J : ∀ i, SmoothAlmostComplexStructure I (U i))

/-- Smooth almost complex structures `J i` on the open sets `U i` agree on the overlaps: at a
point `x` of `U i ⊓ U j`, read on the tangent space of `M` at `x` through the canonical
identifications, `J i` and `J j` take the same value. -/
def AgreeOnOverlaps : Prop :=
  ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (v : TangentSpace I x),
    Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hi⟩ : U i)
        (J i ⟨x, hi⟩ ((Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hi⟩ : U i)).symm v)) =
      Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hj⟩ : U j)
        (J j ⟨x, hj⟩ ((Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hj⟩ : U j)).symm v))

/-- Unfolds `AgreeOnOverlaps`: the structures take the same value at every point of every
overlap. -/
theorem agreeOnOverlaps_iff :
    AgreeOnOverlaps U J ↔ ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (v : TangentSpace I x),
      Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hi⟩ : U i)
          (J i ⟨x, hi⟩ ((Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hi⟩ : U i)).symm v)) =
        Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hj⟩ : U j)
          (J j ⟨x, hj⟩ ((Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hj⟩ : U j)).symm v)) :=
  Iff.rfl

variable {U}

/-- The restrictions of one smooth almost complex structure to a family of open sets agree on
the overlaps. -/
theorem agreeOnOverlaps_restrictOpen (K : SmoothAlmostComplexStructure I M) :
    AgreeOnOverlaps U fun i ↦ K.restrictOpen (U i) := by
  intro i j x hi hj v
  simp

variable {J}

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The smooth almost complex structure on `M` glued from smooth almost complex structures `J i`
on the sets `U i` of an open cover of `M` that agree on the overlaps `U i ⊓ U j`. It is Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.glue` along the inclusions of the sets `U i`. -/
def glueOfIsOpenCover (hU : IsOpenCover U) (hJ : AgreeOnOverlaps U J) :
    SmoothAlmostComplexStructure I M :=
  glue (q := fun i ↦ (Subtype.val : U i → M)) (fun _ ↦ Set.univ)
    (fun _ ↦ isLocalDiffeomorph_subtype_val.isLocalDiffeomorphOn _)
    (fun x ↦ (hU.exists_mem x).imp fun _ hi ↦ ⟨⟨x, hi⟩, trivial, rfl⟩) J
    (by
      rintro i j ⟨x, hi⟩ ⟨x', hj⟩ - - (rfl : x = x') v v' hvv'
      simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hvv' ⊢
      have h := hJ i j x hi hj (Manifold.tangentSpaceOpenEquiv (I := I) _ v)
      rw [ContinuousLinearEquiv.symm_apply_apply, hvv',
        ContinuousLinearEquiv.symm_apply_apply] at h
      exact h)
    fun _ ↦ isOpen_univ

/-- At a point `x` of `U i`, the glued structure is `J i`, read on the tangent space of `M` at
`x` through the canonical identification. -/
theorem glueOfIsOpenCover_apply (hU : IsOpenCover U) (hJ : AgreeOnOverlaps U J) (i : ι) (x : M)
    (hi : x ∈ U i) (v : TangentSpace I x) :
    glueOfIsOpenCover hU hJ x v = Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hi⟩ : U i)
      (J i ⟨x, hi⟩ ((Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hi⟩ : U i)).symm v)) := by
  rw [glueOfIsOpenCover]
  simpa only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
    glue_apply_mfderiv (I := I) (I' := I) (q := fun i ↦ (Subtype.val : U i → M))
      (fun _ ↦ Set.univ) _ _ J _ _ (Set.mem_univ (⟨x, hi⟩ : U i))
      ((Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hi⟩ : U i)).symm v)

/-- The restriction of the glued structure to `U i` is `J i`. -/
@[simp]
theorem restrictOpen_glueOfIsOpenCover (hU : IsOpenCover U) (hJ : AgreeOnOverlaps U J) (i : ι) :
    (glueOfIsOpenCover hU hJ).restrictOpen (U i) = J i := by
  ext x v
  rw [restrictOpen_apply, glueOfIsOpenCover_apply hU hJ i x x.property]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- A smooth almost complex structure on `M` is the glued one exactly when its restriction to
each `U i` is `J i`. -/
theorem eq_glueOfIsOpenCover_iff (hU : IsOpenCover U) (hJ : AgreeOnOverlaps U J)
    (K : SmoothAlmostComplexStructure I M) :
    K = glueOfIsOpenCover hU hJ ↔ ∀ i, K.restrictOpen (U i) = J i := by
  rw [glueOfIsOpenCover]
  refine (eq_glue_iff (I := I) (q := fun i ↦ (Subtype.val : U i → M))
    (fun _ ↦ Set.univ) _ _ J _ _ K).trans ?_
  simp only [Set.mem_univ, forall_const, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ext fun x v ↦ ?_, fun h x v ↦ ?_⟩
  · simp only [restrictOpen_apply, h, ContinuousLinearEquiv.symm_apply_apply]
  · simp only [← h, restrictOpen_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- A smooth almost complex structure is glued from its restrictions to the sets of an open
cover. -/
@[simp]
theorem glueOfIsOpenCover_restrictOpen (hU : IsOpenCover U) (K : SmoothAlmostComplexStructure I M) :
    glueOfIsOpenCover hU (agreeOnOverlaps_restrictOpen (U := U) K) = K :=
  ((eq_glueOfIsOpenCover_iff hU _ K).2 fun _ ↦ rfl).symm

end FiniteDimensional

/-- For a cover by two open sets `U false` and `U true`, the structures agree on the overlaps
exactly when they take the same value at every point of `U false ⊓ U true`. -/
theorem agreeOnOverlaps_bool_iff {U : Bool → Opens M}
    {J : ∀ b, SmoothAlmostComplexStructure I (U b)} :
    AgreeOnOverlaps U J ↔ ∀ (x : M) (h₀ : x ∈ U false) (h₁ : x ∈ U true) (v : TangentSpace I x),
      Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, h₀⟩ : U false)
          (J false ⟨x, h₀⟩
            ((Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, h₀⟩ : U false)).symm v)) =
        Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, h₁⟩ : U true)
          (J true ⟨x, h₁⟩
            ((Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, h₁⟩ : U true)).symm v)) := by
  refine ⟨fun h x h₀ h₁ v ↦ h false true x h₀ h₁ v, fun h i j x hi hj v ↦ ?_⟩
  cases i <;> cases j
  · rfl
  · exact h x hi hj v
  · exact (h x hj hi v).symm
  · rfl

end SmoothAlmostComplexStructure

end TauCeti

end
