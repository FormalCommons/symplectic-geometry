/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import SymplecticGeometry.Geometry.Manifold.IsManifold.ExtChartAt
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Following a chart into a normed space by an affine map

For a smooth partial diffeomorphism `φ` from a manifold `M` into a real normed space `G`, a point
`p : G` and a continuous linear equivalence `A : G ≃L[ℝ] G'` onto a real normed space `G'`, the
chart `φ.transAffine p A` into `G'` is `φ` followed by the affine diffeomorphism `z ↦ A (z - p)`
from `G` onto `G'`: first the translation by `-p`, then `A`. When `p` is in the target of `φ`, the
new chart sends `φ.symm p` to `0`, so this is how a chart is recentred at a point and normalized
by a linear map, which may change the model space.

## Main declarations

* `PartialDiffeomorph.transAffine`: the chart `φ` followed by `z ↦ A (z - p)`.
* `PartialDiffeomorph.transAffine_source`, `PartialDiffeomorph.transAffine_apply`,
  `PartialDiffeomorph.transAffine_symm_apply`, `PartialDiffeomorph.mem_transAffine_target_iff`
  and `PartialDiffeomorph.transAffine_target`: its source, values, inverse and target.
* `PartialDiffeomorph.transAffine_apply_symm_apply_self`: the new chart vanishes at `φ.symm p`.
* `PartialDiffeomorph.transSubRight`: the translation step alone, `φ` followed by Tau Ceti's
  `Diffeomorph.smulAdd ∞ 1 (-p)`, which is `z ↦ z - p`, with
  `PartialDiffeomorph.mvfderiv_transSubRight`: it has the derivative of `φ`.
* `PartialDiffeomorph.exists_eq_extChartAt_symm_affine`: on a complex manifold, the inverse of
  the holomorphic chart at a point read through a complex-affine map `z ↦ A z + w₀` from another
  complex normed space, as a smooth partial diffeomorphism that is holomorphic on its source.
-/

public section

open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {E H M G G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- The smooth partial diffeomorphism `φ` followed by the translation `z ↦ z - p` of `G`, as a
smooth partial diffeomorphism. This is the first step of `transAffine`. -/
noncomputable def transSubRight (φ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) (p : G) :
    PartialDiffeomorph I 𝓘(ℝ, G) M G ∞ :=
  φ.trans (Diffeomorph.smulAdd ∞ (1 : ℝ) (-p) one_ne_zero).toPartialDiffeomorph

/-- The smooth partial diffeomorphism `φ` into `G` followed by the affine map `z ↦ A (z - p)`
from `G` onto `G'`, as a smooth partial diffeomorphism into `G'`. -/
noncomputable def transAffine (φ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) (p : G) (A : G ≃L[ℝ] G') :
    PartialDiffeomorph I 𝓘(ℝ, G') M G' ∞ :=
  (φ.transSubRight p).trans A.toDiffeomorph.toPartialDiffeomorph

variable (φ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) (p : G) (A : G ≃L[ℝ] G')

theorem transSubRight_def :
    φ.transSubRight p =
      φ.trans (Diffeomorph.smulAdd ∞ (1 : ℝ) (-p) one_ne_zero).toPartialDiffeomorph :=
  (rfl)

theorem transAffine_def :
    φ.transAffine p A = (φ.transSubRight p).trans A.toDiffeomorph.toPartialDiffeomorph :=
  (rfl)

@[simp]
theorem transSubRight_source : (φ.transSubRight p).source = φ.source := by
  simp [transSubRight]

@[simp]
theorem transSubRight_apply (y : M) : φ.transSubRight p y = φ y - p := by
  simp [transSubRight, sub_eq_add_neg]

theorem transSubRight_symm_apply (z : G) : (φ.transSubRight p).symm z = φ.symm (z + p) := by
  simp [transSubRight, sub_eq_add_neg]

/-- The form of `transSubRight_symm_apply` that `simp` uses, since `simp` writes the inverse of a
partial diffeomorphism through its underlying partial equivalence. -/
@[simp]
theorem transSubRight_toPartialEquiv_symm_apply (z : G) :
    (φ.transSubRight p).toPartialEquiv.symm z = φ.toPartialEquiv.symm (z + p) := by
  simp [transSubRight, sub_eq_add_neg]

@[simp]
theorem mem_transSubRight_target_iff {z : G} :
    z ∈ (φ.transSubRight p).target ↔ z + p ∈ φ.target := by
  simp [transSubRight, sub_eq_add_neg]

@[simp]
theorem transAffine_source : (φ.transAffine p A).source = φ.source := by
  simp [transAffine]

@[simp]
theorem transAffine_apply (y : M) : φ.transAffine p A y = A (φ y - p) := by
  simp [transAffine, sub_eq_add_neg]

theorem transAffine_symm_apply (z : G') :
    (φ.transAffine p A).symm z = φ.symm (A.symm z + p) := by
  simp [transAffine, transSubRight, sub_eq_add_neg]

/-- The form of `transAffine_symm_apply` that `simp` uses, since `simp` writes the inverse of a
partial diffeomorphism through its underlying partial equivalence. -/
@[simp]
theorem transAffine_toPartialEquiv_symm_apply (z : G') :
    (φ.transAffine p A).toPartialEquiv.symm z = φ.toPartialEquiv.symm (A.symm z + p) := by
  simp [transAffine, transSubRight, sub_eq_add_neg]

@[simp]
theorem mem_transAffine_target_iff {z : G'} :
    z ∈ (φ.transAffine p A).target ↔ A.symm z + p ∈ φ.target := by
  simp [transAffine, transSubRight, sub_eq_add_neg]

/-- The target of `φ.transAffine p A` is the image of the target of `φ` under
`z ↦ A (z - p)`. -/
theorem transAffine_target :
    (φ.transAffine p A).target = (fun z ↦ A (z - p)) '' φ.target := by
  ext z
  rw [mem_transAffine_target_iff]
  constructor
  · exact fun h ↦ ⟨_, h, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using hw

/-- When `p` is in the target of `φ`, the chart `φ.transAffine p A` sends `φ.symm p` to `0`. -/
theorem transAffine_apply_symm_apply_self (hp : p ∈ φ.target) :
    φ.transAffine p A (φ.symm p) = 0 := by
  simp [φ.right_inv hp]

/-- The derivative of `φ.transSubRight p` is that of `φ`, at every point. -/
theorem mvfderiv_transSubRight (y : M) :
    mvfderiv I (φ.transSubRight p) y = mvfderiv I φ y := by
  rw [show ⇑(φ.transSubRight p) = fun y ↦ φ y - p from funext (φ.transSubRight_apply p),
    TauCeti.mvfderiv_sub_const]

/-- The derivative of `φ.transAffine p A` is `A` composed with the derivative of `φ`, at
every point. -/
theorem mvfderiv_transAffine (y : M) :
    mvfderiv I (φ.transAffine p A) y = A.toContinuousLinearMap.comp (mvfderiv I φ y) := by
  ext v
  rw [show ⇑(φ.transAffine p A) = ⇑A ∘ ⇑(φ.transSubRight p) from
      funext fun y ↦ by simp, A.mvfderiv_comp_apply,
    φ.mvfderiv_transSubRight p y, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A holomorphic chart read through a complex-affine map.** Let `e` be the holomorphic chart of
`M` at `x₀`, `A : F ≃L[ℂ] E` a complex-linear isomorphism, `w₀ : E`, and `U ⊆ F` open with
`A z + w₀` in the target of `e` for `z ∈ U`. Then `z ↦ e.symm (A z + w₀)` is a smooth partial
diffeomorphism `ψ` from `F` to `M` with source `U`; it is holomorphic on `U`, and its real
differential at `z ∈ U` is that of `e.symm` at `A z + w₀` composed with `A`. -/
theorem exists_eq_extChartAt_symm_affine (x₀ : M) (A : F ≃L[ℂ] E) (w₀ : E)
    {U : Set F} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, A z + w₀ ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    ∃ ψ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) F M ∞, ψ.source = U ∧
      (∀ z, ψ z = (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀)) ∧
      ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ ψ U ∧
      ∀ z ∈ U, ∀ v : F, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ z v =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀) (A v) := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  have hUt' : ∀ z ∈ U, A z + w₀ ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa only [extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ] using hUt
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M F ∞ :=
    (TauCeti.extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ x₀).transAffine w₀ (A.restrictScalars' ℝ).symm
  have hcoe : ⇑(Φ.symm.restrOpen U hU) = fun z ↦ (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀) := by
    ext z
    simp [Φ]
  have haff : ContDiff ℂ ∞ fun z : F ↦ A z + w₀ := A.contDiff.add contDiff_const
  refine ⟨Φ.symm.restrOpen U hU, ?_, fun z ↦ congrFun hcoe z, ?_, fun z hz v ↦ ?_⟩
  · rw [PartialDiffeomorph.restrOpen_source, Set.inter_eq_right]
    intro z hz
    simpa [Φ] using hUt' z hz
  · rw [hcoe]
    exact (contMDiffOn_extChartAt_symm x₀).comp haff.contMDiff.contMDiffOn hUt
  · rw [hcoe]
    have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀) := by
      rw [extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
      exact mdifferentiableAt_extChartAt_symm (hUt' z hz)
    have hf : HasFDerivAt (fun z : F ↦ A z + w₀) ((A : F →L[ℂ] E).restrictScalars ℝ) z :=
      ((A : F →L[ℂ] E).restrictScalars ℝ).hasFDerivAt.add_const w₀
    rw [show (fun z ↦ (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀)) =
      (extChartAt 𝓘(ℂ, E) x₀).symm ∘ fun z : F ↦ A z + w₀ from rfl,
      mfderiv_comp z hg hf.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hf.fderiv]
    exact ContinuousLinearMap.comp_apply _ _ _

end Complex

end PartialDiffeomorph

end
