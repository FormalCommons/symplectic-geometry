/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.MapCoeff
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Connection forms on principal bundles

Let `P` be a smooth principal `G`-bundle over `B`, with charted total space
`TauCeti.ManifoldTotalSpace G P` and Lie algebra `𝔤 = GroupLieAlgebra IG G`. Write
`R_g x = x • g` for the right action, `ξ^♯` for the fundamental vector field of `ξ ∈ 𝔤` and `Ad`
for Tau Ceti's adjoint action `TauCeti.Lie.adjointContinuousLinearMap`.

Connection forms are Tau Ceti's `TauCeti.PrincipalBundle.IsConnectionForm`: smooth `𝔤`-valued
one-forms `A` on the total space with `A(ξ^♯) = ξ` for every `ξ`, and equivariant at every point.
Tau Ceti also has the tensorial forms of type `Ad` (`TauCeti.PrincipalBundle.IsAdTensorialForm`),
the horizontal distribution of a connection form
(`TauCeti.PrincipalBundle.horizontalDistribution`) and the affine structure of the connection
forms over the tensorial one-forms
(`TauCeti.PrincipalBundle.IsConnectionForm.isConnectionForm_iff_isAdTensorialForm_sub`). This
file adds what the library needs beyond them.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.of_mpullback_op_smul`: a one-form with the
  equivariance of a connection form as an identity of forms is a connection form, the converse of
  Tau Ceti's `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul`.
* `TauCeti.PrincipalBundle.isConnectionForm_sum_smul`: a combination of connection forms whose
  weights sum to one is a connection form.

## Implementation notes

The forms take their values in the model space `EG` of `G`, which is `𝔤` by definition and
carries the norm that `SmoothForm` needs, as Tau Ceti's connection forms do. The adjoint action
enters the form-level statements as Tau Ceti's `adjointContinuousLinearMap (I := IG) g`, read as
a map of `EG` by `SmoothForm.mapCoeff (F := EG) (G := EG)`. The statements
about connection forms are in Tau Ceti's namespace `TauCeti.PrincipalBundle.IsConnectionForm`, so
that dot notation finds them. The proof of `TauCeti.PrincipalBundle.isConnectionForm_sum_smul`
follows that of Tau Ceti's `TauCeti.PrincipalBundle.IsConnectionForm.smul_add_smul`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3
  (connection forms on principal bundles).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1 (connections in principal bundles and their connection forms).
-/

public section

noncomputable section

open Bundle Manifold Module MulOpposite TauCeti TauCeti.Lie
open scoped Manifold ContDiff

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

namespace TauCeti.PrincipalBundle

omit [PrincipalBundle G P] in
/-- **Affine combinations of connection forms.** A combination `∑ i ∈ s, c i • A i` of
connection forms whose weights `c i` sum to `1` is a connection form. -/
theorem isConnectionForm_sum_smul {ι : Type*} (s : Finset ι)
    {A : ι → SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : ∀ i ∈ s, IsConnectionForm (A i)) {c : ι → ℝ} (hc : ∑ i ∈ s, c i = 1) :
    IsConnectionForm (∑ i ∈ s, c i • A i) where
  apply_rightFundamentalVectorField x ξ := by
    rw [SmoothBundleForm.sum_apply, ContinuousAlternatingMap.sum_apply,
      Finset.sum_congr rfl fun i hi ↦ by
        rw [SmoothBundleForm.smul_apply, ContinuousAlternatingMap.smul_apply,
          (hA i hi).apply_rightFundamentalVectorField]]
    -- The weights act on `ξ` as an element of the model space `EG`.
    have key (y : EG) : ∑ i ∈ s, c i • y = y := by rw [← Finset.sum_smul, hc, one_smul]
    exact key ξ
  apply_mfderiv_op_smul g x v := by
    rw [SmoothBundleForm.sum_apply, ContinuousAlternatingMap.sum_apply,
      SmoothBundleForm.sum_apply, ContinuousAlternatingMap.sum_apply]
    -- The adjoint action is read as a linear map of the model space, where the sum lives.
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
      (map_sum (adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm
    rw [SmoothBundleForm.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothBundleForm.smul_apply, ContinuousAlternatingMap.smul_apply,
      (hA i hi).apply_mfderiv_op_smul]
    exact ((adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG).map_smul _ _).symm

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- A one-form that takes the value `ξ` on the fundamental vector field of every `ξ` and whose
pull-back by the action of every `g` is its image under `Ad(g⁻¹)` is a connection form. -/
theorem of_mpullback_op_smul
    (h₁ : ∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
      A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ)
    (h₂ : ∀ g : G, SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ op g • x)
      (contMDiff_const_smul (op g)) A =
        SmoothForm.mapCoeff (F := EG) (G := EG) (adjointContinuousLinearMap (I := IG) g⁻¹) A) :
    IsConnectionForm A where
  apply_rightFundamentalVectorField := h₁
  apply_mfderiv_op_smul g :=
    (SmoothForm.mpullback_eq_mapCoeff_iff_one (F := EG) (G := EG) _).1 (h₂ g)

end IsConnectionForm

end TauCeti.PrincipalBundle

end
