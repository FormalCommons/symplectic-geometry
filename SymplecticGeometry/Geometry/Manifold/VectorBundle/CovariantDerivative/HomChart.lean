/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Topology.VectorBundle.Hom

/-!
# Fibre equivalences of the bundle `TM →L V` read through a partial diffeomorphism

Let `ψ : M → E'` be a partial diffeomorphism onto an open subset of a normed space, `V → M` a
vector bundle with fibre `F`, and `e y : V_{ψ⁻¹ y} ≃L F` a family of fibre equivalences. Together
with the differential of `ψ⁻¹`, it gives the family of fibre equivalences of the bundle
`x ↦ T_xM →L V_x`

`ê y : (T_{ψ⁻¹ y}M →L V_{ψ⁻¹ y}) ≃L (E' →L F)`, `B ↦ e y ∘ B ∘ dψ⁻¹_y`,

which is `(D y).symm.arrowCongr (e y)` for a family `D y : E' ≃L T_{ψ⁻¹ y}M` that agrees with
`dψ⁻¹_y` where it is needed. One such family is `PartialDiffeomorph.mfderivSymmEquivOrAt`, and
`PartialDiffeomorph.arrowCongr_mfderivSymmEquivOrAt_apply` evaluates `ê` for it.

The main result, `PartialDiffeomorph.contDiffOn_arrowCongr_comp_symmL`, shows that `ê` is as
regular as `e`, relative to the atlas of the hom bundle: if the gauge `G y = e y ∘ Φ⁻¹_{ψ⁻¹ y}`
of `e` against a trivialization `Φ` of `V` is `C^m`, then so is the gauge
`y ↦ ê y ∘ Φ̂⁻¹_{ψ⁻¹ y}` of `ê` against the hom trivialization `Φ̂` built from `Φ` and a
trivialization `Φ_T` in the atlas of the tangent bundle. On the base set of `Φ̂` this gauge sends
`C` to `G y ∘ C ∘ K y`, with `K y = Φ_T (ψ⁻¹ y) ∘ dψ⁻¹_y`, the differential of `ψ⁻¹` read in
`Φ_T`, which is `C^m` by `ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_mfderiv`
(`SymplecticGeometry/Geometry/Manifold/VectorBundle/Tangent/Coordinates.lean`).

The conclusion is a statement about the gauge `E' → (E →L F) →L (E' →L F)`: the model fibre of
`Φ̂` is `E →L F`, while `ê` takes values in `E' →L F`. So it has the form of the regularity
hypothesis of
`CovariantDerivative.continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply`
for the bundle `TM →L V` only once that theorem allows `e` to take values in a space other than
the model fibre of `Φ`; as that theorem stands, it applies only when `E' = E`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), the tangent
  bundle and its local trivializations (Chapter 3) and bundles of homomorphisms (Chapter 10).
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace PartialDiffeomorph

open ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {m n : ℕ∞ω}

omit [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V] in
/-- For `y` in the target of a partial diffeomorphism `ψ : M → E'` of nonzero regularity, the
equivalence `(ψ.mfderivSymmEquivOrAt hn hy₀ y).symm.arrowCongr (e y)` of the fibres of the
bundles `x ↦ T_xM →L V_x` and `E' →L F` sends `B` to `e y ∘ B ∘ dψ⁻¹_y`. -/
theorem arrowCongr_mfderivSymmEquivOrAt_apply (ψ : PartialDiffeomorph I 𝓘(𝕜, E') M E' n)
    (hn : n ≠ 0) {y₀ : E'} (hy₀ : y₀ ∈ ψ.target) (e : ∀ y : E', V (ψ.symm y) ≃L[𝕜] F) {y : E'}
    (hy : y ∈ ψ.target) (B : TangentSpace I (ψ.symm y) →L[𝕜] V (ψ.symm y)) :
    (ψ.mfderivSymmEquivOrAt hn hy₀ y).symm.arrowCongr (e y) B =
      (e y : V (ψ.symm y) →L[𝕜] F) ∘L B ∘L mfderiv 𝓘(𝕜, E') I ψ.symm y := by
  ext v
  simp [hy]

variable [IsManifold I 1 M] [IsManifold I (m + 1) M]

/-- **The gauge of the family `B ↦ e ∘ B ∘ dψ⁻¹` of fibre equivalences of `TM →L V`.** Let `ψ`
be a partial diffeomorphism of class `Cⁿ` from `M` onto an open subset of `E'`,
`U ⊆ ψ.target`, `e y : V_{ψ⁻¹ y} ≃L F` a family of continuous linear equivalences, and
`D y : E' ≃L T_{ψ⁻¹ y}M` a family that agrees with the differential of `ψ⁻¹` on `U`, so that
`ê y = (D y).symm.arrowCongr (e y)` sends `B` to `e y ∘ B ∘ dψ⁻¹_y` for `y ∈ U`. Let `Φ` be a
trivialization of `V` in its atlas, `Φ_T` one of the tangent bundle of `M` in its atlas, and `Φ̂`
the trivialization of the bundle `x ↦ T_xM →L V_x` built from `Φ_T` and `Φ`. If `m + 1 ≤ n` and the
gauge `y ↦ e y ∘ Φ⁻¹_{ψ⁻¹ y}` of `e` is `C^m` on the points `y ∈ U` with `ψ⁻¹ y` in the base
set of `Φ`, then the gauge `y ↦ ê y ∘ Φ̂⁻¹_{ψ⁻¹ y}` of `ê` is `C^m` on the points `y ∈ U` with
`ψ⁻¹ y` in the base set of `Φ̂`. -/
theorem contDiffOn_arrowCongr_comp_symmL (ψ : PartialDiffeomorph I 𝓘(𝕜, E') M E' n)
    (hmn : m + 1 ≤ n) {U : Set E'} (hUψ : U ⊆ ψ.target)
    (D : ∀ y : E', E' ≃L[𝕜] TangentSpace I (ψ.symm y))
    (hD : ∀ y ∈ U, (D y : E' →L[𝕜] TangentSpace I (ψ.symm y)) = mfderiv 𝓘(𝕜, E') I ψ.symm y)
    (e : ∀ y : E', V (ψ.symm y) ≃L[𝕜] F) (Φ : Trivialization F (π F V))
    [MemTrivializationAtlas Φ] (ΦT : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas ΦT]
    (hG : ContDiffOn 𝕜 m (fun y ↦ (e y : V (ψ.symm y) →L[𝕜] F) ∘L Φ.symmL 𝕜 (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' Φ.baseSet)) :
    ContDiffOn 𝕜 m
      (fun y ↦ ((D y).symm.arrowCongr (e y) :
          (TangentSpace I (ψ.symm y) →L[𝕜] V (ψ.symm y)) →L[𝕜] E' →L[𝕜] F) ∘L
        (ΦT.continuousLinearMap (RingHom.id 𝕜) Φ).symmL 𝕜 (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' (ΦT.continuousLinearMap (RingHom.id 𝕜) Φ).baseSet) := by
  set G : E' → F →L[𝕜] F := fun y ↦ (e y : V (ψ.symm y) →L[𝕜] F) ∘L Φ.symmL 𝕜 (ψ.symm y)
  set K : E' → E' →L[𝕜] E := fun y ↦
    (ΦT.continuousLinearMapAt 𝕜 (ψ.symm y) ∘L mfderiv 𝓘(𝕜, E') I ψ.symm y : E' →L[𝕜] E)
  have hK : ContDiffOn 𝕜 m K (U ∩ ψ.symm ⁻¹' ΦT.baseSet) :=
    (ψ.symm.contMDiffOn.contDiffOn_continuousLinearMapAt_comp_mfderiv hmn ψ.open_target
      ΦT).mono fun y hy ↦ ⟨hUψ hy.1, hy.2⟩
  set S := U ∩ ψ.symm ⁻¹' (ΦT.continuousLinearMap (RingHom.id 𝕜) Φ).baseSet
  have hGS : ContDiffOn 𝕜 m G S := hG.mono fun y hy ↦ ⟨hy.1, hy.2.2⟩
  have hKS : ContDiffOn 𝕜 m K S := hK.mono fun y hy ↦ ⟨hy.1, hy.2.1⟩
  refine (((compL 𝕜 E' F F).contDiff.comp_contDiffOn hGS).clm_comp
    ((compL 𝕜 E' E F).flip.contDiff.comp_contDiffOn hKS)).congr fun y hy ↦ ?_
  ext C v
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.symm_symm, Trivialization.continuousLinearMap_symmL, Function.comp_apply,
    compL_apply, flip_apply, G, K, ← hD y hy.1]

end PartialDiffeomorph

end
