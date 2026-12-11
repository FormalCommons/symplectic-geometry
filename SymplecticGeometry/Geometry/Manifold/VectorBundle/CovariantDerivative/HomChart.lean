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
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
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
`PartialDiffeomorph.arrowCongr_mfderivSymmEquivOrAt_apply` evaluates `ê` for it. This file shows
that `ê` is as regular as `e`, relative to the atlas of the hom bundle:

* `ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_mfderiv`: for a `Cⁿ` map `f` from an open
  subset `s` of a normed space into `M` and `m + 1 ≤ n`, the differential of `f` read in a
  trivialization `Φ₀` in the atlas of the tangent bundle, `y ↦ Φ₀ (f y) ∘ df_y`, is `C^m` on
  the points of `s` that `f` sends to the base set of `Φ₀`. Near a point `y₁`, this is Tau
  Ceti's `ContMDiffAt.mfderiv_inTangentCoordinates`, centred at `y₁`, followed by the change of
  trivialization from the tangent trivialization at `f y₁` to `Φ₀`.
* `PartialDiffeomorph.contDiffOn_arrowCongr_comp_symmL`: if the gauge
  `G y = e y ∘ Φ⁻¹_{ψ⁻¹ y}` of `e` against a trivialization `Φ` of `V` is `C^m`, then so is the
  gauge `y ↦ ê y ∘ Φ̂⁻¹_{ψ⁻¹ y}` of `ê` against the hom trivialization `Φ̂` built from `Φ` and
  a trivialization `Φ_T` in the atlas of the tangent bundle. On the base set of `Φ̂` it sends
  `C` to `G y ∘ C ∘ K y`, with `K y = Φ_T (ψ⁻¹ y) ∘ dψ⁻¹_y`, which is `C^m` by the first result.

The conclusion has the form of the regularity hypothesis of
`CovariantDerivative.continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply` for the
bundle `TM →L V`, so that iterated covariant derivatives of sections of that bundle can be read
in `ê`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), the tangent
  bundle and its local trivializations (Chapter 3) and bundles of homomorphisms (Chapter 10).
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace ContMDiffOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {m n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (m + 1) M]

/-- Let `f` be a `Cⁿ` map from an open subset `s` of a normed space `E'` into a manifold `M`, and
`m + 1 ≤ n`. Read in a trivialization `Φ₀` in the atlas of the tangent bundle of `M`, the
differential of `f`, `y ↦ Φ₀ (f y) ∘ df_y : E' →L E`, is `C^m` on the points of `s` that `f`
sends to the base set of `Φ₀`. -/
theorem contDiffOn_continuousLinearMapAt_comp_mfderiv {f : E' → M} {s : Set E'}
    (hf : ContMDiffOn 𝓘(𝕜, E') I n f s) (hmn : m + 1 ≤ n) (hs : IsOpen s)
    (Φ₀ : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas Φ₀] :
    ContDiffOn 𝕜 m (fun y ↦ (Φ₀.continuousLinearMapAt 𝕜 (f y) ∘L mfderiv 𝓘(𝕜, E') I f y :
        E' →L[𝕜] E)) (s ∩ f ⁻¹' Φ₀.baseSet) := by
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  rintro y₁ ⟨hy₁s, hy₁⟩
  set Φ₁ := trivializationAt E (TangentSpace I) (f y₁)
  have hf₁ : ContMDiffAt 𝓘(𝕜, E') I n f y₁ := hf.contMDiffAt (hs.mem_nhds hy₁s)
  have he₁ : f y₁ ∈ Φ₁.baseSet := mem_baseSet_trivializationAt _ _ _
  -- The differential read in the trivialization at `f y₁`, and the change to the one at `x₀`.
  have hA := hf₁.mfderiv_inTangentCoordinates (x₀ := y₁) hmn (mem_chart_source _ _)
    (mem_chart_source _ _)
  have hC := (hf₁.of_le (le_self_add.trans hmn)).coordChangeL he₁ hy₁
  -- On the overlap, the change of trivialization carries `Φ₁` to `Φ₀`.
  have hΦ : ∀ x ∈ Φ₁.baseSet ∩ Φ₀.baseSet, ∀ w : TangentSpace I x,
      Φ₁.coordChangeL 𝕜 Φ₀ x (Φ₁.continuousLinearMapAt 𝕜 x w) = Φ₀.continuousLinearMapAt 𝕜 x w :=
    fun x hx w ↦ by
      rw [Φ₁.coordChangeL_apply Φ₀ hx, Φ₁.continuousLinearMapAt_apply_of_mem 𝕜 hx.1,
        Φ₁.symm_apply_apply_mk hx.1, Φ₀.continuousLinearMapAt_apply_of_mem 𝕜 hx.2]
  have heq : (fun y ↦ (Φ₀.continuousLinearMapAt 𝕜 (f y)
      ∘L mfderiv 𝓘(𝕜, E') I f y : E' →L[𝕜] E)) =ᶠ[nhds y₁]
      fun y ↦ (Φ₁.coordChangeL 𝕜 Φ₀ (f y) : E →L[𝕜] E) ∘L
        inTangentCoordinates 𝓘(𝕜, E') I id f (mfderiv 𝓘(𝕜, E') I f) y₁ y := by
    filter_upwards [hf₁.continuousAt.preimage_mem_nhds (Φ₁.open_baseSet.mem_nhds he₁),
      hf₁.continuousAt.preimage_mem_nhds (Φ₀.open_baseSet.mem_nhds hy₁)] with y hy₁' hy₀'
    ext v
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply]
    exact (hΦ (f y) ⟨hy₁', hy₀'⟩ _).symm
  exact ((contMDiffAt_iff_contDiffAt.1 (hC.clm_comp hA)).congr_of_eventuallyEq
    heq).contDiffWithinAt

end ContMDiffOn

namespace PartialDiffeomorph

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {m n : ℕ∞ω}

omit [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
/-- For `y` in the target of a partial diffeomorphism `ψ : M → E'` of nonzero regularity, the
equivalence `(ψ.mfderivSymmEquivOrAt hn hy₀ y).symm.arrowCongr (e y)` of the fibres of the
bundles `x ↦ T_xM →L V_x` and `E' →L F` sends `B` to `e y ∘ B ∘ dψ⁻¹_y`. -/
theorem arrowCongr_mfderivSymmEquivOrAt_apply (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n)
    (hn : n ≠ 0) {y₀ : E'} (hy₀ : y₀ ∈ ψ.target) (e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F) {y : E'}
    (hy : y ∈ ψ.target) (B : TangentSpace I (ψ.symm y) →L[ℝ] V (ψ.symm y)) :
    (ψ.mfderivSymmEquivOrAt hn hy₀ y).symm.arrowCongr (e y) B =
      (e y : V (ψ.symm y) →L[ℝ] F) ∘L B ∘L mfderiv 𝓘(ℝ, E') I ψ.symm y := by
  ext v
  simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm, comp_apply,
    ContinuousLinearEquiv.coe_coe, ← ψ.toContinuousLinearMap_mfderivSymmEquivOrAt hn hy₀ hy]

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
theorem contDiffOn_arrowCongr_comp_symmL (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n)
    (hmn : m + 1 ≤ n) {U : Set E'} (hUψ : U ⊆ ψ.target)
    (D : ∀ y : E', E' ≃L[ℝ] TangentSpace I (ψ.symm y))
    (hD : ∀ y ∈ U, (D y : E' →L[ℝ] TangentSpace I (ψ.symm y)) = mfderiv 𝓘(ℝ, E') I ψ.symm y)
    (e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F) (Φ : Trivialization F (π F V))
    [MemTrivializationAtlas Φ] (ΦT : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas ΦT]
    (hG : ContDiffOn ℝ m (fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' Φ.baseSet)) :
    ContDiffOn ℝ m
      (fun y ↦ ((D y).symm.arrowCongr (e y) :
          (TangentSpace I (ψ.symm y) →L[ℝ] V (ψ.symm y)) →L[ℝ] E' →L[ℝ] F) ∘L
        (ΦT.continuousLinearMap (RingHom.id ℝ) Φ).symmL ℝ (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' (ΦT.continuousLinearMap (RingHom.id ℝ) Φ).baseSet) := by
  set G : E' → F →L[ℝ] F := fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y)
  set K : E' → E' →L[ℝ] E := fun y ↦
    (ΦT.continuousLinearMapAt ℝ (ψ.symm y) ∘L mfderiv 𝓘(ℝ, E') I ψ.symm y : E' →L[ℝ] E)
  have hK : ContDiffOn ℝ m K (U ∩ ψ.symm ⁻¹' ΦT.baseSet) :=
    (ψ.symm.contMDiffOn.contDiffOn_continuousLinearMapAt_comp_mfderiv hmn ψ.open_target
      ΦT).mono fun y hy ↦ ⟨hUψ hy.1, hy.2⟩
  set S := U ∩ ψ.symm ⁻¹' (ΦT.continuousLinearMap (RingHom.id ℝ) Φ).baseSet
  have hGS : ContDiffOn ℝ m G S := hG.mono fun y hy ↦ ⟨hy.1, hy.2.2⟩
  have hKS : ContDiffOn ℝ m K S := hK.mono fun y hy ↦ ⟨hy.1, hy.2.1⟩
  refine (((compL ℝ E' F F).contDiff.comp_contDiffOn hGS).clm_comp
    ((compL ℝ E' E F).flip.contDiff.comp_contDiffOn hKS)).congr fun y hy ↦ ?_
  ext C v
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.symm_symm, Trivialization.continuousLinearMap_symmL, Function.comp_apply,
    compL_apply, flip_apply, G, K, ← hD y hy.1]

end PartialDiffeomorph

end
