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
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedChart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import Mathlib.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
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
`Φ̂` is `E →L F`, while `ê` takes values in `E' →L F`. For `𝕜 = ℝ` this is the form of the
regularity hypothesis `hG` of
`CovariantDerivative.continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply`
for the bundle `TM →L V`, whose fibre equivalences may take values in any normed space `F'`:
here `F' := E' →L F`, and no condition relates `E'` to `E`.

The second result, `CovariantDerivative.arrowCongr_hom_mfderiv_symm_apply`, reads in `ê` the
connection `covT.hom cov` that Tau Ceti's `CovariantDerivative.hom` builds on `x ↦ T_xM →L V_x`
from a connection `covT` on `TM` and a connection `cov` on `V`. If, at a point `y`, `covT`
reads in the chart `ψ` as `d + Γ` and `cov` reads in `e` as `d + A`, then `covT.hom cov` reads
in `ê` as `d + Ā`, with `Ā(y)(v)(C) = A(y)(v) ∘ C - C ∘ Γ(y)(v)`. The proof evaluates both
sides on the pullback by `ψ` of a constant vector field, using `CovariantDerivative.hom_apply`.
That lemma needs `B` to be differentiable as a section of the hom bundle. This follows from the
differentiability of its reading `g` in `ê`
(`PartialDiffeomorph.mdifferentiableAt_hom_of_differentiableAt_arrowCongr`): near `y`, the
reading of `B` in `Φ̂` is `G(y')⁻¹ ∘ g y' ∘ K(y')⁻¹`.
`CovariantDerivative.isConnectionFieldAt_hom_arrowCongr` restates this reading with the
predicate `CovariantDerivative.IsConnectionFieldAt`, the form that the chart theorems take.

The third result, `CovariantDerivative.iteratedCovariantDerivative_hom_chart_symm_apply`, puts
the two together for smooth connections. It applies
`CovariantDerivative.continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply` to the
connection `covT.hom cov`, the family `ê` and the hom trivialization `Φ̂`, on the points of `U`
over the base sets of `Φ` and of the preferred trivialization of `TM` at the base point. So the
reading in `e` of `∇ʲB (dψ⁻¹ u₁, …, dψ⁻¹ u_j) (dψ⁻¹ v)` is
`SymplecticGeometry.iteratedConnectionFDeriv Γ Ā j g` evaluated at `u` and then at `v`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), the tangent
  bundle and its local trivializations (Chapter 3) and bundles of homomorphisms (Chapter 10).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), connections
  on tensor bundles and their components in local frames (Chapter 4).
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

section Real

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] {n : WithTop ℕ∞}

/-- Let `ψ` be a partial diffeomorphism of class `C²` from `M` onto an open subset of `E'`,
`U ⊆ ψ.target` open, `y ∈ U`, `e y' : V_{ψ⁻¹ y'} ≃L F` a family of continuous linear
equivalences, and `D y' : E' ≃L T_{ψ⁻¹ y'}M` a family that agrees with `dψ⁻¹_{y'}` on `U`.
Suppose that the gauge `y' ↦ e y' ∘ Φ⁻¹_{ψ⁻¹ y'}` of `e` against a trivialization `Φ` in the
atlas of `V`, with `ψ⁻¹ y` in its base set, is differentiable at `y`. Then a section `B` of the
bundle `x ↦ T_xM →L V_x` whose reading `g y' = e y' ∘ B (ψ⁻¹ y') ∘ D y'` on `U` is
differentiable at `y` is differentiable at `ψ⁻¹ y`, as a map into the total space of the
bundle. Here `E` and `F` are complete. -/
theorem mdifferentiableAt_hom_of_differentiableAt_arrowCongr
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : 2 ≤ n) {U : Set E'} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) (D : ∀ y : E', E' ≃L[ℝ] TangentSpace I (ψ.symm y))
    (hD : ∀ y ∈ U, (D y : E' →L[ℝ] TangentSpace I (ψ.symm y)) = mfderiv 𝓘(ℝ, E') I ψ.symm y)
    (e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F) (Φ : Trivialization F (π F V))
    [MemTrivializationAtlas Φ] {y : E'} (hy : y ∈ U) (hyΦ : ψ.symm y ∈ Φ.baseSet)
    (hG : DifferentiableAt ℝ
      (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y')) y)
    {B : Π x : M, TangentSpace I x →L[ℝ] V x} {g : E' → E' →L[ℝ] F}
    (hg : ∀ y' ∈ U, g y' = (D y').symm.arrowCongr (e y') (B (ψ.symm y')))
    (hgy : DifferentiableAt ℝ g y) :
    MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x ↦ TangentSpace I x →L[ℝ] V x) x (B x)) (ψ.symm y) := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  have hyt : y ∈ ψ.target := hUψ hy
  set ΦT := trivializationAt E (TangentSpace I : M → Type _) (ψ.symm y)
  have hyT : ψ.symm y ∈ ΦT.baseSet := mem_baseSet_trivializationAt _ _ _
  set G : E' → F →L[ℝ] F := fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y')
  set K : E' → E' →L[ℝ] E := fun y' ↦
    (ΦT.continuousLinearMapAt ℝ (ψ.symm y') ∘L mfderiv 𝓘(ℝ, E') I ψ.symm y' : E' →L[ℝ] E)
  -- Over the base sets, the gauge `G` of `e` and the reading `K` of `dψ⁻¹` are equivalences.
  have hGe : ∀ y' (hy' : ψ.symm y' ∈ Φ.baseSet), G y' =
      ((Φ.continuousLinearEquivAt ℝ (ψ.symm y') hy').symm.trans (e y') : F →L[ℝ] F) :=
    fun y' hy' ↦ by
      simp only [G, ← Φ.symm_continuousLinearEquivAt_eq' hy', ContinuousLinearEquiv.comp_coe]
  have hKe : ∀ y' ∈ U, ∀ hy' : ψ.symm y' ∈ ΦT.baseSet, K y' =
      ((D y').trans (ΦT.continuousLinearEquivAt ℝ (ψ.symm y') hy') : E' →L[ℝ] E) :=
    fun y' hy' hy'T ↦ by
      simp only [K, ← hD y' hy', ← ΦT.coe_continuousLinearEquivAt_eq' hy'T,
        ContinuousLinearEquiv.comp_coe]
  -- `E'` is complete, being equivalent to `E` through `D y`; the tangent space of `M` at
  -- `ψ⁻¹ y` is `E` by definition, which gives the uniform structure on it.
  let D₀ : E' ≃L[ℝ] E := D y
  have : CompleteSpace E' := (completeSpace_congr (e := D₀.toEquiv) D₀.isUniformEmbedding).2 ‹_›
  have : IsManifold I (1 + 1) M := (inferInstance : IsManifold I 2 M)
  have hK : DifferentiableAt ℝ K y :=
    ((ψ.symm.contMDiffOn.contDiffOn_continuousLinearMapAt_comp_mfderiv (m := 1)
      (by rwa [one_add_one_eq_two]) ψ.open_target ΦT).contDiffAt
      ((ψ.isOpen_inter_preimage_symm ΦT.open_baseSet).mem_nhds ⟨hyt, hyT⟩)).differentiableAt
      one_ne_zero
  have hH : DifferentiableAt ℝ (fun y' ↦ inverse (G y')) y :=
    ((IsInvertible.contDiffAt_map_inverse (n := 1) ⟨_, (hGe y hyΦ).symm⟩).differentiableAt
      one_ne_zero).comp y hG
  have hL : DifferentiableAt ℝ (fun y' ↦ inverse (K y')) y :=
    ((IsInvertible.contDiffAt_map_inverse (n := 1) ⟨_, (hKe y hy hyT).symm⟩).differentiableAt
      one_ne_zero).comp y hK
  -- Near `y`, the reading of `B` in the hom trivialization is `G⁻¹ ∘ g ∘ K⁻¹`.
  set Φh := ΦT.continuousLinearMap (RingHom.id ℝ) Φ
  refine ψ.mdifferentiableAt_section_of_differentiableAt_comp_symm hn0 Φh hyt ⟨hyT, hyΦ⟩
    ((hH.clm_comp (hgy.clm_comp hL)).congr_of_eventuallyEq ?_)
  filter_upwards [(hU.inter (ψ.isOpen_inter_preimage_symm
    (ΦT.open_baseSet.inter Φ.open_baseSet))).mem_nhds ⟨hy, hyt, hyT, hyΦ⟩]
    with y' hy'
  obtain ⟨hy'U, -, hy'T, hy'Φ⟩ := hy'
  have hBx : B (ψ.symm y') = Φh.symmL ℝ (ψ.symm y')
      (inverse (G y') ∘L g y' ∘L inverse (K y')) := by
    rw [Trivialization.continuousLinearMap_symmL, hGe y' hy'Φ, hKe y' hy'U hy'T, inverse_equiv,
      inverse_equiv]
    ext u
    simp [hg y' hy'U, ← ΦT.coe_continuousLinearEquivAt_eq' hy'T,
      ← Φ.symm_continuousLinearEquivAt_eq' hy'Φ, Φ.symm_apply_apply_mk hy'Φ,
      ΦT.symm_apply_apply_mk hy'T]
  rw [hBx, Φh.continuousLinearMapAt_symmL ⟨hy'T, hy'Φ⟩]

end Real

end PartialDiffeomorph

namespace CovariantDerivative

open ContinuousLinearMap
open SymplecticGeometry VectorField
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  {covT : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I F V} {n : WithTop ℕ∞}

/-- **The connection on `TM →L V` read in a chart and in the family `B ↦ e ∘ B ∘ dψ⁻¹`.** Let
`ψ` be a partial diffeomorphism of class `C²` from `M` onto an open subset of `E'`,
`U ⊆ ψ.target` open, `y ∈ U`, `e y' : V_{ψ⁻¹ y'} ≃L F` a family of continuous linear
equivalences, and `D y' : E' ≃L T_{ψ⁻¹ y'}M` a family that agrees with `dψ⁻¹_{y'}` on `U`, so
that `ê y' = (D y').symm.arrowCongr (e y')` sends `B` to `e y' ∘ B ∘ dψ⁻¹_{y'}` for `y' ∈ U`.
Suppose that at `y` the connection `covT` on `TM` reads as `d + Γ` on vector fields whose
reading `w y' = dψ (W (ψ⁻¹ y'))` on `U` is differentiable at `y`, and the connection `cov` on `V`
reads as `d + A` on sections whose reading `y' ↦ e y' (τ (ψ⁻¹ y'))` on `U` is differentiable
at `y` (`CovariantDerivative.IsConnectionFieldAt`). Suppose also that the gauge
`y' ↦ e y' ∘ Φ⁻¹_{ψ⁻¹ y'}` of `e` against some trivialization `Φ` in the atlas of `V`,
with `ψ⁻¹ y` in its base set, is differentiable at `y`. Then the connection `covT.hom cov`
on `x ↦ T_xM →L V_x` reads at `y` as `d + Ā` in `ê`, where
`Ā(y)(v)(C) = A(y)(v) ∘ C - C ∘ Γ(y)(v)`: for a section `B` whose reading
`g y' = ê y' (B (ψ⁻¹ y'))` on `U` is differentiable at `y`,

`ê y (∇_{dψ⁻¹_y v} B) = Dg(y)(v) + A(y)(v) ∘ g y - g y ∘ Γ(y)(v)`.

Here `M` is smooth, `E` is finite-dimensional and `F` is complete. -/
theorem arrowCongr_hom_mfderiv_symm_apply
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : 2 ≤ n) {U : Set E'} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) (D : ∀ y : E', E' ≃L[ℝ] TangentSpace I (ψ.symm y))
    (hD : ∀ y ∈ U, (D y : E' →L[ℝ] TangentSpace I (ψ.symm y)) = mfderiv 𝓘(ℝ, E') I ψ.symm y)
    (e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F) {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'}
    {A : E' → E' →L[ℝ] F →L[ℝ] F} {y : E'} (hy : y ∈ U)
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] (hyΦ : ψ.symm y ∈ Φ.baseSet)
    (hG : DifferentiableAt ℝ
      (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y')) y)
    (hcovT : ∀ {W : Π x : M, TangentSpace I x} {w : E' → E'},
      (∀ y' ∈ U, w y' = mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y') (W (ψ.symm y'))) →
      DifferentiableAt ℝ w y → ∀ v : E',
      covT W (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v) =
        mfderiv 𝓘(ℝ, E') I ψ.symm y (fderiv ℝ w y v + Γ y v (w y)))
    (hcov : IsConnectionFieldAt cov ψ U (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F)) A y)
    {B : Π x : M, TangentSpace I x →L[ℝ] V x} {g : E' → E' →L[ℝ] F}
    (hg : ∀ y' ∈ U, g y' = (D y').symm.arrowCongr (e y') (B (ψ.symm y')))
    (hgy : DifferentiableAt ℝ g y) (v : E') :
    (D y).symm.arrowCongr (e y) (covT.hom cov B (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v)) =
      fderiv ℝ g y v + (A y v ∘L g y - g y ∘L Γ y v) := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  have hyt : y ∈ ψ.target := hUψ hy
  have hx₀ : ψ.symm y ∈ ψ.source := ψ.map_target hyt
  -- `B` read through `D` and `e`, evaluated on a vector.
  have hgB : ∀ y' ∈ U, ∀ w : E', g y' w = e y' (B (ψ.symm y') (D y' w)) := fun y' hy' w ↦ by
    rw [hg y' hy']
    simp
  have hgB' : ∀ y' ∈ U, ∀ w : E',
      g y' w = e y' (B (ψ.symm y') (mfderiv 𝓘(ℝ, E') I ψ.symm y' w)) := fun y' hy' w ↦ by
    -- `mfderiv ψ.symm y'` acts on the tangent space of `E'` at `y'`, which is `E'` only by
    -- definition, so `ContinuousLinearEquiv.coe_coe` does not rewrite here; close by `rfl`.
    rw [hgB y' hy', ← hD y' hy']
    rfl
  -- The pullback by `ψ` of the constant vector field `w`, which reads as `w` through `D` (the
  -- closing `rfl` is again `ContinuousLinearEquiv.coe_coe` across that identification).
  have hXy : ∀ w : E', ∀ y' ∈ U, mpullback I 𝓘(ℝ, E') ψ
      (fun y'' ↦ (w : TangentSpace 𝓘(ℝ, E') y'')) (ψ.symm y') = D y' w := fun w y' hy' ↦
    (ψ.mpullback_apply_symm hn0 _ (hUψ hy')).trans (by rw [← hD y' hy']; rfl)
  have hX : ∀ w : E', MDiffAt (T% (mpullback I 𝓘(ℝ, E') ψ
      (fun y'' ↦ (w : TangentSpace 𝓘(ℝ, E') y'')))) (ψ.symm y) := fun w ↦
    (((ψ.contMDiffOn_mpullback (m := 1) (t := Set.univ)
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn
      (by rwa [one_add_one_eq_two])).mono fun _ hx ↦ ⟨hx, Set.mem_univ _⟩).contMDiffAt
      (ψ.open_source.mem_nhds hx₀)).mdifferentiableAt one_ne_zero
  have hB : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x ↦ TangentSpace I x →L[ℝ] V x) x (B x)) (ψ.symm y) :=
    ψ.mdifferentiableAt_hom_of_differentiableAt_arrowCongr hn hU hUψ D hD e Φ hy hyΦ hG hg hgy
  ext w
  have h := hom_apply covT cov hB (hX w) (mfderiv 𝓘(ℝ, E') I ψ.symm y v)
  rw [hXy w y hy] at h
  simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm]
  have hA := hcov.apply_eq (τ := fun x ↦ B x (mpullback I 𝓘(ℝ, E') ψ (fun _ ↦ w) x))
    (g := fun y' ↦ g y' w)
    (fun y' hy' ↦ by
      simp only [ContinuousLinearEquiv.coe_coe]
      rw [hgB y' hy', hXy w y' hy'])
    (hgy.clm_apply (differentiableAt_const w)) v
  simp only [ContinuousLinearEquiv.coe_coe] at hA
  rw [h, map_sub, hA,
    apply_mpullback_const_mfderiv_symm_apply ψ hn0 hUψ hcovT, ← hgB' y hy,
    fderiv_clm_apply hgy (differentiableAt_const w)]
  simp [add_sub_assoc]

/-- **The connection field of `TM →L V` in the family `B ↦ e ∘ B ∘ dψ⁻¹`.** Under the
hypotheses of `CovariantDerivative.arrowCongr_hom_mfderiv_symm_apply`, the connection
`covT.hom cov` on `x ↦ T_xM →L V_x` has the connection field
`Ā(y)(v)(C) = A(y)(v) ∘ C - C ∘ Γ(y)(v)` at `y` in the family
`ê y' = (D y').symm.arrowCongr (e y')`, in the sense of
`CovariantDerivative.IsConnectionFieldAt`. -/
theorem isConnectionFieldAt_hom_arrowCongr
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : 2 ≤ n) {U : Set E'} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) (D : ∀ y : E', E' ≃L[ℝ] TangentSpace I (ψ.symm y))
    (hD : ∀ y ∈ U, (D y : E' →L[ℝ] TangentSpace I (ψ.symm y)) = mfderiv 𝓘(ℝ, E') I ψ.symm y)
    (e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F) {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'}
    {A : E' → E' →L[ℝ] F →L[ℝ] F} {y : E'} (hy : y ∈ U)
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] (hyΦ : ψ.symm y ∈ Φ.baseSet)
    (hG : DifferentiableAt ℝ
      (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y')) y)
    (hcovT : ∀ {W : Π x : M, TangentSpace I x} {w : E' → E'},
      (∀ y' ∈ U, w y' = mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y') (W (ψ.symm y'))) →
      DifferentiableAt ℝ w y → ∀ v : E',
      covT W (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v) =
        mfderiv 𝓘(ℝ, E') I ψ.symm y (fderiv ℝ w y v + Γ y v (w y)))
    (hcov : IsConnectionFieldAt cov ψ U (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F)) A y) :
    IsConnectionFieldAt (covT.hom cov) ψ U
      (fun y' ↦ ((D y').symm.arrowCongr (e y') :
        (TangentSpace I (ψ.symm y') →L[ℝ] V (ψ.symm y')) →L[ℝ] E' →L[ℝ] F))
      (fun y' ↦ (compL ℝ E' F F).comp (A y') - (compL ℝ E' E' F).flip.comp (Γ y')) y := by
  refine isConnectionFieldAt_iff.2 fun τ h hτ hhy w ↦ ?_
  simp only [ContinuousLinearEquiv.coe_coe] at hτ ⊢
  rw [arrowCongr_hom_mfderiv_symm_apply ψ hn hU hUψ D hD e hy Φ hyΦ hG hcovT hcov hτ hhy w]
  simp

omit [ContMDiffVectorBundle 1 F V I] in
/-- **Iterated covariant derivatives of sections of `TM →L V` read in a chart and in the family
`B ↦ e ∘ B ∘ dψ⁻¹`.** Let `covT` and `cov` be smooth connections on the tangent bundle of a
smooth Hausdorff manifold `M` and on a smooth bundle `V` with finite-dimensional fibre `F`, `ψ`
a smooth partial diffeomorphism from `M` onto an open subset of `E'`, `U ⊆ ψ.target` open, and
`e y : V_{ψ⁻¹ y} ≃L F` a family of continuous linear equivalences. Suppose that `covT` reads as
`d + Γ` at every point of `U`, in the sense of
`CovariantDerivative.continuousLinearMapAt_totalCovariantDerivative_symm_apply`, and `cov` as
`d + A` in `e` at every point of `U` (`CovariantDerivative.IsConnectionFieldAt`). Let `Φ` be a
trivialization of `V` in its atlas, with `ψ⁻¹ z` in its base set for some `z ∈ U`, such that the
gauge `y ↦ e y ∘ Φ⁻¹_{ψ⁻¹ y}` is `C^(max j 1)` on the points `y ∈ U` with `ψ⁻¹ y` in the base
set. Let `B` be a section of `x ↦ T_xM →L V_x` whose reading `g y = e y ∘ B (ψ⁻¹ y) ∘ dψ⁻¹_y`
on `U` is `Cʲ` at `z`. Then

`e z (∇ʲB (dψ⁻¹_z u₁, …, dψ⁻¹_z u_j) (dψ⁻¹_z v)) = ∇̂ʲ g (z) (u₁, …, u_j) v`,

where `∇ʲB` is Tau Ceti's iterated covariant derivative for `covT` and the connection
`covT.hom cov` on `x ↦ T_xM →L V_x`, and `∇̂ʲ g` is `SymplecticGeometry.iteratedConnectionFDeriv`
for `Γ` and the connection field `Ā(y)(v)(C) = A(y)(v) ∘ C - C ∘ Γ(y)(v)`. Here `E` is
finite-dimensional. -/
theorem iteratedCovariantDerivative_hom_chart_symm_apply [T2Space M] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative covT ∞]
    [ContMDiffCovariantDerivative cov ∞]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : ∞ ≤ n) {U : Set E'} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) (e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F)
    {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'} {A : E' → E' →L[ℝ] F →L[ℝ] F}
    (hcovT : ∀ y ∈ U, ∀ {W : Π x : M, TangentSpace I x} {w : E' → E'},
      (∀ y' ∈ U, w y' = mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y') (W (ψ.symm y'))) →
      DifferentiableAt ℝ w y → ∀ v : E',
      covT W (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v) =
        mfderiv 𝓘(ℝ, E') I ψ.symm y (fderiv ℝ w y v + Γ y v (w y)))
    (hcov : ∀ y ∈ U, IsConnectionFieldAt cov ψ U (fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F)) A y)
    {B : Π x : M, TangentSpace I x →L[ℝ] V x} {g : E' → E' →L[ℝ] F}
    (hg : ∀ y ∈ U,
      g y = (e y : V (ψ.symm y) →L[ℝ] F) ∘L B (ψ.symm y) ∘L mfderiv 𝓘(ℝ, E') I ψ.symm y)
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] {j : ℕ}
    (hG : ContDiffOn ℝ (max j 1 : ℕ)
      (fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' Φ.baseSet))
    {z : E'} (hz : z ∈ U) (hzΦ : ψ.symm z ∈ Φ.baseSet) (hgz : ContDiffAt ℝ j g z)
    (u : Fin j → E') (v : E') :
    e z (iteratedCovariantDerivative covT (covT.hom cov) j B (ψ.symm z)
        (fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm z (u i)) (mfderiv 𝓘(ℝ, E') I ψ.symm z v)) =
      iteratedConnectionFDeriv Γ
        (fun y ↦ (compL ℝ E' F F).comp (A y) - (compL ℝ E' E' F).flip.comp (Γ y)) j g z u v := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by simp)) hn).ne'
  have hn2 : 2 ≤ n := le_trans (WithTop.coe_le_coe.2 le_top) hn
  have hzt : z ∈ ψ.target := hUψ hz
  set ΦT := trivializationAt E (TangentSpace I : M → Type _) (ψ.symm z)
  set Φh := ΦT.continuousLinearMap (RingHom.id ℝ) Φ
  set D : ∀ y : E', E' ≃L[ℝ] TangentSpace I (ψ.symm y) := ψ.mfderivSymmEquivOrAt hn0 hzt
  have hD : ∀ y ∈ ψ.target,
      (D y : E' →L[ℝ] TangentSpace I (ψ.symm y)) = mfderiv 𝓘(ℝ, E') I ψ.symm y :=
    fun y hy ↦ ψ.toContinuousLinearMap_mfderivSymmEquivOrAt hn0 hzt hy
  -- Work on the neighbourhood `U₀` of `z` over the base sets of `Φ` and `Φ_T`.
  set U₀ := U ∩ (ψ.target ∩ ψ.symm ⁻¹' Φh.baseSet)
  have hU₀ : IsOpen U₀ := hU.inter (ψ.isOpen_inter_preimage_symm Φh.open_baseSet)
  have hU₀U : U₀ ⊆ U := inter_subset_left
  have hU₀ψ : U₀ ⊆ ψ.target := hU₀U.trans hUψ
  have hzU₀ : z ∈ U₀ := ⟨hz, hzt, mem_baseSet_trivializationAt _ _ _, hzΦ⟩
  -- The readings of the connection on `TM` on `U` give those on `U₀`, as
  -- `IsConnectionFieldAt.of_mem_nhds` does for `cov`.
  have hcovT₀ : ∀ y ∈ U₀, ∀ {W : Π x : M, TangentSpace I x} {w : E' → E'},
      (∀ y' ∈ U₀, w y' = mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y') (W (ψ.symm y'))) →
      DifferentiableAt ℝ w y → ∀ v : E',
      covT W (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v) =
        mfderiv 𝓘(ℝ, E') I ψ.symm y (fderiv ℝ w y v + Γ y v (w y)) := by
    intro y hy W w hw hwy v
    have hw' : (fun y' ↦ mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y') (W (ψ.symm y'))) =ᶠ[𝓝 y] w :=
      Filter.eventually_of_mem (hU₀.mem_nhds hy) fun y' hy' ↦ (hw y' hy').symm
    rw [← hw'.fderiv_eq, ← hw'.eq_of_nhds]
    exact hcovT y (hU₀U hy) (fun _ _ ↦ rfl) (hwy.congr_of_eventuallyEq hw') v
  -- The gauge of `e`, and that of `ê` against `Φ̂`.
  have hG₀ : ContDiffOn ℝ (max j 1 : ℕ)
      (fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y))
      (U₀ ∩ ψ.symm ⁻¹' Φ.baseSet) :=
    hG.mono fun y hy ↦ ⟨hy.1.1, hy.2⟩
  have hm : ((max j 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ∞ := by
    exact_mod_cast WithTop.coe_le_coe.2 (le_top : ((max j 1 + 1 : ℕ) : ℕ∞) ≤ ⊤)
  have : IsManifold I ((max j 1 : ℕ) + 1) M := IsManifold.of_le (n := ∞) hm
  have hGh := ψ.contDiffOn_arrowCongr_comp_symmL (m := (max j 1 : ℕ))
    (hm.trans hn) hU₀ψ D (fun y hy ↦ hD y (hU₀ψ hy)) e Φ ΦT hG₀
  -- The hom connection reads as `d + Ā` in `ê` at every point of `U₀`.
  have hcovh : ∀ y ∈ U₀, IsConnectionFieldAt (covT.hom cov) ψ U₀
      (fun y ↦ ((D y).symm.arrowCongr (e y) :
        (TangentSpace I (ψ.symm y) →L[ℝ] V (ψ.symm y)) →L[ℝ] E' →L[ℝ] F))
      (fun y ↦ (compL ℝ E' F F).comp (A y) - (compL ℝ E' E' F).flip.comp (Γ y)) y := by
    intro y hy
    have hGy : DifferentiableAt ℝ
        (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F) ∘L Φ.symmL ℝ (ψ.symm y')) y :=
      (hG₀.contDiffAt (Filter.inter_mem (hU₀.mem_nhds hy) (Filter.mem_of_superset
        ((ψ.isOpen_inter_preimage_symm Φ.open_baseSet).mem_nhds ⟨hy.2.1, hy.2.2.2⟩)
        inter_subset_right))).differentiableAt (by simp)
    exact isConnectionFieldAt_hom_arrowCongr ψ hn2 hU₀ hU₀ψ D (fun y hy ↦ hD y (hU₀ψ hy)) e hy
      Φ hy.2.2.2 hGy (hcovT₀ y hy) ((hcov y hy.1).of_mem_nhds (hU₀.mem_nhds hy))
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : ContMDiffVectorBundle (∞ + 1) (E →L[ℝ] F) (fun x ↦ TangentSpace I x →L[ℝ] V x) I :=
    .of_le (n := ∞) (le_of_eq (by norm_cast))
  have h := continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply (k := ∞) ψ
    (le_trans (le_of_eq (by norm_cast)) hn) hU₀ hU₀ψ (fun y ↦ (D y).symm.arrowCongr (e y))
    hcovT₀ hcovh (σ := B) (f := g)
    (fun y hy ↦ (hg y (hU₀U hy)).trans
      (ψ.arrowCongr_mfderivSymmEquivOrAt_apply hn0 hzt e (hU₀ψ hy) _).symm)
    Φh hGh (WithTop.coe_le_coe.2 le_top) hzU₀ hzU₀.2.2 hgz u
  -- At `z`, `ê z` composes with `e z` and with `dψ⁻¹_z`. The closing `exact` unfolds
  -- `ContinuousLinearMap.comp_apply`: `simp` cannot use it, since `dψ⁻¹_z` acts on the tangent
  -- space of `E'` at `z`, which is `E'` only by definition.
  have hz' := congrArg (fun C : E' →L[ℝ] F ↦ C v) (ψ.arrowCongr_mfderivSymmEquivOrAt_apply hn0 hzt
    e hzt (iteratedCovariantDerivative covT (covT.hom cov) j B (ψ.symm z)
      fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm z (u i)))
  rw [← h]
  exact hz'.symm

end CovariantDerivative

end
