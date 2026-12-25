/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible

import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import SymplecticGeometry.Topology.VectorBundle.Frame
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.TangentCoordinates
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.VectorBundle.Complex.Structure
import TauCeti.Topology.VectorBundle.Contractible

/-!
# Complex frames along a map for a family of complex structures along it

Let `M` be a real manifold whose model space `E` is finite-dimensional, `ι : X → M` a map and
`J x : T_(ι x) M → T_(ι x) M` real-linear maps with `J x ∘ J x = -1`. The complex structures
`J x` are given only along `ι`, and may differ at two points with the same image. For a complex
space `F` with `dim_ℝ E = 2 dim_ℂ F`, a frame of `TM` along `ι` complex linear for `J` is a
family of isomorphisms `ψ x : F → T_(ι x) M` with `ψ x (i v) = J x (ψ x v)`. This file builds
such frames over a contractible base.

* **Continuous frames.** If `X` is a contractible paracompact R₁ space and `J` is continuous in
  tangent coordinates, there is a continuous such frame
  (`SymplecticGeometry.exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates`).
  A continuous frame `φ x : E ≃ T_(ι x) M` of `TM` along `ι` (Tau Ceti's
  `TauCeti.exists_continuous_frame`) turns `J` into a continuous family `K x = φ⁻¹ ∘ J x ∘ φ`
  of complex structures on the fixed space `E`, that is, a continuous complex structure on the
  trivial bundle `X × E` (`TauCeti.Bundle.ContinuousComplexStructure.ofContinuous`). This complex
  vector bundle over the contractible `X` has a frame, again by `TauCeti.exists_continuous_frame`;
  composed with `φ`, it is the frame sought. The argument follows Tau Ceti's
  `TauCeti.ContMDiffAlmostComplexStructure.exists_continuous_frame`, for an almost complex
  structure defined on all of `M`.
* **Smoothing.** Let `M` be smooth, with a model `I` on `E`, `X` a σ-compact Hausdorff
  finite-dimensional manifold, and `ι` and `J` smooth, the latter in tangent coordinates. Let
  `L x : G₁ → T_(ι x) M` be smooth in tangent coordinates and `B₀ x : G₂ → T_(ι x) M` continuous
  and `J x`-linear, with each `(L x, B₀ x)` invertible. Then `B₀` can be replaced by a family
  smooth in tangent coordinates with the same properties
  (`exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family`).
  Near each point `x₀`, carry `B₀ x₀` to the nearby tangent spaces by the tangent coordinate
  changes and take its `J x`-linear part `½ (C - J x ∘ C ∘ i)`, which is Tau Ceti's
  `TauCeti.complexLinearPart` (`TauCeti.isComplexLinear_complexLinearPart`,
  `TauCeti.IsComplexLinear.complexLinearPart_eq`). It is smooth in tangent coordinates
  (`ContMDiffAt.inTangentCoordinates_inv_two_smul_sub_comp_comp_smulIEquiv`) and equal to `B₀ x₀`
  at `x₀`, so near `x₀` it satisfies `‖(L x, B₀ x)⁻¹ ∘ (B - B₀ x) ∘ snd‖ < 1`. That condition
  and `J x`-linearity are convex in `B` and keep `(L x, B)` invertible (Tau Ceti's
  `ContinuousLinearMap.isInvertible_of_norm_symm_comp_sub_id_lt_one`), so the local families glue
  by a partition of unity
  (`TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local`). For one smooth
  almost complex structure on `M`, this is
  `SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous`
  (`Geometry/Manifold/Complex/TotallyReal/Frame.lean`), whose proof this was. For `G₁ = 0`, a
  continuous `J`-linear frame can be replaced by one smooth in tangent coordinates
  (`SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous`).

## Main results

* `SymplecticGeometry.exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates`: over
  a contractible paracompact R₁ space, a family of complex structures along a continuous map,
  continuous in tangent coordinates, has a continuous complex frame.
* `exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family`, in the
  namespace `SymplecticGeometry`: along a smooth map, a continuous complement, complex linear for
  a family of complex structures smooth in tangent coordinates, of a family smooth in tangent
  coordinates can be replaced by one smooth in tangent coordinates.
* `SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous`: along
  a smooth map, a continuous complex frame for a family of complex structures that is smooth in
  tangent coordinates can be replaced by one smooth in tangent coordinates.
* `SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_complexFrame`: along a smooth map
  from a contractible σ-compact Hausdorff finite-dimensional manifold, such as `ℝ`, a family of
  complex structures smooth in tangent coordinates has a complex frame smooth in tangent
  coordinates.
-/

public section

noncomputable section

open Manifold Set Filter Bundle Module
open scoped ContDiff Topology

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

section ContinuousFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {Y : Type*} [TopologicalSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Continuous complex frames for a family of complex structures.** Let `M` be a real manifold
of class `C¹` with model `I` on a finite-dimensional space `E`, `f : Y → M` a continuous map from
a contractible paracompact R₁ space, and `J y` real-linear maps of `T_(f y) M` with
`J y ∘ J y = -1`, continuous in tangent coordinates. For a complex space `F` with
`dim_ℝ E = 2 dim_ℂ F`, there are real-linear isomorphisms `φ y : F ≃ T_(f y) M`, continuous
into the tangent bundle, with `φ y (i v) = J y (φ y v)`.

When `J y` is the value at `f y` of an almost complex structure on `M`, this is Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.exists_continuous_frame`. -/
theorem exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates
    [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y]
    (hdim : finrank ℝ E = 2 * finrank ℂ F) {f : Y → M} (hf : Continuous f)
    {J : ∀ y, TangentSpace I (f y) →L[ℝ] TangentSpace I (f y)}
    (hJ : ∀ y₀, ContinuousAt (inTangentCoordinates I I f f J y₀) y₀)
    (hJJ : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (TangentSpace I (f y))) :
    ∃ φ : ∀ y, F ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : Y × F ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      ∀ y v, φ y (Complex.I • v) = J y (φ y v) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ F) := ⟨hdim⟩
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- A continuous real frame `φ` of `TM` along `f`.
  obtain ⟨φ, hφ⟩ := TauCeti.exists_continuous_frame (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) hf
  have hφc (y₀ : Y) : ContinuousAt (inTangentCoordinates 𝓘(ℝ, E) I (fun _ ↦ (0 : E)) f
      (fun y ↦ (φ y : E →L[ℝ] TangentSpace I (f y))) y₀) y₀ :=
    continuousAt_inTangentCoordinates_of_continuous I hφ y₀
  -- `J ∘ φ` is continuous into the tangent bundle.
  have hL : Continuous fun q : Y × E ↦ (⟨f q.1, J q.1 (φ q.1 q.2)⟩ : TangentBundle I M) := by
    refine continuous_of_continuousAt_inTangentCoordinates I (f := fun _ ↦ (0 : E))
      (ϕ := fun y ↦ J y ∘L (φ y : E →L[ℝ] TangentSpace I (f y))) hf fun y₀ ↦ ?_
    refine ((hJ y₀).clm_comp (hφc y₀)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((chartAt H (f y₀)).open_source.mem_nhds (mem_chart_source H (f y₀)))] with y hy
    exact inTangentCoordinates_comp 𝓘(ℝ, E) I I _ f f J _ hy
  -- In the frame `φ`, `J` is a continuous family `K` of complex structures on `E`.
  let K (y : Y) : E →L[ℝ] E :=
    ((φ y).symm : TangentSpace I (f y) →L[ℝ] E) ∘L J y ∘L (φ y : E →L[ℝ] _)
  have hK : Continuous K := SymplecticGeometry.Bundle.continuous_frame_symm_comp hφ
    (L := fun y ↦ J y ∘L (φ y : E →L[ℝ] TangentSpace I (f y))) hL
  have hKK (y : Y) (w : E) : K y (K y w) = -w := by
    simpa [K] using congr(((φ y).symm : TangentSpace I (f y) →L[ℝ] E) ($(hJJ y) (φ y w)))
  -- `K` is a continuous complex structure on the trivial bundle `Y × E`.
  let Kc : TauCeti.Bundle.ContinuousComplexStructure E (Bundle.Trivial Y E) :=
    .ofContinuous (V := Bundle.Trivial Y E) K
      ((Bundle.Trivial.homeomorphProd Y E).symm.continuous.comp
        ((continuous_fst.comp (Bundle.Trivial.homeomorphProd Y E).continuous).prodMk
          ((hK.comp (continuous_fst.comp (Bundle.Trivial.homeomorphProd Y E).continuous)).clm_apply
            (continuous_snd.comp (Bundle.Trivial.homeomorphProd Y E).continuous))))
      hKK
  -- A frame of the complex vector bundle `(Y × E, K)`.
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_continuous_frame (𝕜 := ℂ) (F := F) (E := Kc.Fiber)
    (f := id) continuous_id
  let g (y : Y) : F ≃L[ℝ] E := ((ψ y).restrictScalars' ℝ).trans (Kc.fiberEquiv y)
  have hg : Continuous fun q : Y × F ↦ g q.1 q.2 :=
    (continuous_snd.comp ((Bundle.Trivial.homeomorphProd Y E).continuous.comp
      ((Kc.totalSpaceHomeomorph F).continuous.comp hψ))).congr fun q ↦ by
        simp [g, TauCeti.Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply]
  have hgI (y : Y) (v : F) : g y (Complex.I • v) = K y (g y v) := by
    simp only [g, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.coe_restrictScalars',
      map_smul, TauCeti.Bundle.ContinuousComplexStructure.fiberEquiv_I_smul]
    exact TauCeti.Bundle.ContinuousComplexStructure.ofContinuous_apply _ _ hKK y _
  refine ⟨fun y ↦ (g y).trans (φ y), (hφ.comp (continuous_fst.prodMk hg)).congr fun q ↦ rfl,
    fun y v ↦ ?_⟩
  simp [hgI, K]

end ContinuousFrame

section Smoothing

open Function

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]

/-- On a neighbourhood `U` of each point `x₀` there is a family `s` of maps, complex linear for
`j` and smooth in tangent coordinates at the points of `U`, whose defect
`(L y, B₀ y)⁻¹ ∘ (s y - B₀ y) ∘ snd` from `B₀` has norm less than `1`: the `j y`-linear part
`½ (C - j y ∘ C ∘ i)` of the map `C y` obtained by carrying `B₀ x₀` to the tangent spaces along
`ι` by the tangent coordinate changes. This is the local step of
`exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family`, with the
maps read in the model space `E`. -/
private theorem exists_mem_nhds_frame_near_of_family
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
    {ι : X → M} (hι : ContMDiff IX I ∞ ι)
    {j : ∀ x, TangentSpace I (ι x) →L[ℝ] TangentSpace I (ι x)}
    (hj : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I ι ι j x₀) x₀)
    (hjj : ∀ x, (j x).comp (j x) = -ContinuousLinearMap.id ℝ (TangentSpace I (ι x)))
    {f₁ : X → G₁} {L : X → G₁ →L[ℝ] E}
    (hL : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, G₁ →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, G₁) I f₁ ι L x₀) x₀)
    {B₀ : X → G₂ →L[ℝ] E}
    (hB₀ : Continuous fun q : X × G₂ ↦ (⟨ι q.1, B₀ q.1 q.2⟩ : TangentBundle I M))
    (hB₀I : ∀ x v, B₀ x (Complex.I • v) = j x (B₀ x v))
    (hB₀L : ∀ x, ((L x).coprod (B₀ x)).IsInvertible) (x₀ : X) :
    ∃ U ∈ 𝓝 x₀, ∃ s : X → G₂ →L[ℝ] E,
      (∀ y ∈ U, ContMDiffAt IX 𝓘(ℝ, G₂ →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G₂) I (0 : X → G₂) ι s y) y) ∧
      ∀ y ∈ U, (∀ v, s y (Complex.I • v) = j y (s y v)) ∧
        ((L y).coprod (B₀ y)).inverse ∘L (s y - B₀ y) ∘L snd ℝ G₁ G₂ ∈ Metric.ball 0 1 := by
  -- `contMDiffAt_inTangentCoordinates_tangentCoordChange_comp` asks for charts of class `C^(n+1)`.
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  -- Near `x₀`, read everything in the tangent coordinates at `ι x₀`.
  let Ω : Set X := ι ⁻¹' (chartAt H (ι x₀)).source
  have hΩ : IsOpen Ω := (chartAt H (ι x₀)).open_source.preimage hι.continuous
  have hx₀Ω : x₀ ∈ Ω := mem_chart_source H (ι x₀)
  let T (y : X) : E →L[ℝ] E := tangentCoordChange I (ι y) (ι x₀) (ι y)
  let R (y : X) : E →L[ℝ] E := tangentCoordChange I (ι x₀) (ι y) (ι y)
  have hsrc (y : X) (hy : y ∈ Ω) :
      ι y ∈ (extChartAt I (ι x₀)).source ∧ ι y ∈ (extChartAt I (ι y)).source :=
    ⟨by rwa [extChartAt_source], mem_extChartAt_source (ι y)⟩
  have hTinv (y : X) (hy : y ∈ Ω) : (T y).IsInvertible :=
    isInvertible_tangentCoordChange _ (hsrc y hy).2 (hsrc y hy).1
  have hTinverse (y : X) (hy : y ∈ Ω) : (T y).inverse = R y :=
    inverse_tangentCoordChange _ (hsrc y hy).2 (hsrc y hy).1
  have hT₀ : T x₀ = .id ℝ E := by
    ext v
    exact tangentCoordChange_self (hsrc x₀ hx₀Ω).1
  have hR₀ : R x₀ = .id ℝ E := hT₀
  -- The local section: the `j`-linear part of `B₀ x₀` carried along `ι`, which is Tau Ceti's
  -- `complexLinearPart` for multiplication by `i` on `G₂` and `j y`.
  let i₂ : G₂ →ₗ[ℝ] G₂ := (Complex.smulIEquiv G₂ : G₂ →L[ℝ] G₂).toLinearMap
  have hi₂ : i₂ ∘ₗ i₂ = -LinearMap.id := LinearMap.ext fun v ↦ by simp [i₂, Complex.I_smul_I_smul]
  have hjj' (y : X) : (j y).toLinearMap ∘ₗ (j y).toLinearMap = -LinearMap.id := by
    simpa using congrArg ContinuousLinearMap.toLinearMap (hjj y)
  let C (y : X) : G₂ →L[ℝ] TangentSpace I (ι y) := R y ∘L B₀ x₀
  let s' (y : X) : G₂ →L[ℝ] TangentSpace I (ι y) := (2⁻¹ : ℝ) •
    (C y - (j y ∘L C y) ∘L (Complex.smulIEquiv G₂ : G₂ →L[ℝ] G₂))
  -- `s` is `s'` read in the model space `E`, as `B₀` and `L` are.
  let s : X → G₂ →L[ℝ] E := s'
  have hs_apply (y : X) (v : G₂) :
      s' y v = complexLinearPart i₂ (j y).toLinearMap (C y).toLinearMap v := by
    simp only [s', i₂, TauCeti.complexLinearPart_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, coe_coe, ContinuousLinearEquiv.coe_coe,
      Complex.smulIEquiv_apply]
  -- In both steps below, `exact` identifies `s y` with `s' y`, of another codomain.
  have hsI (y : X) (v : G₂) : s y (Complex.I • v) = j y (s y v) := by
    have h := (isComplexLinear_complexLinearPart hi₂ (hjj' y) (C y).toLinearMap).apply v
    rw [← hs_apply, ← hs_apply] at h
    simp only [i₂, coe_coe, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] at h
    exact h
  have hs₀ : s x₀ = B₀ x₀ := by
    have hC₀ : C x₀ = B₀ x₀ := (congrArg (· ∘L B₀ x₀) hR₀).trans (ContinuousLinearMap.id_comp _)
    have hlin : IsComplexLinear i₂ (j x₀).toLinearMap (C x₀).toLinearMap :=
      isComplexLinear_of_apply fun v ↦ by
        simp only [i₂, hC₀, coe_coe, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
        exact hB₀I x₀ v
    ext v
    have h := LinearMap.congr_fun (hlin.complexLinearPart_eq (hjj' x₀)) v
    rw [← hs_apply, hC₀] at h
    exact h
  have hs (y₁ : X) (hy₁ : y₁ ∈ Ω) : ContMDiffAt IX 𝓘(ℝ, G₂ →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, G₂) I (0 : X → G₂) ι s y₁) y₁ :=
    (hι y₁).inTangentCoordinates_inv_two_smul_sub_comp_comp_smulIEquiv (hj y₁)
      (contMDiffAt_inTangentCoordinates_tangentCoordChange_comp I (f := 0) (hι y₁) hy₁
        (B₀ x₀))
  -- The coordinates of `L`, `B₀` and `s` are continuous at `x₀`.
  have hLc : ContinuousAt (fun y ↦ T y ∘L L y) x₀ :=
    (hL x₀).continuousAt.congr (Filter.eventually_of_mem (hΩ.mem_nhds hx₀Ω)
      fun y hy ↦ inTangentCoordinates_eq_tangentCoordChange_comp _ L hy)
  have hBc : ContinuousAt (fun y ↦ T y ∘L B₀ y) x₀ :=
    (continuousAt_inTangentCoordinates_of_continuous I (f := (0 : X → G₂)) hB₀ x₀).congr
      (Filter.eventually_of_mem (hΩ.mem_nhds hx₀Ω)
        fun y hy ↦ inTangentCoordinates_eq_tangentCoordChange_comp _ B₀ hy)
  have hsc : ContinuousAt (fun y ↦ T y ∘L s y) x₀ :=
    (hs x₀ hx₀Ω).continuousAt.congr (Filter.eventually_of_mem (hΩ.mem_nhds hx₀Ω)
      fun y hy ↦ inTangentCoordinates_eq_tangentCoordChange_comp _ s hy)
  let A' (y : X) : G₁ × G₂ →L[ℝ] E := (T y ∘L L y).coprod (T y ∘L B₀ y)
  have hA' (y : X) : A' y = T y ∘L (L y).coprod (B₀ y) := (comp_coprod _ _ _).symm
  have hA'c : ContinuousAt A' x₀ :=
    (coprodEquivL (S := ℝ)).continuous.continuousAt.comp (f := fun y ↦ (_, _)) (hLc.prodMk hBc)
  have hA'₀ : A' x₀ = (L x₀).coprod (B₀ x₀) := by rw [hA', hT₀, ContinuousLinearMap.id_comp]
  have hinvc : ContinuousAt (fun y ↦ (A' y).inverse) x₀ := by
    have hinv : ContinuousAt (ContinuousLinearMap.inverse : (G₁ × G₂ →L[ℝ] E) → _) (A' x₀) := by
      rw [hA'₀]
      exact ((hB₀L x₀).contDiffAt_map_inverse (n := 0)).continuousAt
    exact hinv.comp hA'c
  -- The defect of the local section, in coordinates.
  let Q (y : X) : G₁ × G₂ →L[ℝ] G₁ × G₂ :=
    (A' y).inverse ∘L (T y ∘L s y - T y ∘L B₀ y) ∘L snd ℝ G₁ G₂
  have hQc : ContinuousAt Q x₀ :=
    hinvc.clm_comp ((hsc.sub hBc).clm_comp continuousAt_const)
  have hQ₀ : Q x₀ = 0 := by simp [Q, hs₀]
  refine ⟨Ω ∩ Q ⁻¹' Metric.ball 0 1, inter_mem (hΩ.mem_nhds hx₀Ω)
    (hQc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp [hQ₀]))),
    s, fun y₁ hy₁ ↦ hs y₁ hy₁.1, ?_⟩
  rintro y ⟨hy, hQy⟩
  refine ⟨hsI y, ?_⟩
  have hPQ : ((L y).coprod (B₀ y)).inverse ∘L (s y - B₀ y) ∘L snd ℝ G₁ G₂ = Q y := by
    simp only [Q, hA' y, (hTinv y hy).inverse_comp_of_left, hTinverse y hy, ← comp_sub,
      ContinuousLinearMap.comp_assoc]
    have hRTv (w : E) : R y (T y w) = w :=
      TauCeti.tangentCoordChange_tangentCoordChange (hsrc y hy).2 (hsrc y hy).1 w
    ext p <;> simp [hRTv]
  rw [hPQ]
  exact hQy

/-- **Smoothing a complex complement for a family of complex structures.** Let `ι : X → M` be a
smooth map from a σ-compact Hausdorff finite-dimensional manifold into a smooth real manifold with
model `I` on `E`, and `j x` real-linear maps of `T_(ι x) M` with `j x ∘ j x = -1`, smooth in
tangent coordinates. Let `L x : G₁ → T_(ι x) M` be a family of real-linear maps smooth in tangent
coordinates, and `B₀ x : G₂ → T_(ι x) M` maps complex linear for `j`, continuous as a map
`X × G₂ → TM`, such that each `(L x, B₀ x) : G₁ × G₂ → T_(ι x) M` is an isomorphism. Then there
are maps `B x : G₂ → T_(ι x) M`, complex linear for `j` and smooth in tangent coordinates, such
that each `(L x, B x)` is again an isomorphism.

The family `B` is glued by a partition of unity
(`TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local`) from local
families with values in the convex sets of `j x`-linear maps `B` for which
`(L x, B₀ x)⁻¹ ∘ (B - B₀ x) ∘ snd` has norm less than `1`. -/
theorem exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] [T2Space X] [SigmaCompactSpace X]
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
    {ι : X → M} (hι : ContMDiff IX I ∞ ι)
    {j : ∀ x, TangentSpace I (ι x) →L[ℝ] TangentSpace I (ι x)}
    (hj : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I ι ι j x₀) x₀)
    (hjj : ∀ x, (j x).comp (j x) = -ContinuousLinearMap.id ℝ (TangentSpace I (ι x)))
    {f₁ : X → G₁}
    {L : ∀ x, G₁ →L[ℝ] TangentSpace I (ι x)}
    (hL : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, G₁ →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, G₁) I f₁ ι L x₀) x₀)
    {B₀ : ∀ x, G₂ →L[ℝ] TangentSpace I (ι x)}
    (hB₀ : Continuous fun q : X × G₂ ↦ (⟨ι q.1, B₀ q.1 q.2⟩ : TangentBundle I M))
    (hB₀I : ∀ x v, B₀ x (Complex.I • v) = j x (B₀ x v))
    (hB₀L : ∀ x, ((L x).coprod (B₀ x)).IsInvertible) :
    ∃ B : ∀ x, G₂ →L[ℝ] TangentSpace I (ι x),
      (∀ (f₂ : X → G₂) x₀, ContMDiffAt IX 𝓘(ℝ, G₂ →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G₂) I f₂ ι B x₀) x₀) ∧
      (∀ x v, B x (Complex.I • v) = j x (B x v)) ∧
      ∀ x, ((L x).coprod (B x)).IsInvertible := by
  let L' (x : X) : G₁ →L[ℝ] E := L x
  let B₀' (x : X) : G₂ →L[ℝ] E := B₀ x
  -- The defect of `B` from `B₀ x`, read in the frame `(L x, B₀ x)`.
  let P (x : X) (B : G₂ →L[ℝ] E) : G₁ × G₂ →L[ℝ] G₁ × G₂ :=
    ((L' x).coprod (B₀' x)).inverse ∘L (B - B₀' x) ∘L snd ℝ G₁ G₂
  let t (x : X) : Set (G₂ →L[ℝ] E) := {B | (∀ v, B (Complex.I • v) = j x (B v)) ∧
    P x B ∈ Metric.ball 0 1}
  have hconv (x : X) : Convex ℝ (t x) := by
    rintro B ⟨hBI, hBP⟩ B' ⟨hB'I, hB'P⟩ a b ha hb hab
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [add_apply, smul_apply, smul_apply, hBI, hB'I, add_apply, smul_apply, smul_apply]
      -- `j x` acts on the tangent space, which is `E` only up to unfolding.
      let jx : E →L[ℝ] E := j x
      change a • jx (B v) + b • jx (B' v) = jx (a • B v + b • B' v)
      rw [map_add, map_smul, map_smul]
    · obtain rfl : b = 1 - a := by linarith
      have hPab : P x (a • B + (1 - a) • B') = a • P x B + (1 - a) • P x B' := by
        have hsub : a • B + (1 - a) • B' - B₀' x =
            a • (B - B₀' x) + (1 - a) • (B' - B₀' x) := by module
        simp only [P, hsub, comp_add, comp_smul, add_comp, smul_comp]
      rw [hPab]
      exact convex_ball 0 1 hBP hB'P ha hb hab
  obtain ⟨B, hB, hBt⟩ :=
    TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local
      (I := 𝓘(ℝ, G₂)) (K := I) (J := IX) (n := ⊤) (f := (0 : X → G₂)) (g := ι) (S := t)
      hconv fun x₀ ↦ by
        obtain ⟨U, hU, s, hs, hst⟩ := exists_mem_nhds_frame_near_of_family hι hj hjj
          (L := L') hL (B₀ := B₀') hB₀ hB₀I hB₀L x₀
        exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, s,
          fun y hy ↦ hs y (interior_subset hy), fun y hy ↦ hst y (interior_subset hy)⟩
  refine ⟨B, fun f₂ x₀ ↦ ?_, fun x v ↦ (hBt x).1 v, fun x ↦ ?_⟩
  · rw [inTangentCoordinates_model_space_source (I := I) f₂ 0 ι B x₀]
    exact hB x₀
  · -- Read the maps in the normed space `E`, which the tangent spaces are only up to unfolding.
    let B' : G₂ →L[ℝ] E := B x
    change ((L' x).coprod B').IsInvertible
    have h₀ : ((L' x).coprod (B₀' x)).IsInvertible := hB₀L x
    obtain ⟨e, he⟩ := id h₀
    refine isInvertible_of_norm_symm_comp_sub_id_lt_one (A := e) ?_
    rw [← inverse_equiv, he, ← h₀.inverse_comp_self, ← comp_sub]
    have hsub : (L' x).coprod B' - (L' x).coprod (B₀' x) = (B' - B₀' x) ∘L snd ℝ G₁ G₂ := by
      ext p <;> simp
    rw [hsub]
    exact mem_ball_zero_iff.1 (hBt x).2

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- **Smoothing a complex frame for a family of complex structures.** Let `ι : X → M` be a smooth
map from a σ-compact Hausdorff finite-dimensional manifold, and `J x` real-linear maps of
`T_(ι x) M` with `J x ∘ J x = -1`, smooth in tangent coordinates. Let `B₀ x : G → T_(ι x) M` be
real-linear isomorphisms from a finite-dimensional complex space, continuous as a map
`X × G → TM`, with `B₀ x (i v) = J x (B₀ x v)`. Then there are real-linear isomorphisms
`B x : G → T_(ι x) M`, smooth in tangent coordinates, with `B x (i v) = J x (B x v)`.

This is `exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family`
for the zero space in place of `G₁`. -/
theorem exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] [T2Space X] [SigmaCompactSpace X]
    {ι : X → M} (hι : ContMDiff IX I ∞ ι)
    {J : ∀ x, TangentSpace I (ι x) →L[ℝ] TangentSpace I (ι x)}
    (hJ : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I ι ι J x₀) x₀)
    (hJJ : ∀ x, (J x).comp (J x) = -ContinuousLinearMap.id ℝ (TangentSpace I (ι x)))
    {B₀ : ∀ x, G →L[ℝ] TangentSpace I (ι x)}
    (hB₀ : Continuous fun q : X × G ↦ (⟨ι q.1, B₀ q.1 q.2⟩ : TangentBundle I M))
    (hB₀I : ∀ x v, B₀ x (Complex.I • v) = J x (B₀ x v))
    (hB₀L : ∀ x, (B₀ x).IsInvertible) :
    ∃ B : ∀ x, G →L[ℝ] TangentSpace I (ι x),
      (∀ (f : X → G) x₀, ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G) I f ι B x₀) x₀) ∧
      (∀ x v, B x (Complex.I • v) = J x (B x v)) ∧
      ∀ x, (B x).IsInvertible := by
  -- The zero space `G₀`; a map `(0, B) : G₀ × G → E` is `B` after the projection to `G`.
  let G₀ := Fin 0 → ℝ
  have hcoprod (x : X) (B : G →L[ℝ] TangentSpace I (ι x)) :
      (0 : G₀ →L[ℝ] TangentSpace I (ι x)).coprod B =
        B ∘L (ContinuousLinearEquiv.uniqueProd ℝ G G₀ : G₀ × G →L[ℝ] G) := by
    ext p <;> simp
  have : Subsingleton (G₀ →L[ℝ] E) :=
    ⟨fun A A' ↦ ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
  obtain ⟨B, hB, hBI, hBL⟩ :=
    exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family hι hJ hJJ
      (f₁ := (0 : X → G₀)) (L := fun _ ↦ 0)
      (fun x₀ ↦ (contMDiffAt_const (c := (0 : G₀ →L[ℝ] E))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _))
      hB₀ hB₀I fun x ↦ by
        rw [hcoprod]
        exact (hB₀L x).comp (isInvertible_equiv)
  refine ⟨B, hB, hBI, fun x ↦ ?_⟩
  have h := (hBL x).comp (isInvertible_equiv (f := (ContinuousLinearEquiv.uniqueProd ℝ G G₀).symm))
  rwa [hcoprod, ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm,
    ContinuousLinearMap.comp_id] at h

/-- **Smooth complex frames for a family of complex structures.** Let `ι : X → M` be a smooth
map from a contractible σ-compact Hausdorff finite-dimensional manifold, such as `ℝ`, into a
smooth manifold with a model `I` on a finite-dimensional real space `E`, and `J x` real-linear
maps of `T_(ι x) M` with `J x ∘ J x = -1`, smooth in tangent coordinates. For a complex space `F`
with `dim_ℝ E = 2 dim_ℂ F`, there are real-linear isomorphisms `ψ x : F → T_(ι x) M`, smooth in
tangent coordinates, with `ψ x (i v) = J x (ψ x v)`.

This is `exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates`, made smooth by
`exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous`. -/
theorem exists_contMDiffAt_inTangentCoordinates_complexFrame
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] [T2Space X] [SigmaCompactSpace X]
    [ContractibleSpace X] [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 2 * finrank ℂ G)
    {ι : X → M} (hι : ContMDiff IX I ∞ ι)
    {J : ∀ x, TangentSpace I (ι x) →L[ℝ] TangentSpace I (ι x)}
    (hJ : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I ι ι J x₀) x₀)
    (hJJ : ∀ x, (J x).comp (J x) = -ContinuousLinearMap.id ℝ (TangentSpace I (ι x))) :
    ∃ ψ : ∀ x, G →L[ℝ] TangentSpace I (ι x),
      (∀ (f : X → G) x₀, ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G) I f ι ψ x₀) x₀) ∧
      (∀ x v, ψ x (Complex.I • v) = J x (ψ x v)) ∧
      ∀ x, (ψ x).IsInvertible := by
  have := Manifold.locallyCompact_of_finiteDimensional IX (M := X)
  obtain ⟨φ, hφ, hφI⟩ := exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates
    (F := G) hdim hι.continuous (J := J) (fun x₀ ↦ (hJ x₀).continuousAt) hJJ
  exact exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous hι hJ hJJ
    (B₀ := fun x ↦ (φ x : G →L[ℝ] TangentSpace I (ι x))) hφ hφI fun x ↦ ⟨φ x, rfl⟩

end Smoothing

end SymplecticGeometry

end
