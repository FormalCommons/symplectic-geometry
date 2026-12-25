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

import Mathlib.Geometry.Manifold.PartitionOfUnity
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

Let `M` be a real manifold modelled on a finite-dimensional real space `E`, `ι : X → M` a map and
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
* **Smoothing.** If `X` is a σ-compact Hausdorff finite-dimensional manifold and `ι` and `J` are
  smooth, the latter in tangent coordinates, a continuous such frame `B₀` can be replaced by one
  smooth in tangent coordinates
  (`SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous`).
  Near each point `x₀`, carry `B₀ x₀` to the nearby tangent spaces by the tangent coordinate
  changes and take its `J x`-linear part `½ (C - J x ∘ C ∘ i)`; it is smooth in tangent
  coordinates (`ContMDiffAt.inTangentCoordinates_inv_two_smul_sub_comp_comp_smulIEquiv`) and equal
  to `B₀ x₀` at `x₀`, so near `x₀` it satisfies `‖(B₀ x)⁻¹ ∘ (B - B₀ x)‖ < 1`. That condition and
  `J x`-linearity are convex in `B` and keep `B` invertible (Tau Ceti's
  `ContinuousLinearMap.isInvertible_of_norm_symm_comp_sub_id_lt_one`), so the local frames glue
  by a partition of unity
  (`TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local`).
  This adapts the proof of
  `SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous`,
  where `J` is one smooth almost complex structure on a manifold modelled on a complex space and
  the frame has a prescribed first factor, to a family of complex structures along `ι`.

## Main results

* `SymplecticGeometry.exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates`: over
  a contractible paracompact R₁ space, a family of complex structures along a continuous map,
  continuous in tangent coordinates, has a continuous complex frame.
* `SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous`: along
  a smooth map, a continuous complex frame for a family of complex structures that is smooth in
  tangent coordinates can be replaced by one smooth in tangent coordinates.
* `SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_complexFrame`: along a smooth map
  from a contractible σ-compact Hausdorff finite-dimensional manifold, such as `ℝ`, a family of
  complex structures smooth in tangent coordinates has a complex frame smooth in tangent
  coordinates.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  §2.1 (the complex vector bundle `(TM, J)` and its frames)
-/

public section

noncomputable section

open Manifold Set Filter Bundle Module
open scoped ContDiff Topology

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

section ContinuousFrame

variable [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Continuous complex frames for a family of complex structures.** Let `f : Y → M` be a
continuous map from a contractible paracompact R₁ space, and `J y` real-linear maps of
`T_(f y) M` with `J y ∘ J y = -1`, continuous in tangent coordinates. For a complex space `F`
with `dim_ℝ E = 2 dim_ℂ F`, there are real-linear isomorphisms `φ y : F ≃ T_(f y) M`, continuous
into the tangent bundle, with `φ y (i v) = J y (φ y v)`.

When `J y` is the value at `f y` of an almost complex structure on `M`, this is Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.exists_continuous_frame`. -/
theorem exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates
    [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y]
    (hdim : finrank ℝ E = 2 * finrank ℂ F) {f : Y → M} (hf : Continuous f)
    {J : ∀ y, TangentSpace 𝓘(ℝ, E) (f y) →L[ℝ] TangentSpace 𝓘(ℝ, E) (f y)}
    (hJ : ∀ y₀, ContinuousAt (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) f f J y₀) y₀)
    (hJJ : ∀ y v, J y (J y v) = -v) :
    ∃ φ : ∀ y, F ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (f y),
      Continuous (fun q : Y × F ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      ∀ y v, φ y (Complex.I • v) = J y (φ y v) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ F) := ⟨hdim⟩
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- A continuous real frame `φ` of `TM` along `f`.
  obtain ⟨φ, hφ⟩ := TauCeti.exists_continuous_frame (𝕜 := ℝ) (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : M → Type _)) hf
  have hφc (y₀ : Y) : ContinuousAt (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) (fun _ ↦ (0 : E)) f
      (fun y ↦ (φ y : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (f y))) y₀) y₀ :=
    continuousAt_inTangentCoordinates_of_continuous 𝓘(ℝ, E) hφ y₀
  -- `J ∘ φ` is continuous into the tangent bundle.
  have hL : Continuous fun q : Y × E ↦ (⟨f q.1, J q.1 (φ q.1 q.2)⟩ : TangentBundle 𝓘(ℝ, E) M) := by
    refine continuous_of_continuousAt_inTangentCoordinates 𝓘(ℝ, E) (f := fun _ ↦ (0 : E))
      (ϕ := fun y ↦ J y ∘L (φ y : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (f y))) hf fun y₀ ↦ ?_
    refine ((hJ y₀).clm_comp (hφc y₀)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((chartAt E (f y₀)).open_source.mem_nhds (mem_chart_source E (f y₀)))] with y hy
    exact inTangentCoordinates_comp 𝓘(ℝ, E) 𝓘(ℝ, E) 𝓘(ℝ, E) _ f f J _ hy
  -- In the frame `φ`, `J` is a continuous family `K` of complex structures on `E`.
  let K (y : Y) : E →L[ℝ] E :=
    ((φ y).symm : TangentSpace 𝓘(ℝ, E) (f y) →L[ℝ] E) ∘L J y ∘L (φ y : E →L[ℝ] _)
  have hK : Continuous K := SymplecticGeometry.Bundle.continuous_frame_symm_comp hφ
    (L := fun y ↦ J y ∘L (φ y : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (f y))) hL
  have hKK (y : Y) (w : E) : K y (K y w) = -w := by
    simp [K, hJJ]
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

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- On a neighbourhood `U` of each point `x₀` there is a family `s` of maps, complex linear for
`J` and smooth in tangent coordinates at the points of `U`, with `‖(B₀ y)⁻¹ ∘ (s y - B₀ y)‖ < 1`:
the `J y`-linear part `½ (C - J y ∘ C ∘ i)` of the map `C y` obtained by carrying `B₀ x₀` to the
tangent spaces along `ι` by the tangent coordinate changes. This is the local step of
`exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous`, with the maps read in the
model space `E`. -/
private theorem exists_mem_nhds_complexFrame_near
    {ι : X → M} (hι : ContMDiff IX 𝓘(ℝ, E) ∞ ι)
    {J : ∀ x, TangentSpace 𝓘(ℝ, E) (ι x) →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)}
    (hJ : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) ι ι J x₀) x₀)
    (hJJ : ∀ x v, J x (J x v) = -v) {B₀ : X → G →L[ℝ] E}
    (hB₀ : Continuous fun q : X × G ↦ (⟨ι q.1, B₀ q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hB₀I : ∀ x v, B₀ x (Complex.I • v) = J x (B₀ x v))
    (hB₀L : ∀ x, (B₀ x).IsInvertible) (x₀ : X) :
    ∃ U ∈ 𝓝 x₀, ∃ s : X → G →L[ℝ] E,
      (∀ y ∈ U, ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G) 𝓘(ℝ, E) (0 : X → G) ι s y) y) ∧
      ∀ y ∈ U, (∀ v, s y (Complex.I • v) = J y (s y v)) ∧
        (B₀ y).inverse ∘L (s y - B₀ y) ∈ Metric.ball 0 1 := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  -- Near `x₀`, read everything in the tangent coordinates at `ι x₀`.
  let Ω : Set X := ι ⁻¹' (chartAt E (ι x₀)).source
  have hΩ : IsOpen Ω := (chartAt E (ι x₀)).open_source.preimage hι.continuous
  have hx₀Ω : x₀ ∈ Ω := mem_chart_source E (ι x₀)
  let T (y : X) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (ι y) (ι x₀) (ι y)
  let R (y : X) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (ι x₀) (ι y) (ι y)
  have hsrc (y : X) (hy : y ∈ Ω) :
      ι y ∈ (extChartAt 𝓘(ℝ, E) (ι x₀)).source ∧ ι y ∈ (extChartAt 𝓘(ℝ, E) (ι y)).source :=
    ⟨by rwa [extChartAt_source], mem_extChartAt_source (ι y)⟩
  have hTinv (y : X) (hy : y ∈ Ω) : (T y).IsInvertible :=
    isInvertible_tangentCoordChange _ (hsrc y hy).2 (hsrc y hy).1
  have hTinverse (y : X) (hy : y ∈ Ω) : (T y).inverse = R y :=
    inverse_tangentCoordChange _ (hsrc y hy).2 (hsrc y hy).1
  have hT₀ : T x₀ = .id ℝ E := by
    ext v
    exact tangentCoordChange_self (hsrc x₀ hx₀Ω).1
  have hR₀ : R x₀ = .id ℝ E := hT₀
  -- The local section: the `J`-linear part of `B₀ x₀` carried along `ι`.
  let C (y : X) : G →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι y) := R y ∘L B₀ x₀
  let s : X → G →L[ℝ] E := fun y ↦ (2⁻¹ : ℝ) •
    (C y - (J y ∘L C y) ∘L (Complex.smulIEquiv G : G →L[ℝ] G))
  have hsI (y : X) (v : G) : s y (Complex.I • v) = J y (s y v) :=
    ContinuousLinearMap.inv_two_smul_sub_comp_smulIEquiv_apply_I_smul (hJJ y) (C y) v
  have hs₀ : s x₀ = B₀ x₀ := by
    have hC₀ : C x₀ = B₀ x₀ := (congrArg (· ∘L B₀ x₀) hR₀).trans (ContinuousLinearMap.id_comp _)
    simp only [s, hC₀]
    exact ContinuousLinearMap.inv_two_smul_sub_comp_smulIEquiv_eq_self (hJJ x₀) (hB₀I x₀)
  have hs (y₁ : X) (hy₁ : y₁ ∈ Ω) : ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, G) 𝓘(ℝ, E) (0 : X → G) ι s y₁) y₁ :=
    (hι y₁).inTangentCoordinates_inv_two_smul_sub_comp_comp_smulIEquiv (hJ y₁)
      (contMDiffAt_inTangentCoordinates_tangentCoordChange_comp 𝓘(ℝ, E) (f := 0) (hι y₁) hy₁
        (B₀ x₀))
  -- The coordinates of `B₀` and `s` are continuous at `x₀`.
  have hBc : ContinuousAt (fun y ↦ T y ∘L B₀ y) x₀ :=
    (continuousAt_inTangentCoordinates_of_continuous 𝓘(ℝ, E) (f := (0 : X → G)) hB₀ x₀).congr
      (Filter.eventually_of_mem (hΩ.mem_nhds hx₀Ω)
        fun y hy ↦ inTangentCoordinates_eq_tangentCoordChange_comp _ B₀ hy)
  have hsc : ContinuousAt (fun y ↦ T y ∘L s y) x₀ :=
    (hs x₀ hx₀Ω).continuousAt.congr (Filter.eventually_of_mem (hΩ.mem_nhds hx₀Ω)
      fun y hy ↦ inTangentCoordinates_eq_tangentCoordChange_comp _ s hy)
  have hB₀' : T x₀ ∘L B₀ x₀ = B₀ x₀ := by rw [hT₀, ContinuousLinearMap.id_comp]
  have hinvc : ContinuousAt (fun y ↦ (T y ∘L B₀ y).inverse) x₀ := by
    have hinv : ContinuousAt (ContinuousLinearMap.inverse : (G →L[ℝ] E) → _)
        (T x₀ ∘L B₀ x₀) := by
      rw [hB₀']
      exact ((hB₀L x₀).contDiffAt_map_inverse (n := 0)).continuousAt
    exact ContinuousAt.comp (f := fun y ↦ T y ∘L B₀ y) hinv hBc
  -- The defect of the local section, in coordinates.
  let Q (y : X) : G →L[ℝ] G := (T y ∘L B₀ y).inverse ∘L (T y ∘L s y - T y ∘L B₀ y)
  have hQc : ContinuousAt Q x₀ := hinvc.clm_comp (hsc.sub hBc)
  have hQ₀ : Q x₀ = 0 := by simp [Q, hs₀]
  refine ⟨Ω ∩ Q ⁻¹' Metric.ball 0 1, inter_mem (hΩ.mem_nhds hx₀Ω)
    (hQc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp [hQ₀]))),
    s, fun y₁ hy₁ ↦ hs y₁ hy₁.1, ?_⟩
  rintro y ⟨hy, hQy⟩
  refine ⟨hsI y, ?_⟩
  have hPQ : (B₀ y).inverse ∘L (s y - B₀ y) = Q y := by
    simp only [Q, (hTinv y hy).inverse_comp_of_left, hTinverse y hy, ← comp_sub,
      ContinuousLinearMap.comp_assoc]
    have hRTv (w : E) : R y (T y w) = w :=
      TauCeti.tangentCoordChange_tangentCoordChange (hsrc y hy).2 (hsrc y hy).1 w
    ext v
    simp [hRTv]
  rw [hPQ]
  exact hQy

/-- **Smoothing a complex frame for a family of complex structures.** Let `ι : X → M` be a smooth
map from a σ-compact Hausdorff finite-dimensional manifold, and `J x` real-linear maps of
`T_(ι x) M` with `J x ∘ J x = -1`, smooth in tangent coordinates. Let `B₀ x : G → T_(ι x) M` be
real-linear isomorphisms from a finite-dimensional complex space, continuous as a map
`X × G → TM`, with `B₀ x (i v) = J x (B₀ x v)`. Then there are real-linear isomorphisms
`B x : G → T_(ι x) M`, smooth in tangent coordinates, with `B x (i v) = J x (B x v)`. -/
theorem exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] [T2Space X] [SigmaCompactSpace X]
    {ι : X → M} (hι : ContMDiff IX 𝓘(ℝ, E) ∞ ι)
    {J : ∀ x, TangentSpace 𝓘(ℝ, E) (ι x) →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)}
    (hJ : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) ι ι J x₀) x₀)
    (hJJ : ∀ x v, J x (J x v) = -v) {B₀ : ∀ x, G →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)}
    (hB₀ : Continuous fun q : X × G ↦ (⟨ι q.1, B₀ q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hB₀I : ∀ x v, B₀ x (Complex.I • v) = J x (B₀ x v))
    (hB₀L : ∀ x, (B₀ x).IsInvertible) :
    ∃ B : ∀ x, G →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x),
      (∀ (f : X → G) x₀, ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G) 𝓘(ℝ, E) f ι B x₀) x₀) ∧
      (∀ x v, B x (Complex.I • v) = J x (B x v)) ∧
      ∀ x, (B x).IsInvertible := by
  let B₀' (x : X) : G →L[ℝ] E := B₀ x
  -- The defect of `B` from `B₀ x`, read in the frame `B₀ x`.
  let t (x : X) : Set (G →L[ℝ] E) := {B | (∀ v, B (Complex.I • v) = J x (B v)) ∧
    (B₀' x).inverse ∘L (B - B₀' x) ∈ Metric.ball 0 1}
  have hconv (x : X) : Convex ℝ (t x) := by
    rintro B ⟨hBI, hBP⟩ B' ⟨hB'I, hB'P⟩ a b ha hb hab
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [add_apply, smul_apply, smul_apply, hBI, hB'I, add_apply, smul_apply, smul_apply]
      -- `J x` acts on the tangent space, which is `E` only up to unfolding.
      let Jx : E →L[ℝ] E := J x
      change a • Jx (B v) + b • Jx (B' v) = Jx (a • B v + b • B' v)
      rw [map_add, map_smul, map_smul]
    · obtain rfl : b = 1 - a := by linarith
      have hsub : a • B + (1 - a) • B' - B₀' x =
          a • (B - B₀' x) + (1 - a) • (B' - B₀' x) := by module
      rw [hsub, comp_add, comp_smul, comp_smul]
      exact convex_ball 0 1 hBP hB'P ha hb hab
  obtain ⟨B, hB, hBt⟩ :=
    TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local
      (I := 𝓘(ℝ, G)) (K := 𝓘(ℝ, E)) (J := IX) (n := ⊤) (f := (0 : X → G)) (g := ι) (S := t)
      hconv fun x₀ ↦ by
        obtain ⟨U, hU, s, hs, hst⟩ :=
          exists_mem_nhds_complexFrame_near hι hJ hJJ (B₀ := B₀') hB₀ hB₀I hB₀L x₀
        exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, s,
          fun y hy ↦ hs y (interior_subset hy), fun y hy ↦ hst y (interior_subset hy)⟩
  refine ⟨B, fun f x₀ ↦ ?_, fun x v ↦ (hBt x).1 v, fun x ↦ ?_⟩
  · rw [inTangentCoordinates_model_space_source (I := 𝓘(ℝ, E)) f 0 ι B x₀]
    exact hB x₀
  · -- Read the maps in the normed space `E`, which the tangent spaces are only up to unfolding.
    let B' : G →L[ℝ] E := B x
    change B'.IsInvertible
    have h₀ : (B₀' x).IsInvertible := hB₀L x
    obtain ⟨e, he⟩ := id h₀
    refine isInvertible_of_norm_symm_comp_sub_id_lt_one (A := e) ?_
    rw [← inverse_equiv, he, ← h₀.inverse_comp_self, ← comp_sub]
    exact mem_ball_zero_iff.1 (hBt x).2

/-- **Smooth complex frames for a family of complex structures.** Let `ι : X → M` be a smooth
map from a contractible σ-compact Hausdorff finite-dimensional manifold, such as `ℝ`, into a
manifold modelled on a finite-dimensional real space `E`, and `J x` real-linear maps of
`T_(ι x) M` with `J x ∘ J x = -1`, smooth in tangent coordinates. For a complex space `F` with
`dim_ℝ E = 2 dim_ℂ F`, there are real-linear isomorphisms `ψ x : F → T_(ι x) M`, smooth in
tangent coordinates, with `ψ x (i v) = J x (ψ x v)`.

This is `exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates`, made smooth by
`exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous`. -/
theorem exists_contMDiffAt_inTangentCoordinates_complexFrame
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] [T2Space X] [SigmaCompactSpace X]
    [ContractibleSpace X] [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 2 * finrank ℂ G)
    {ι : X → M} (hι : ContMDiff IX 𝓘(ℝ, E) ∞ ι)
    {J : ∀ x, TangentSpace 𝓘(ℝ, E) (ι x) →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)}
    (hJ : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) ι ι J x₀) x₀)
    (hJJ : ∀ x v, J x (J x v) = -v) :
    ∃ ψ : ∀ x, G →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x),
      (∀ (f : X → G) x₀, ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G) 𝓘(ℝ, E) f ι ψ x₀) x₀) ∧
      (∀ x v, ψ x (Complex.I • v) = J x (ψ x v)) ∧
      ∀ x, (ψ x).IsInvertible := by
  have := Manifold.locallyCompact_of_finiteDimensional IX (M := X)
  obtain ⟨φ, hφ, hφI⟩ := exists_continuous_complexFrame_of_continuousAt_inTangentCoordinates
    (F := G) hdim hι.continuous (J := J) (fun x₀ ↦ (hJ x₀).continuousAt) hJJ
  exact exists_contMDiffAt_inTangentCoordinates_complexFrame_of_continuous hι hJ hJJ
    (B₀ := fun x ↦ (φ x : G →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x))) hφ hφI fun x ↦ ⟨φ x, rfl⟩

end Smoothing

end SymplecticGeometry

end
