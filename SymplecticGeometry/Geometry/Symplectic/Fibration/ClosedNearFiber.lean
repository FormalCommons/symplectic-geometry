/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Coupling
import SymplecticGeometry.Geometry.Symplectic.Fibration.HamiltonianCurvature
import Mathlib.Geometry.Manifold.BumpFunction
import SymplecticGeometry.Geometry.Symplectic.Fibration.LocalClosedForm
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Semibasic
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume

/-!
# A two-form closed near a fibre, for a connection with Hamiltonian curvature

Let `A` be a smooth atlas of `proj : M → B` with connected fibre `F`, over a Hausdorff base
without boundary modelled on a finite-dimensional space, and `τ` a vertically closed two-form on
`M` that restricts to a nondegenerate `σ` on the fibres of `A` and whose horizontal spaces form
an Ehresmann connection with Hamiltonian curvature. This file shows that near every fibre there
is a closed two-form with the vertical behaviour of `τ`: for every `b₀ : B` there are an open
neighbourhood `V` of `b₀` and a smooth two-form `τ₁` on `M` whose exterior derivative vanishes
over `V`, and which agrees with `τ` on every pair of vectors whose second member is vertical.
This is the local step of the existence of the coupling form ([McDuffSalamon2017], §6.4, proof of
Theorem 6.4.1, with [McDuffSalamon2019Errata]; [GuilleminLermanSternberg1996], §1.4), before
the forms are glued.

When the fibre is moreover compact and Hausdorff without boundary and the atlas is symplectic,
the form can be chosen normalized as well: applying
`TauCeti.MapFiber.Atlas.normalizeTwoForm` (`Fibration/Coupling.lean`) to `τ₁` keeps it closed
over `V` and keeps its values on pairs with a vertical vector, and makes its `fiberMean` vanish
everywhere. The orientation hypothesis of the normalization comes from the symplectic atlas by
`TauCeti.SmoothForm.diffeomorphStabilizer_le_orientationPreservingSubgroup`, and the hypotheses
of `TauCeti.IsEhresmannConnection.fiberMean_normalizeTwoForm` from the fact that `τ₁ - τ` is
semibasic (`TauCeti.RoughForm.isSemibasic_iff_of_degree_two`).

## Main results

* `TauCeti.IsEhresmannConnection.HasHamiltonianCurvature.exists_mextDeriv_eq_zero_near_fiber`:
  the existence of `V` and `τ₁`.
* `HasHamiltonianCurvature.exists_mextDeriv_eq_zero_fiberMean_eq_zero_near_fiber`, in the same
  namespace: the existence of `V` and of such a form with vanishing `fiberMean`.

## Implementation notes

Let `e = A.trivAt b₀`, `φ` the extended chart of `B` at `b₀`, `ψ q = e⁻¹ (φ⁻¹ q.1, q.2)` and
`Φ p = (φ (proj p), (e p).2)` the patch chart. The two-form `τ'` on `EB × F` of
`TauCeti.MapFiber.Atlas.IsContMDiff.exists_isVerticallyClosed_eq_mpullback_patchMap` is `ψ^* τ`
over an open set `U ∋ φ b₀`, so by
`TauCeti.IsEhresmannConnection.hasHamiltonianCurvature_iff_local` its mixed curls have primitives
on `F` over `U` and the patch. Then
`TauCeti.SmoothTwoForm.exists_isClosed_local` gives a form `η` closed over that set and agreeing
with `τ'` on pairs with a vertical second member. With a smooth bump function `ρ` on `B`, equal
to `1` near `b₀` and supported where all this holds, the form is

`τ₁ = (ρ ∘ proj) • Φ^* η + (1 - ρ ∘ proj) • τ`.

It is `Φ^* η` over the set where `ρ = 1`, so closed there, since pull-back commutes with the
exterior derivative (`TauCeti.mpullback_mextDeriv_at`). On a pair `u, v` with `v` vertical, `dΦ v`
has no component along `EB`, since `Prod.fst ∘ Φ = φ ∘ proj`, so `Φ^* η` takes the value of
`Φ^* τ'` there, which is that of `τ` where `ρ ≠ 0`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4 (proof of Theorem 6.4.1), with [McDuffSalamon2019Errata].
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.4.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]
  {proj : M → B} {A : MapFiber.Atlas F proj}

variable [IsManifold IM ∞ M] [FiniteDimensional ℝ EB] [IB.Boundaryless] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] [CompleteSpace EM]

namespace IsEhresmannConnection

/-- **A two-form closed near a fibre.** Let `A` be a smooth atlas of `proj : M → B` with
connected fibre `F`, over a Hausdorff base without boundary modelled on a finite-dimensional
space `EB`, with `F` modelled on a finite-dimensional space. Let `τ` be a vertically closed
two-form on `M` that restricts to a nondegenerate `σ` on the fibres of `A`, and whose horizontal
spaces form a `C^n` Ehresmann connection `hD`, `1 ≤ n`, with Hamiltonian curvature. Then every
`b₀ : B` has an open neighbourhood `V` with a smooth two-form `τ₁` on `M` such that
1. the exterior derivative of `τ₁` vanishes at every point over `V`;
2. `τ₁` agrees with `τ` on every pair of vectors `u, v` at a point `p` with
   `d proj (v) = 0`. -/
theorem HasHamiltonianCurvature.exists_mextDeriv_eq_zero_near_fiber [T2Space B]
    [ConnectedSpace F] {τ : SmoothTwoForm IM M} {n : ℕ∞ω}
    {hD : IsEhresmannConnection IM IB n proj (SmoothTwoForm.horizontalDistribution IB proj τ)}
    {σ : SmoothTwoForm IF F} (hH : hD.HasHamiltonianCurvature A σ) (hn : 1 ≤ n)
    (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate)
    (hτ : SmoothTwoForm.IsVerticallyClosed IB proj τ) (hτσ : A.RestrictsTo σ τ) (b₀ : B) :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ ∃ τ₁ : SmoothTwoForm IM M,
      (∀ p ∈ proj ⁻¹' V, mextDeriv τ₁.val p = 0) ∧
      ∀ (p : M) (u v : TangentSpace IM p), mfderiv IM IB proj p v = 0 →
        τ₁.val p ![u, v] = τ.val p ![u, v] := by
  classical
  have hb₀ : b₀ ∈ (A.trivAt b₀).baseSet ∩ (chartAt HB b₀).source :=
    ⟨A.mem_baseSet_trivAt b₀, mem_chart_source HB b₀⟩
  obtain ⟨U, hU, hb₀U, τ', -, hτ'c, hτ'ψ, hτ'τ⟩ :=
    hA.exists_isVerticallyClosed_eq_mpullback_patchMap hτ hτσ hb₀
  set e := A.trivAt b₀
  set φ := extChartAt IB b₀
  set Φc : M → EB × F := e.patchChart IB b₀
  have hproj : ContMDiff IM IB ∞ proj := hA.contMDiff_proj
  -- The closed form `η` on `EB × F` over `U' = U ∩ patch`.
  let bs := Module.finBasis ℝ EB
  have hcurl := (hasHamiltonianCurvature_iff_local hD hn hA hσ hτ hτσ bs).1 hH
  set U' := U ∩ e.patchSet IB b₀
  have hU' : IsOpen U' := hU.inter (e.isOpen_patchSet b₀)
  have hcurl' : ∀ i j, ∀ x ∈ U', ∃ g : F → ℝ, ContMDiff IF 𝓘(ℝ) ∞ g ∧
      ∀ (y : F) (w : TangentSpace IF y),
        mvfderiv IF g y w = RoughForm.mixedCurl τ'.val bs i j x y w := by
    intro i j x hx
    obtain ⟨hxt, hxb⟩ := e.mem_patchSet_iff.1 hx.2
    have hsrc : φ.symm x ∈ (chartAt HB b₀).source := by
      rw [← extChartAt_source (I := IB)]; exact φ.map_target hxt
    rw [MapFiber.Atlas.hasExactMixedCurl_def] at hcurl
    obtain ⟨g, hg, hgd⟩ := hcurl b₀ b₀ _ ⟨hxb, hsrc⟩ i j
    refine ⟨g, hg, fun y w ↦ (hgd y w).trans ?_⟩
    rw [φ.right_inv hxt]
    exact (RoughForm.mixedCurl_congr_of_eqOn bs hU hτ'ψ hx.1 i j y w).symm
  obtain ⟨η, hηs, hηd, hηv⟩ := SmoothTwoForm.exists_isClosed_local τ' bs hU'
    ((SmoothTwoForm.isVerticallyClosedOn_univ_iff.2 hτ'c).mono (subset_univ _)) hcurl'
  -- The points of `B` over which the construction takes place.
  set S := φ.source ∩ φ ⁻¹' U'
  have hS : IsOpen S := isOpen_extChartAt_preimage' b₀ hU'
  have hb₀S : b₀ ∈ S := by
    refine ⟨mem_extChartAt_source b₀, hb₀U,
      e.mem_patchSet_iff.2 ⟨mem_extChartAt_target b₀, ?_⟩⟩
    rw [φ.left_inv (mem_extChartAt_source b₀)]
    exact hb₀.1
  have hSb {c : B} (hc : c ∈ S) : c ∈ e.baseSet ∩ (chartAt HB b₀).source := by
    refine ⟨?_, by rw [← extChartAt_source (I := IB)]; exact hc.1⟩
    have := (e.mem_patchSet_iff.1 hc.2.2).2
    rwa [φ.left_inv hc.1] at this
  -- The patch chart is smooth over `S`, and `Φ^* η` is smooth there.
  have hΦc {p : M} (hp : proj p ∈ S) : ContMDiffAt IM (𝓘(ℝ, EB).prod IF) ∞ Φc p :=
    hA.contMDiffAt_patchChart le_rfl (hSb hp).1 (hSb hp).2
  have hΦU {p : M} (hp : proj p ∈ S) : Φc p ∈ U' ×ˢ (univ : Set F) :=
    ⟨by rw [e.fst_patchChart]; exact hp.2, mem_univ _⟩
  have hηAt {p : M} (hp : proj p ∈ S) :
      ContMDiffAt (𝓘(ℝ, EB).prod IF)
        ((𝓘(ℝ, EB).prod IF).prod 𝓘(ℝ, (EB × EF) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z ↦ Bundle.TotalSpace.mk' ((EB × EF) [⋀^Fin 2]→L[ℝ] ℝ) z (η z)) (Φc p) :=
    hηs.contMDiffAt ((hU'.prod isOpen_univ).mem_nhds (hΦU hp))
  set μ := mpullback IM (𝓘(ℝ, EB).prod IF) Φc η
  set W : TopologicalSpace.Opens M := ⟨proj ⁻¹' S, hS.preimage hproj.continuous⟩
  have hμ : IsSmoothForm IM ∞ (mpullback IM IM (Subtype.val : W → M) μ) :=
    isSmoothForm_mpullback_subtypeVal_of_contMDiffOn fun p hp ↦
      ((hηAt hp).mpullback_form (hΦc hp) le_rfl).contMDiffWithinAt
  -- A bump function `ρ` on `B`, equal to `1` near `b₀` and supported in `S`.
  obtain ⟨ρ, -, hρS⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := IB) b₀).mem_iff.1 (hS.mem_nhds hb₀S)
  obtain ⟨V, hVρ, hV, hb₀V⟩ := eventually_nhds_iff.1 ρ.eventuallyEq_one
  have hg : ContMDiff IM 𝓘(ℝ) ∞ fun p ↦ ρ (proj p) := ρ.contMDiff.comp hproj
  have hgW : tsupport (fun p ↦ ρ (proj p)) ⊆ W :=
    (tsupport_comp_subset_preimage ρ hproj.continuous).trans (preimage_mono hρS)
  have h₁ := isSmoothForm_fun_smul_of_mpullback_subtypeVal hg hgW hμ
  have h₂ := τ.isSmoothForm.fun_smul ((contMDiff_const (c := (1 : ℝ))).sub hg)
  let τ₁ : SmoothTwoForm IM M :=
    ⟨fun p ↦ ρ (proj p) • μ p + (1 - ρ (proj p)) • τ.val p,
      (h₁.add h₂).mem_smoothBundleForms⟩
  have hτ₁ (p : M) : τ₁.val p = ρ (proj p) • μ p + (1 - ρ (proj p)) • τ.val p := rfl
  have hρ1 {c : B} (hc : c ∈ V) : ρ c = 1 := hVρ c hc
  have hVS {c : B} (hc : c ∈ V) : c ∈ S :=
    hρS (subset_tsupport _ (by rw [Function.mem_support, hρ1 hc]; exact one_ne_zero))
  refine ⟨V, hV, hb₀V, τ₁, fun p hp ↦ ?_, fun p u v hv ↦ ?_⟩
  · -- Over `V`, `τ₁` is `Φ^* η`, whose exterior derivative is `Φ^* dη = 0`.
    have hev : ∀ᶠ q in 𝓝 p, τ₁.val q = μ q :=
      Filter.eventually_of_mem ((hV.preimage hproj.continuous).mem_nhds hp) fun q hq ↦ by
        rw [hτ₁, hρ1 hq, one_smul, sub_self, zero_smul, add_zero]
    rw [mextDeriv_congr_of_eventuallyEq hev,
      ← mpullback_mextDeriv_at ((hΦc (hVS hp)).of_le (by simp))
        ((hηAt (hVS hp)).of_le (by simp)),
      mpullback_apply_eq_zero (hηd _ (hΦU (hVS hp)))]
  · -- On a pair with a vertical second vector, both terms take the value of `τ`.
    by_cases hρ : ρ (proj p) = 0
    · rw [hτ₁, hρ, zero_smul, zero_add, sub_zero, one_smul]
    have hpS : proj p ∈ S := hρS (subset_tsupport _ hρ)
    have hpe : p ∈ e.source := e.mem_source.2 (hSb hpS).1
    -- `dΦ v` has no component along `EB`.
    have hv1 : (mfderiv IM (𝓘(ℝ, EB).prod IF) Φc p v).1 = 0 := by
      rw [e.fst_mfderiv_patchChart_apply ((hΦc hpS).mdifferentiableAt (by simp))
        ((hproj p).mdifferentiableAt (by simp)) (hSb hpS).2, hv]
      exact map_zero _
    have hvΦ : mfderiv IM (𝓘(ℝ, EB).prod IF) Φc p v =
        ((0 : EB), (mfderiv IM (𝓘(ℝ, EB).prod IF) Φc p v).2) := Prod.ext hv1 rfl
    have hμτ' : μ p ![u, v] = mpullback IM (𝓘(ℝ, EB).prod IF) Φc τ'.val p ![u, v] := by
      rw [mpullback_apply_pair, mpullback_apply_pair, hvΦ]
      exact hηv _ _ _
    have hτ'p := (hτ'τ (proj p) (hSb hpS) hpS.2.1 (e p).2).self_of_nhds
    rw [e.symm_apply_mk_proj hpe] at hτ'p
    rw [hτ₁, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, hμτ', hτ'p, ← add_smul, add_sub_cancel, one_smul]

/-- **A normalized two-form closed near a fibre.** Let `A` be a smooth symplectic atlas of
`proj : M → B` (its coordinate changes preserve `σ`) with compact, connected fibre `F`, over a
Hausdorff base without boundary modelled on a finite-dimensional space, where `F` is Hausdorff,
without boundary and modelled on a finite-dimensional space, and `σ` is nondegenerate on `F` of
dimension `2 * k`. Let `τ` be a vertically closed two-form on `M` that restricts to `σ` on the
fibres of `A`, and whose horizontal spaces form a `C^n` Ehresmann connection `hD`, `1 ≤ n`, with
Hamiltonian curvature. Then every `b₀ : B` has an open neighbourhood `V` with a smooth two-form
`τ₀` on `M` such that
1. the exterior derivative of `τ₀` vanishes at every point over `V`;
2. `τ₀` agrees with `τ` on every pair of vectors `u, v` at a point `p` with `d proj (v) = 0`;
3. `hD.fiberMean A hσ hk τ₀` vanishes at every point of `B`.

By 2, `τ₀` restricts to `σ` and has the horizontal distribution of `τ`. -/
theorem HasHamiltonianCurvature.exists_mextDeriv_eq_zero_fiberMean_eq_zero_near_fiber
    [T2Space B] [ConnectedSpace F] [CompactSpace F] [T2Space F] [BoundarylessManifold IF F]
    {τ : SmoothTwoForm IM M} {n : ℕ∞ω}
    {hD : IsEhresmannConnection IM IB n proj (SmoothTwoForm.horizontalDistribution IB proj τ)}
    {σ : SmoothTwoForm IF F} {k : ℕ} (hH : hD.HasHamiltonianCurvature A σ) (hn : 1 ≤ n)
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hAσ : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hσ : σ.IsNondegenerate) (hk : Module.finrank ℝ EF = 2 * k)
    (hτ : SmoothTwoForm.IsVerticallyClosed IB proj τ) (hτσ : A.RestrictsTo σ τ) (b₀ : B) :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ ∃ τ₀ : SmoothTwoForm IM M,
      (∀ p ∈ proj ⁻¹' V, mextDeriv τ₀.val p = 0) ∧
      (∀ (p : M) (u v : TangentSpace IM p), mfderiv IM IB proj p v = 0 →
        τ₀.val p ![u, v] = τ.val p ![u, v]) ∧
      ∀ (b : B) (w₁ w₂ : TangentSpace IB b), hD.fiberMean A hσ hk τ₀ b w₁ w₂ = 0 := by
  obtain ⟨V, hV, hb₀V, τ₁, hτ₁d, hτ₁τ⟩ :=
    hH.exists_mextDeriv_eq_zero_near_fiber hn hA hσ hτ hτσ b₀
  have ho := hAσ.mono (SmoothForm.diffeomorphStabilizer_le_orientationPreservingSubgroup hσ hk)
  -- `τ₁ - τ` vanishes on pairs with a vertical vector, so it is semibasic.
  have hsb : RoughForm.IsSemibasic IB proj (τ₁ - τ).val :=
    RoughForm.isSemibasic_iff_of_degree_two.2 fun p u v hv ↦ by
      rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hτ₁τ p u v hv,
        sub_self]
  have hτ₁ : τ₁ = τ + (τ₁ - τ) := (add_sub_cancel τ τ₁).symm
  have hτ₁σ : A.RestrictsTo σ τ₁ := by
    rw [hτ₁]
    exact (MapFiber.Atlas.restrictsTo_add_iff hτσ _).2 fun b b' hb' ↦
      (A.trivAt b).mpullback_fiberInclusionMap_eq_zero_of_isSemibasic hb' hsb
  have hτ₁D : SmoothTwoForm.horizontalDistribution IB proj τ₁ =
      SmoothTwoForm.horizontalDistribution IB proj τ := by
    rw [hτ₁]
    exact SmoothTwoForm.horizontalDistribution_add_of_isSemibasic hsb τ
  refine ⟨V, hV, hb₀V, MapFiber.Atlas.normalizeTwoForm hA hσ hk ho τ₁, fun p hp ↦ ?_,
    fun p u v hv ↦ ?_, fiberMean_normalizeTwoForm hD hA hσ hk ho hτ₁σ hτ₁D⟩
  · exact MapFiber.Atlas.mextDeriv_normalizeTwoForm_apply_eq_zero hA hσ hk ho fun y hy ↦
      hτ₁d y (by rw [Set.mem_preimage, hy]; exact hp)
  · rw [MapFiber.Atlas.normalizeTwoForm_apply_of_mfderiv_eq_zero hA hσ hk ho τ₁ u hv,
      hτ₁τ p u v hv]

end IsEhresmannConnection

end TauCeti

end
