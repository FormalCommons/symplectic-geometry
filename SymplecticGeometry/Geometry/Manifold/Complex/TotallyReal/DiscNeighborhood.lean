/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.ChartModification
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.AnalyticThickening
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.BandCutoff
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.ChartPullback
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.HolomorphicExtension
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.IntegrableNeighborhood
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Thickening
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Radial
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Neighborhood
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Contractible
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# The integrable structure across one handle

Let `V` be a Hausdorff, second countable manifold modelled on a finite-dimensional complex
space `E`, with a smooth almost complex structure `J` that is integrable on an open set `U₀`, and
let `W ⊆ U₀` be closed. Let `ι : F → V`, from a finite-dimensional real inner product space, be
smooth and injective on `ball 0 r` for some `r > 1`, with injective differential and tangent
images totally real for `J` at the points of that ball. This file proves
`TauCeti.SmoothAlmostComplexStructure.exists_isIntegrable_nhds_disc`: there is a smooth almost
complex structure `J'` on `V`, equal to `J` off a compact set that misses `W`, integrable on an
open set containing `W` and the image of the closed unit disc, along which `ι` is still totally
real for `J'`. This is Proposition 8.12 of [CieliebakEliashberg2012] for one disc, relative to
`W`; since the change happens off `W`, `J'` agrees with `J` on an open set around all of `W`.

The proof puts together results proved elsewhere in the library:

1. the chart `Ψ` from an open set `S` of `ℂⁿ`, `n = dim_ℂ E`, that thickens the disc to a maximal
   totally real embedding of the real points
   (`SymplecticGeometry.exists_partialDiffeomorph_piOfRealCLM_of_isTotallyReal`), and `J` read in
   `S` as Tau Ceti's `localPullback`, with the transfer of total reality through `Ψ`
   (`PartialDiffeomorph.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff`);
2. the band and cut-offs that keep the changes away from `W` and inside the region where `J` is
   integrable (`SymplecticGeometry.exists_band_cutoffs_piOfRealCLM`);
3. the real analytic approximation of the thickened disc, read in `S`
   (`SymplecticGeometry.exists_contMDiffOn_omega_near_piOfRealCLM`);
4. its holomorphic extension, read in `S`
   (`ContMDiffOn.exists_complexification_partialDiffeomorph_symm_comp_val`);
5. the integrable structure near the real disc in `S`, for any such analytic data close enough to
   the real points
   (`exists_pos_forall_exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM`, in the
   namespace `SymplecticGeometry`);
6. the structure built in `S`, carried back to `V` through `Ψ`
   (`TauCeti.SmoothAlmostComplexStructure.exists_eq_pushforward_of_isCompact`).

The closeness `ε` of step 5 depends only on the data of steps 1 and 2, so it is chosen before the
approximation of step 3. When `U₀` is empty, the cut-off of the band vanishes, and the real points
themselves serve as the analytic data.

The theorem first reduces to the case of a smooth embedding of all of `F` whose tangent images
are totally real everywhere. Since `ι` is an injective immersion near the compact
`closedBall 0 R`, `1 < R < r`, it embeds an open set around it
(`TauCeti.exists_isOpen_isSmoothEmbedding_of_injOn`), and precomposing with a radial smooth
embedding of `F` onto `ball 0 R` that fixes a ball around `closedBall 0 1`
(`SymplecticGeometry.exists_isSmoothEmbedding_range_eq_ball_eqOn_id`) gives such an embedding,
equal to `ι` near the closed unit ball. This is the argument of
`SymplecticGeometry.exists_isSmoothEmbedding_eqOn_ball_of_injOn`, which does not record the
radial embedding it precomposes with; that embedding is needed here to carry total reality.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 8.12 and its proof.
-/

public section

noncomputable section

open Manifold Set Function Module Metric TopologicalSpace
open scoped ContDiff Topology

namespace TauCeti.SmoothAlmostComplexStructure

open SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V]
  [SecondCountableTopology V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The integrable structure across one handle, for a smooth embedding `ι` of all of `F` whose
tangent images are totally real for `J` at every point: the case to which
`exists_isIntegrable_nhds_disc` reduces. -/
private theorem exists_isIntegrable_nhds_disc_of_isSmoothEmbedding
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {U₀ : Opens V}
    (hJ : (J.restrictOpen U₀).IsIntegrable) {W : Set V} (hW : IsClosed W)
    (hWU : W ⊆ U₀) {ι : F → V} (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιJ : ∀ x, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap)) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) (Z : Set V) (O : Opens V),
      IsCompact Z ∧ Disjoint Z W ∧ (∀ y ∉ Z, J'.toEndomorphism y = J.toEndomorphism y) ∧
      W ∪ ι '' closedBall 0 1 ⊆ O ∧ (J'.restrictOpen O).IsIntegrable ∧
      ∀ x ∈ closedBall (0 : F) 1, IsTotallyReal (J'.toEndomorphism (ι x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap) := by
  set n := finrank ℂ E
  set re := Complex.piOfRealCLM (Fin n)
  set D := closedBall (0 : F) 1
  -- The dimension of the disc is at most `n`, so it embeds linearly in `ℝⁿ`.
  have hk : finrank ℝ F ≤ n := by
    have hinj := hι.isImmersion.mfderiv_injective (by simp) (0 : F)
    have h := (hιJ 0).two_mul_finrank_le ((J.injective (ι 0)).comp Subtype.val_injective)
    rw [LinearMap.finrank_range_of_inj hinj] at h
    have hE := finrank_real_of_complex E
    -- The tangent space of `V` at `ι 0` is `E` by definition.
    change 2 * finrank ℝ F ≤ finrank ℝ E at h
    omega
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : F →L[ℝ] Fin n → ℝ, Injective L₀ := by
    obtain ⟨f, hf⟩ := Module.Free.exists_linearMap_injective_of_linearIndependent_of_lift_rank_le
      (M := F) (Pi.basisFun ℝ (Fin n)).linearIndependent
      (by simpa [← Module.finrank_eq_rank] using hk)
    exact ⟨LinearMap.toContinuousLinearMap f, hf⟩
  -- Step 1: the thickened chart `Ψ` around the disc, and `J` read in its source `S`.
  obtain ⟨Ψ, -, -, hΨs, hΨι, -, U, hU, hL₀U, hUΨ⟩ :=
    exists_partialDiffeomorph_piOfRealCLM_of_isTotallyReal J rfl hι hιJ hL₀ isOpen_univ
      (subset_univ _)
  set S : Opens (Fin n → ℂ) := ⟨Ψ.source, Ψ.open_source⟩
  set J₁ := localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J
  set Jf : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] Fin n → ℂ := Ψ.symm.pushforwardEndomorphism J
  have hJ₁ : ∀ (y : S) (v : Fin n → ℂ), J₁ y v = Jf y v :=
    localPullback_toDiffeomorphSourceTarget_apply Ψ J
  have hJf : ContDiffOn ℝ ∞ Jf (S : Set (Fin n → ℂ)) := by
    have h := J.contDiffOn_chartPushforward_toOpenPartialHomeomorph Ψ.symm
    rwa [chartPushforward_toOpenPartialHomeomorph] at h
  have : LocallyCompactSpace S := S.isOpen.locallyCompactSpace
  obtain ⟨σ, hσ⟩ := J₁.exists_compatible
  set U₀' : Opens S := ⟨{z | Ψ z ∈ U₀},
    (Ψ.contMDiffOn.continuousOn.comp_continuous continuous_subtypeVal
      fun z ↦ z.property).isOpen_preimage _ U₀.isOpen⟩
  have hU₀' : (J₁.restrictOpen U₀').IsIntegrable :=
    isIntegrable_restrictOpen_localPullback_toDiffeomorphSourceTarget Ψ hJ fun _ hz ↦ hz
  -- Step 2: a compact `B` around the disc, and the band and cut-offs.
  set X := L₀ '' D
  have hX : IsCompact X := (isCompact_closedBall 0 1).image L₀.continuous
  obtain ⟨B, hB, hXB, hBU⟩ := exists_compact_between hX hU fun _ ⟨x, _, hx⟩ ↦
    hx ▸ hL₀U (mem_range_self x)
  replace hXB := hXB.trans interior_subset
  have hcont : ContinuousOn (Ψ ∘ re) U :=
    Ψ.contMDiffOn.continuousOn.comp re.continuous.continuousOn fun y hy ↦ (hUΨ y hy).1
  set Y := U ∩ (Ψ ∘ re) ⁻¹' U₀
  have hY : IsOpen Y := hcont.isOpen_inter_preimage hU U₀.isOpen
  set O₂ : Set (Fin n → ℂ) := Ψ.source ∩ Ψ ⁻¹' Wᶜ
  have hO₂ : IsOpen O₂ :=
    Ψ.contMDiffOn.continuousOn.isOpen_inter_preimage Ψ.open_source hW.isOpen_compl
  have hBYO : re '' (B \ Y) ⊆ O₂ := by
    rintro _ ⟨x, ⟨hxB, hxY⟩, rfl⟩
    exact ⟨(hUΨ x (hBU hxB)).1, fun hxW ↦ hxY ⟨hBU hxB, hWU hxW⟩⟩
  obtain ⟨P, K, A, β, c, μ, L, hP, hK, hKB, hBPK, hBPY, hβ, hβP, hA, hKA, hc, hcc, hc₀, hc₁, hL,
    hcA, hcY, hμ, hμc, hμ0, hKO, hcμ⟩ := exists_band_cutoffs_piOfRealCLM hB hY hO₂ hBYO
  have hBS : ∀ x ∈ B, re x ∈ S := fun x hx ↦ (hUΨ x (hBU hx)).1
  -- Step 5: the closeness `ε` that the integrable structure near the disc in `S` asks of the
  -- analytic data, chosen before the approximation.
  obtain ⟨ε, hε, h58⟩ :=
    exists_pos_forall_exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM hσ hJ₁ hJf hU₀'
    hB hK hKB hXB hBS
    (fun x hx ↦ (Ψ.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff J re
      (hBS x hx)).2 (hUΨ x (hBU hx)).2)
    hc hcc hc₀ hc₁ hL hβ hP hβP hA hKA hcA (fun x hx ↦ hBPK ⟨hXB hx.1, hx.2⟩)
    (fun x hx hxP ↦ (hBPY ⟨hx, hxP⟩).2) hμ hμc hμ0 hO₂ hKO
    fun z h₁ h₂ ↦ ⟨(hcμ z h₁ h₂).1, hcμ z h₁ h₂⟩
  -- Steps 3 and 4: the analytic disc `φ` and its holomorphic extension `Φ₁`, read in `S`.
  obtain ⟨φ, U', δ, hU', hcU', hφ, hδ, hδε, hφδ, Φ₁, Ω₁, hΩ₁, hΦ₁, hΦhol, hΦA⟩ :
      ∃ (φ : (Fin n → ℝ) → Fin n → ℂ) (U' : Set (Fin n → ℝ)) (δ : ℝ), IsOpen U' ∧
        tsupport c ⊆ U' ∧ ContDiffOn ℝ ∞ φ U' ∧ 0 ≤ δ ∧ δ < ε ∧
        (∀ x ∈ tsupport c, ‖fderiv ℝ φ x - re‖ ≤ δ ∧ ‖φ x - re x‖ ≤ δ) ∧
        ∃ (Φ₁ : (Fin n → ℂ) → Fin n → ℂ) (Ω₁ : Set (Fin n → ℂ)), IsOpen Ω₁ ∧
          ContDiffOn ℝ ∞ Φ₁ Ω₁ ∧
          (∀ z ∈ Ω₁, ∀ u, fderiv ℝ Φ₁ z (Complex.I • u) = Jf (Φ₁ z) (fderiv ℝ Φ₁ z u)) ∧
          ∀ x ∈ A, re x ∈ Ω₁ ∧ Φ₁ (re x) = φ x := by
    have hAc : A ⊆ tsupport c := fun x hx ↦ subset_tsupport _ (by simp [hcA x hx])
    rcases (U₀ : Set V).eq_empty_or_nonempty with h₀ | h₀
    · -- Without an integrable region, the cut-off `c` vanishes and nothing is approximated.
      refine ⟨re, univ, 0, isOpen_univ, subset_univ _, re.contDiff.contDiffOn, le_rfl, hε,
        fun x _ ↦ by simp [re.fderiv], id, ∅, isOpen_empty, contDiffOn_empty, by simp,
        fun x hx ↦ ?_⟩
      have := (hcY (hAc hx)).2
      simp [h₀] at this
    obtain ⟨U', hU', hcU', -, ψ, hψ, -, -, hψT, hφ, hφε⟩ :=
      exists_contMDiffOn_omega_near_piOfRealCLM J hJ h₀ rfl Ψ hcc.isCompact hY hcY
        (fun y hy ↦ (hUΨ y hy.1).1) (fun y hy ↦ hy.2) (fun y hy ↦ (hUΨ y hy.1).2)
        (half_pos hε)
    obtain ⟨Φ₁, Ω₁, hΩ₁, hΦ₁, hΦhol, hΦ⟩ :=
      hψ.exists_complexification_partialDiffeomorph_symm_comp_val (J₁ := Jf)
        (fun z hz v ↦ Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J hz v) hU' hψT
    exact ⟨_, U', ε / 2, hU', hcU', hφ, by positivity, half_lt_self hε,
      fun x hx ↦ ⟨(hφε x hx).2.le, (hφε x hx).1.le⟩, Φ₁, Ω₁, hΩ₁, hΦ₁, hΦhol,
      fun x hx ↦ hΦ x (hcU' (hAc hx))⟩
  obtain ⟨J₁'', Z, O₁, hZ, hZO, hJZ, -, hO₁, hXO₁⟩ :=
    h58 φ U' δ hU' hcU' hφ hδ hδε hφδ Φ₁ Ω₁ hΩ₁ hΦ₁ hΦhol hΦA
  -- Step 6: back to `V`, through `Ψ` read as a partial diffeomorphism from `S`.
  have hS : Nonempty S := ⟨⟨_, hΨs 0⟩⟩
  set G := Ψ.subtypeRestr S hS
  have hGs : G.source = univ := Ψ.subtypeRestr_source_eq_univ hS subset_rfl
  obtain ⟨J', hoff, hpush, hint⟩ := exists_eq_pushforward_of_isCompact G J J₁'' hZ
    (by simp [hGs]) fun z _ hzZ v ↦ by
      have h : J₁'' z v = J₁ z v := by
        simpa using congr($(hJZ z hzZ) v)
      rw [h]
      exact mfderiv_subtypeRestr_apply_localPullback_toDiffeomorphSourceTarget Ψ J hS z v
  obtain ⟨O, hO, hOint⟩ := hint hJ hO₁
  have hGZW : Disjoint (G '' Z) W := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    rw [Ψ.subtypeRestr_apply]
    exact (hZO ⟨z, hz, rfl⟩).2
  have hιG : ∀ x (hx : re (L₀ x) ∈ S), ι x = G ⟨_, hx⟩ := fun x hx ↦ by
    rw [Ψ.subtypeRestr_apply, hΨι]
  refine ⟨J', G '' Z, O, hZ.image_of_continuousOn (G.contMDiffOn.continuousOn.mono (by simp [hGs])),
    hGZW, fun y hy ↦ ContinuousLinearMap.ext (hoff y hy), ?_, hOint, ?_⟩
  · rintro y (hy | ⟨x, hx, rfl⟩)
    · exact hO (Or.inl ⟨hWU hy, fun hyZ ↦ Set.disjoint_left.1 hGZW hyZ hy⟩)
    · obtain ⟨hx', hxO, -⟩ := hXO₁ _ ⟨x, hx, rfl⟩
      exact hO (Or.inr ⟨_, ⟨hxO, by simp [hGs]⟩, (hιG x hx').symm⟩)
  · intro x hx
    obtain ⟨hx', -, hmax⟩ := hXO₁ _ ⟨x, hx, rfl⟩
    set z : S := ⟨_, hx'⟩
    -- At `z`, the structure built in `S` is `J'` read through `Ψ`.
    have hJz : J₁''.toEndomorphism z = Ψ.symm.pushforwardEndomorphism J' (re (L₀ x)) := by
      refine ContinuousLinearMap.ext fun v ↦ (Ψ.isInvertible_mfderiv (by simp) hx').injective ?_
      have h := hpush z (by simp [hGs]) v
      beta_reduce at h
      rw [Ψ.mfderiv_subtypeRestr_apply, Ψ.mfderiv_subtypeRestr_apply, Ψ.subtypeRestr_apply] at h
      exact h.trans (Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J' hx' v).symm
    have hmax' : IsMaximalTotallyReal (J₁''.toEndomorphism z).toLinearMap
        (LinearMap.range re.toLinearMap) := by
      convert hmax using 1
      exact LinearMap.ext fun v ↦ (J₁''.almostComplexStructureAt_apply z v).symm
    rw [hJz] at hmax'
    have hιc : ι = (Ψ ∘ re) ∘ L₀ := funext fun y ↦ (hΨι y).symm
    rw [hιc]
    exact ((Ψ.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff J' re hx').1
      hmax').isTotallyReal.range_mfderiv_comp
      ((Ψ.mdifferentiableAt (by simp) hx').comp _ re.mdifferentiableAt) L₀.mdifferentiableAt

/-- **The integrable structure across one handle.** Let `J` be a smooth almost complex structure
on `V`, integrable on an open set `U₀`, and let `W ⊆ U₀` be closed. Let `ι : F → V` be smooth on
`ball 0 r` for some `r > 1`, injective there, with injective differential at each point of that
ball and tangent images there totally real for `J`. Then there are a smooth almost complex
structure `J'` on `V`, a compact set `Z` disjoint from `W` off which `J' = J`, and an open set
`O` containing `W` and the image under `ι` of the closed unit ball, such that `J'` is integrable
on `O` and the tangent images of `ι` at the points of the closed unit ball are totally real for
`J'`. This is [CieliebakEliashberg2012], Proposition 8.12, for one disc, relative to `W`. -/
theorem exists_isIntegrable_nhds_disc
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {U₀ : Opens V}
    (hJ : (J.restrictOpen U₀).IsIntegrable) {W : Set V} (hW : IsClosed W)
    (hWU : W ⊆ U₀) {ι : F → V} {r : ℝ} (hr : 1 < r)
    (hι : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι (ball 0 r)) (hιinj : InjOn ι (ball 0 r))
    (hιimm : ∀ x ∈ ball (0 : F) r, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x))
    (hιJ : ∀ x ∈ ball (0 : F) r, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap)) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) (Z : Set V) (O : Opens V),
      IsCompact Z ∧ Disjoint Z W ∧ (∀ y ∉ Z, J'.toEndomorphism y = J.toEndomorphism y) ∧
      W ∪ ι '' closedBall 0 1 ⊆ O ∧ (J'.restrictOpen O).IsIntegrable ∧
      ∀ x ∈ closedBall (0 : F) 1, IsTotallyReal (J'.toEndomorphism (ι x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap) := by
  -- Radii `1 < r₁ < R < r`; `ι` embeds an open set `U` around `closedBall 0 R`.
  set R := (1 + r) / 2
  set r₁ := (1 + R) / 2
  have hRr : closedBall (0 : F) R ⊆ ball 0 r :=
    closedBall_subset_ball (by simp only [R]; linarith)
  obtain ⟨U, hRU, -, hU⟩ := TauCeti.exists_isOpen_isSmoothEmbedding_of_injOn isOpen_ball hι
    (isCompact_closedBall (0 : F) R) hRr (hιinj.mono hRr) fun x hx ↦ hιimm x (hRr hx)
  -- A radial embedding `σ` of `F` onto `ball 0 R` that is the identity on `ball 0 r₁`, so that
  -- `ι ∘ σ` is a smooth embedding of all of `F` that agrees with `ι` near `closedBall 0 1`.
  obtain ⟨σ, hσ, hσR, hσr, -⟩ := exists_isSmoothEmbedding_range_eq_ball_eqOn_id (E := F)
    (r := r₁) (R := R) (by simp only [R]; linarith) (by simp only [r₁, R]; linarith)
  have hσR' (x : F) : σ x ∈ closedBall (0 : F) R :=
    ball_subset_closedBall (hσR ▸ mem_range_self x)
  have hισ : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (ι ∘ σ) :=
    hU.comp_of_boundaryless (hσ.codRestrict U fun x ↦ hRU (hσR' x)) (by simp)
  have hιd (x : F) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι (σ x) :=
    (hι.contMDiffAt (isOpen_ball.mem_nhds (hRr (hσR' x)))).mdifferentiableAt (by simp)
  obtain ⟨J', Z, O, hZ, hZW, hJZ, hWO, hO, hJ'⟩ :=
    exists_isIntegrable_nhds_disc_of_isSmoothEmbedding J hJ hW hWU hισ fun x ↦
      (hιJ _ (hRr (hσR' x))).range_mfderiv_comp (hιd x)
        (hσ.contMDiff.mdifferentiableAt (by simp))
  have h1 : closedBall (0 : F) 1 ⊆ ball 0 r₁ :=
    closedBall_subset_ball (by simp only [r₁, R]; linarith)
  have hισι : EqOn (ι ∘ σ) ι (ball 0 r₁) := fun x hx ↦ by rw [comp_apply, hσr hx, id]
  refine ⟨J', Z, O, hZ, hZW, hJZ, by rwa [← (hισι.mono h1).image_eq], hO, fun x hx ↦ ?_⟩
  have hev : ι ∘ σ =ᶠ[𝓝 x] ι :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (h1 hx)) hισι
  have h := hJ' x hx
  rwa [hev.mfderiv_eq, hισι (h1 hx)] at h

end TauCeti.SmoothAlmostComplexStructure

end
