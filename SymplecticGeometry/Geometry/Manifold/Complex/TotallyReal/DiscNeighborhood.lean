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
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Radial
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Contractible
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Tames
import TauCeti.Topology.Algebra.Support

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
Unlike the proposition, it does not make `J'` `C⁰`-close to `J`, nor confine the change to a
given neighbourhood of the disc.

The file also proves a second form,
`TauCeti.SmoothAlmostComplexStructure.exists_isIntegrable_nhds_disc_of_tames`: if a smooth
two-form `σ` tames `J` at the points of the image of the closed unit disc, then `σ` also tames
`J'` at every point of an open set around that image. This is the form that the proof of
Proposition 13.12 of [CieliebakEliashberg2012] uses. The first form follows from it, applied to
a two-form compatible with `J` (`TauCeti.SmoothAlmostComplexStructure.exists_compatible`), so the
construction is carried out once.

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
   (`TauCeti.SmoothAlmostComplexStructure.exists_eq_pushforward_localPullback_of_isCompact`).

The closeness `ε` of step 5 depends only on the data of steps 1 and 2, so it is chosen before the
approximation of step 3. When `U₀` is empty, the cut-off of the band vanishes, and the real points
themselves serve as the analytic data.

The proof is split into private lemmas along these steps: steps 3 and 4 for a given cut-off,
steps 2 to 5 for a given chart `Ψ`, and step 6 with the reading of `J'` back through `Ψ` at the
points of the disc; the proof for a smooth embedding chooses `Ψ` and the taming neighbourhood of
step 5, and puts these together.

For the second form, step 5 is asked in addition to keep `J₁''` at the real points of the disc
inside the set of pairs `(z, A)` for which `σ`, read through the derivative of `Ψ` at `z`, tames
`A`. That set is a neighbourhood of each pair `(re x, J read in S at re x)`
(`TauCeti.SmoothTwoForm.eventually_forall_eval₂_mfderiv_pos`), as `σ` tames `J` along the disc
(`PartialDiffeomorph.forall_eval₂_mfderiv_pushforwardEndomorphism_symm_pos_iff`). Since `J₁''` at
such a point is `J'` read through `Ψ`, the same iff shows that `σ` tames `J'` at the points of
the disc, and taming is open in the point
(`TauCeti.SmoothTwoForm.isOpen_setOfPred_forall_eval₂_pos`).

The theorem first reduces to the case of a smooth embedding of all of `F` whose tangent images
are totally real everywhere. Since `ι` is an injective immersion near the compact
`closedBall 0 R`, `1 < R < r`, precomposing it with a radial smooth embedding `ρ` of `F` onto
`ball 0 R` that fixes a ball around `closedBall 0 1` gives such an embedding, equal to `ι` near
the closed unit ball (`SymplecticGeometry.exists_isSmoothEmbedding_eqOn_ball_of_injOn`); total
reality passes to `ι ∘ ρ` through the differential of `ρ`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 8.12 and its proof, and the proof of Proposition 13.12.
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

/-- Steps 3 and 4 of the proof: an analytic disc `φ`, close to the real points on the support of
a cut-off `c` whose support lies in an open set `Y` of real points that `Ψ` maps into `U₀`, and a
holomorphic extension `Φ₁` of `φ` on the set `A` where `c = 1`, for the field `Ψ⁻¹_* J`. -/
private theorem exists_analytic_near_piOfRealCLM_of_tsupport
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {U₀ : Opens V}
    (hJ : (J.restrictOpen U₀).IsIntegrable) {n : ℕ} (hn : finrank ℂ E = n)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (Fin n → ℂ) V ∞)
    {Y A : Set (Fin n → ℝ)} (hY : IsOpen Y)
    (hYΨ : ∀ y ∈ Y, Complex.piOfRealCLM (Fin n) y ∈ Ψ.source ∧
      Ψ (Complex.piOfRealCLM (Fin n) y) ∈ U₀ ∧
      IsMaximalTotallyReal (J.toEndomorphism (Ψ (Complex.piOfRealCLM (Fin n) y))).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
          (Ψ ∘ Complex.piOfRealCLM (Fin n)) y).toLinearMap))
    {c : (Fin n → ℝ) → ℝ} (hcc : HasCompactSupport c) (hcY : tsupport c ⊆ Y)
    (hcA : ∀ x ∈ A, c x = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : (Fin n → ℝ) → Fin n → ℂ) (U' : Set (Fin n → ℝ)) (δ : ℝ), IsOpen U' ∧
      tsupport c ⊆ U' ∧ ContDiffOn ℝ ∞ φ U' ∧ 0 ≤ δ ∧ δ < ε ∧
      (∀ x ∈ tsupport c, ‖fderiv ℝ φ x - Complex.piOfRealCLM (Fin n)‖ ≤ δ ∧
        ‖φ x - Complex.piOfRealCLM (Fin n) x‖ ≤ δ) ∧
      ∃ (Φ₁ : (Fin n → ℂ) → Fin n → ℂ) (Ω₁ : Set (Fin n → ℂ)), IsOpen Ω₁ ∧
        ContDiffOn ℝ ∞ Φ₁ Ω₁ ∧
        (∀ z ∈ Ω₁, ∀ u, fderiv ℝ Φ₁ z (Complex.I • u) =
          Ψ.symm.pushforwardEndomorphism J (Φ₁ z) (fderiv ℝ Φ₁ z u)) ∧
        ∀ x ∈ A, Complex.piOfRealCLM (Fin n) x ∈ Ω₁ ∧
          Φ₁ (Complex.piOfRealCLM (Fin n) x) = φ x := by
  set re := Complex.piOfRealCLM (Fin n)
  have hAc : A ⊆ tsupport c := fun x hx ↦ TauCeti.preimage_one_subset_tsupport c (hcA x hx)
  rcases (U₀ : Set V).eq_empty_or_nonempty with h₀ | h₀
  · -- Without an integrable region, `A` is empty and nothing is approximated.
    refine ⟨re, univ, 0, isOpen_univ, subset_univ _, re.contDiff.contDiffOn, le_rfl, hε,
      fun x _ ↦ by simp [re.fderiv], id, ∅, isOpen_empty, contDiffOn_empty, by simp,
      fun x hx ↦ ?_⟩
    have := (hYΨ x (hcY (hAc hx))).2.1
    rw [← SetLike.mem_coe, h₀] at this
    exact this.elim
  obtain ⟨U', hU', hcU', -, ψ, hψ, -, -, hψT, hφ, hφε⟩ :=
    exists_contMDiffOn_omega_near_piOfRealCLM J hJ h₀ hn Ψ hcc.isCompact hY hcY
      (fun y hy ↦ (hYΨ y hy).1) (fun y hy ↦ (hYΨ y hy).2.1) (fun y hy ↦ (hYΨ y hy).2.2)
      (half_pos hε)
  obtain ⟨Φ₁, Ω₁, hΩ₁, hΦ₁, hΦhol, hΦ⟩ :=
    hψ.exists_complexification_partialDiffeomorph_symm_comp_val
      (J₁ := Ψ.symm.pushforwardEndomorphism J)
      (fun z hz v ↦ Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J hz v) hU' hψT
  exact ⟨_, U', ε / 2, hU', hcU', hφ, by positivity, half_lt_self hε,
    fun x hx ↦ ⟨(hφε x hx).2.le, (hφε x hx).1.le⟩, Φ₁, Ω₁, hΩ₁, hΦ₁, hΦhol,
    fun x hx ↦ hΦ x (hcU' (hAc hx))⟩

/-- Steps 2 to 5 of the proof, in the source `S` of a partial diffeomorphism `Ψ` from `ℂⁿ`, for
an open set `U` of real points that `Ψ` maps with maximal totally real tangent images, a compact
`X ⊆ U`, and a set `𝒯` of pairs that is a neighbourhood of `(re x, Ψ⁻¹_* J (re x))` for each
`x ∈ X`. There are a structure `J₁''` on `S`, equal to the pullback of `J` off a compact set
`Z` that `Ψ` maps off `W`, and an open set `O₁` on which `J₁''` is integrable, such that at each
real point `re x`, `x ∈ X`, `re x` lies in `O₁`, the real points are maximal totally real for
`J₁''`, and the value of `J₁''` there lies in `𝒯`. -/
private theorem exists_isIntegrable_source_of_isMaximalTotallyReal
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {U₀ : Opens V}
    (hJ : (J.restrictOpen U₀).IsIntegrable) {W : Set V} (hW : IsClosed W) (hWU : W ⊆ U₀)
    {n : ℕ} (hn : finrank ℂ E = n)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (Fin n → ℂ) V ∞)
    {U X : Set (Fin n → ℝ)} (hU : IsOpen U) (hX : IsCompact X) (hXU : X ⊆ U)
    (hUΨ : ∀ y ∈ U, Complex.piOfRealCLM (Fin n) y ∈ Ψ.source ∧
      IsMaximalTotallyReal (J.toEndomorphism (Ψ (Complex.piOfRealCLM (Fin n) y))).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
          (Ψ ∘ Complex.piOfRealCLM (Fin n)) y).toLinearMap))
    {𝒯 : Set ((Fin n → ℂ) × ((Fin n → ℂ) →L[ℝ] Fin n → ℂ))}
    (h𝒯 : ∀ x ∈ X, 𝒯 ∈ 𝓝 (Complex.piOfRealCLM (Fin n) x,
      Ψ.symm.pushforwardEndomorphism J (Complex.piOfRealCLM (Fin n) x))) :
    ∃ (J₁'' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ)
        (⟨Ψ.source, Ψ.open_source⟩ : Opens (Fin n → ℂ)))
      (Z : Set (⟨Ψ.source, Ψ.open_source⟩ : Opens (Fin n → ℂ)))
      (O₁ : Opens (⟨Ψ.source, Ψ.open_source⟩ : Opens (Fin n → ℂ))),
      IsCompact Z ∧ Subtype.val '' Z ⊆ Ψ.source ∩ Ψ ⁻¹' Wᶜ ∧
      (∀ z ∉ Z, ∀ v, J₁'' z v =
        localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J z v) ∧
      (J₁''.restrictOpen O₁).IsIntegrable ∧
      ∀ x ∈ X, ∃ hx : Complex.piOfRealCLM (Fin n) x ∈ Ψ.source,
        (⟨_, hx⟩ : (⟨Ψ.source, Ψ.open_source⟩ : Opens (Fin n → ℂ))) ∈ O₁ ∧
        IsMaximalTotallyReal (J₁''.almostComplexStructureAt ⟨_, hx⟩).toLinearMap
          (LinearMap.range (Complex.piOfRealCLM (Fin n)).toLinearMap) ∧
        (Complex.piOfRealCLM (Fin n) x,
          (J₁''.toEndomorphism ⟨_, hx⟩ : (Fin n → ℂ) →L[ℝ] Fin n → ℂ)) ∈ 𝒯 := by
  set re := Complex.piOfRealCLM (Fin n)
  set S : Opens (Fin n → ℂ) := ⟨Ψ.source, Ψ.open_source⟩
  set J₁ := localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J
  set Jf : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] Fin n → ℂ := Ψ.symm.pushforwardEndomorphism J
  have hJf : ContDiffOn ℝ ∞ Jf (S : Set (Fin n → ℂ)) := by
    have h := J.contDiffOn_chartPushforward_toOpenPartialHomeomorph Ψ.symm
    rwa [chartPushforward_toOpenPartialHomeomorph] at h
  have : LocallyCompactSpace S := S.isOpen.locallyCompactSpace
  obtain ⟨σ₁, hσ₁⟩ := J₁.exists_compatible
  set U₀' : Opens S := ⟨{z | Ψ z ∈ U₀},
    (Ψ.contMDiffOn.continuousOn.comp_continuous continuous_subtypeVal
      fun z ↦ z.property).isOpen_preimage _ U₀.isOpen⟩
  have hU₀' : (J₁.restrictOpen U₀').IsIntegrable :=
    isIntegrable_restrictOpen_localPullback_toDiffeomorphSourceTarget Ψ hJ fun _ hz ↦ hz
  -- Step 2: a compact `B` around `X`, and the band and cut-offs.
  obtain ⟨B, hB, hXB, hBU⟩ := exists_compact_between hX hU hXU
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
  -- Step 5: the closeness `ε` asked of the analytic data, chosen before the approximation.
  obtain ⟨ε, hε, h58⟩ :=
    exists_pos_forall_exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM hσ₁
    (localPullback_toDiffeomorphSourceTarget_apply Ψ J) hJf hU₀' hB hK hKB hXB hX hBS
    (fun x hx ↦ (Ψ.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff J re
      (hBS x hx)).2 (hUΨ x (hBU hx)).2)
    hc hcc hc₀ hc₁ hL hβ hP hβP hA hKA hcA (fun x hx ↦ hBPK ⟨hXB hx.1, hx.2⟩)
    (fun x hx hxP ↦ (hBPY ⟨hx, hxP⟩).2) hμ hμc hμ0 hO₂ hKO
    (fun z h₁ h₂ ↦ ⟨(hcμ z h₁ h₂).1, hcμ z h₁ h₂⟩) h𝒯
  -- Steps 3 and 4, and step 5 for their analytic data.
  obtain ⟨φ, U', δ, hU', hcU', hφ, hδ, hδε, hφδ, Φ₁, Ω₁, hΩ₁, hΦ₁, hΦhol, hΦA⟩ :=
    exists_analytic_near_piOfRealCLM_of_tsupport J hJ hn Ψ hY
      (fun y hy ↦ ⟨(hUΨ y hy.1).1, hy.2, (hUΨ y hy.1).2⟩) hcc hcY hcA hε
  obtain ⟨J₁'', Z, O₁, hZ, hZO, hJZ, -, hO₁, hXO₁⟩ :=
    h58 φ U' δ hU' hcU' hφ hδ hδε hφδ Φ₁ Ω₁ hΩ₁ hΦ₁ hΦhol hΦA
  exact ⟨J₁'', Z, O₁, hZ, hZO, fun z hz v ↦ by simpa using congr($(hJZ z hz) v), hO₁, hXO₁⟩

omit [SecondCountableTopology V] [FiniteDimensional ℝ F] in
/-- Step 6 of the proof, and its conclusion. Let `Ψ` be a partial diffeomorphism from `ℂⁿ` to `V`
with `Ψ (re (L₀ x)) = ι x`, and `J₁''` a structure on the source of `Ψ`, equal to the pullback
of `J` off a compact set `Z` that `Ψ` maps off `W`, integrable on an open set `O₁`, such that at
the points `re (L₀ x)`, `x` in the closed unit ball, `O₁` contains them, the real points are
maximal totally real for `J₁''`, and `σ`, read through `Ψ`, tames `J₁''`. Then `J₁''`, carried
back to `V` through `Ψ`, has the properties of `exists_isIntegrable_nhds_disc_of_tames`. -/
private theorem exists_isIntegrable_nhds_disc_of_source
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {U₀ : Opens V}
    (hJ : (J.restrictOpen U₀).IsIntegrable) {W : Set V} (hWU : W ⊆ U₀) {n : ℕ}
    (Ψ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (Fin n → ℂ) V ∞) {ι : F → V}
    {L₀ : F →L[ℝ] Fin n → ℝ} (hΨι : ∀ x, Ψ (Complex.piOfRealCLM (Fin n) (L₀ x)) = ι x)
    (σ : SmoothTwoForm 𝓘(ℝ, E) V)
    (J₁'' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ)
      (⟨Ψ.source, Ψ.open_source⟩ : Opens (Fin n → ℂ)))
    {Z : Set (⟨Ψ.source, Ψ.open_source⟩ : Opens (Fin n → ℂ))}
    {O₁ : Opens (⟨Ψ.source, Ψ.open_source⟩ : Opens (Fin n → ℂ))}
    (hZ : IsCompact Z) (hZW : Subtype.val '' Z ⊆ Ψ.source ∩ Ψ ⁻¹' Wᶜ)
    (hJZ : ∀ z ∉ Z, ∀ v, J₁'' z v =
      localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J z v)
    (hO₁ : (J₁''.restrictOpen O₁).IsIntegrable)
    (hD : ∀ x ∈ closedBall (0 : F) 1, ∃ hx : Complex.piOfRealCLM (Fin n) (L₀ x) ∈ Ψ.source,
      (⟨_, hx⟩ : (⟨Ψ.source, Ψ.open_source⟩ : Opens (Fin n → ℂ))) ∈ O₁ ∧
      IsMaximalTotallyReal (J₁''.almostComplexStructureAt ⟨_, hx⟩).toLinearMap
        (LinearMap.range (Complex.piOfRealCLM (Fin n)).toLinearMap) ∧
      ∀ u, u ≠ 0 → 0 < σ.eval₂ (Ψ (Complex.piOfRealCLM (Fin n) (L₀ x)))
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (Complex.piOfRealCLM (Fin n) (L₀ x)) u)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (Complex.piOfRealCLM (Fin n) (L₀ x))
          (J₁''.toEndomorphism ⟨_, hx⟩ u))) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) (Z : Set V) (O T : Opens V),
      IsCompact Z ∧ Disjoint Z W ∧ (∀ y ∉ Z, J'.toEndomorphism y = J.toEndomorphism y) ∧
      W ∪ ι '' closedBall 0 1 ⊆ O ∧ (J'.restrictOpen O).IsIntegrable ∧
      (∀ x ∈ closedBall (0 : F) 1, IsTotallyReal (J'.toEndomorphism (ι x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap)) ∧
      ι '' closedBall 0 1 ⊆ T ∧
      ∀ y ∈ T, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 → 0 < σ.eval₂ y v (J' y v) := by
  set re := Complex.piOfRealCLM (Fin n)
  obtain ⟨J', hoff, hJz, hint⟩ :=
    exists_eq_pushforward_localPullback_of_isCompact Ψ J J₁'' hZ hJZ
  obtain ⟨O, hO, hOint⟩ := hint hJ hO₁
  have hZ'W : Disjoint (Ψ '' (Subtype.val '' Z)) W := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, hz, rfl⟩
    exact (hZW hz).2
  -- `σ` tames `J'` at the points of the disc, since it tames `J₁''`, read through `Ψ`, there.
  have hσJ' : ∀ x ∈ closedBall (0 : F) 1, ∀ v : TangentSpace 𝓘(ℝ, E) (ι x), v ≠ 0 →
      0 < σ.eval₂ (ι x) v (J' (ι x) v) := by
    intro x hx v hv
    obtain ⟨hx', -, -, hσx⟩ := hD x hx
    have h := (Ψ.forall_eval₂_mfderiv_pushforwardEndomorphism_symm_pos_iff J' σ hx').1
      fun u hu ↦ hJz ⟨_, hx'⟩ ▸ hσx u hu
    rw [hΨι] at h
    exact h v hv
  have hT := σ.isOpen_setOfPred_forall_eval₂_pos isOpen_univ
    J'.toEndomorphism.contMDiff.continuous.continuousOn
  refine ⟨J', _, O, ⟨_, hT⟩, (hZ.image continuous_subtypeVal).image_of_continuousOn
      (Ψ.contMDiffOn.continuousOn.mono fun _ h ↦ (hZW h).1),
    hZ'W, fun y hy ↦ ContinuousLinearMap.ext (hoff y hy), ?_, hOint, ?_,
    fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨mem_univ _, hσJ' x hx⟩, fun y hy ↦ hy.2⟩
  · rintro y (hy | ⟨x, hx, rfl⟩)
    · exact hO (Or.inl ⟨hWU hy, fun hyZ ↦ Set.disjoint_left.1 hZ'W hyZ hy⟩)
    · obtain ⟨hx', hxO, -⟩ := hD x hx
      exact hO (Or.inr ⟨_, ⟨⟨_, hx'⟩, hxO, rfl⟩, hΨι x⟩)
  · intro x hx
    obtain ⟨hx', -, hmax, -⟩ := hD x hx
    have hmax' : IsMaximalTotallyReal (J₁''.toEndomorphism ⟨_, hx'⟩).toLinearMap
        (LinearMap.range re.toLinearMap) := by
      convert hmax using 1
      exact LinearMap.ext fun v ↦ (J₁''.almostComplexStructureAt_apply _ v).symm
    rw [hJz ⟨_, hx'⟩] at hmax'
    have hιc : ι = (Ψ ∘ re) ∘ L₀ := funext fun y ↦ (hΨι y).symm
    rw [hιc]
    exact ((Ψ.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff J' re hx').1
      hmax').isTotallyReal.range_mfderiv_comp
      ((Ψ.mdifferentiableAt (by simp) hx').comp _ re.mdifferentiableAt) L₀.mdifferentiableAt

/-- The integrable structure across one handle, keeping a form `σ` that tames `J` along the disc,
for a smooth embedding `ι` of all of `F` whose tangent images are totally real for `J` at every
point: the case to which `exists_isIntegrable_nhds_disc_of_tames` reduces. -/
private theorem exists_isIntegrable_nhds_disc_of_isSmoothEmbedding
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {U₀ : Opens V}
    (hJ : (J.restrictOpen U₀).IsIntegrable) {W : Set V} (hW : IsClosed W)
    (hWU : W ⊆ U₀) {ι : F → V} (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιJ : ∀ x, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (σ : SmoothTwoForm 𝓘(ℝ, E) V)
    (hσ : ∀ x ∈ closedBall (0 : F) 1, ∀ v : TangentSpace 𝓘(ℝ, E) (ι x), v ≠ 0 →
      0 < σ.eval₂ (ι x) v (J (ι x) v)) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) (Z : Set V) (O T : Opens V),
      IsCompact Z ∧ Disjoint Z W ∧ (∀ y ∉ Z, J'.toEndomorphism y = J.toEndomorphism y) ∧
      W ∪ ι '' closedBall 0 1 ⊆ O ∧ (J'.restrictOpen O).IsIntegrable ∧
      (∀ x ∈ closedBall (0 : F) 1, IsTotallyReal (J'.toEndomorphism (ι x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap)) ∧
      ι '' closedBall 0 1 ⊆ T ∧
      ∀ y ∈ T, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 → 0 < σ.eval₂ y v (J' y v) := by
  set n := finrank ℂ E
  set re := Complex.piOfRealCLM (Fin n)
  -- The dimension of the disc is at most `n`, so it embeds linearly in `ℝⁿ`.
  have hk : finrank ℝ F ≤ n := (hιJ 0).finrank_le_finrank_complex_of_range_mfderiv J
    (hι.isImmersion.mfderiv_injective (by simp) 0)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : F →L[ℝ] Fin n → ℝ, Injective L₀ := by
    obtain ⟨f, hf⟩ := Module.Free.exists_linearMap_injective_of_linearIndependent_of_lift_rank_le
      (M := F) (Pi.basisFun ℝ (Fin n)).linearIndependent
      (by simpa [← Module.finrank_eq_rank] using hk)
    exact ⟨LinearMap.toContinuousLinearMap f, hf⟩
  -- Step 1: the thickened chart `Ψ` around the disc.
  obtain ⟨Ψ, -, -, -, hΨι, -, U, hU, hL₀U, hUΨ⟩ :=
    exists_partialDiffeomorph_piOfRealCLM_of_isTotallyReal J rfl hι hιJ hL₀ isOpen_univ
      (subset_univ _)
  -- The pairs `(z, A)` for which `σ`, read through `Ψ` at `z`, tames `A`; near each real point of
  -- the disc, they contain the pairs close to `(re x, Ψ⁻¹_* J (re x))`.
  set 𝒯 : Set ((Fin n → ℂ) × ((Fin n → ℂ) →L[ℝ] Fin n → ℂ)) :=
    {p | ∀ u, u ≠ 0 → 0 < σ.eval₂ (Ψ p.1) (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ p.1 u)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ p.1 (p.2 u))}
  have h𝒯 : ∀ x ∈ L₀ '' closedBall 0 1,
      𝒯 ∈ 𝓝 (re x, Ψ.symm.pushforwardEndomorphism J (re x)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxS : re (L₀ x) ∈ Ψ.source := (hUΨ _ (hL₀U (mem_range_self x))).1
    refine SmoothTwoForm.eventually_forall_eval₂_mfderiv_pos σ
      ((Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hxS)).of_le (by simp))
      ((Ψ.forall_eval₂_mfderiv_pushforwardEndomorphism_symm_pos_iff J σ hxS).2 ?_)
    rw [hΨι]
    exact hσ x hx
  -- Steps 2 to 5 in the source of `Ψ`, then step 6.
  obtain ⟨J₁'', Z, O₁, hZ, hZW, hJZ, hO₁, hX⟩ :=
    exists_isIntegrable_source_of_isMaximalTotallyReal J hJ hW hWU rfl Ψ hU
      ((isCompact_closedBall 0 1).image L₀.continuous)
      (fun _ ⟨x, _, hx⟩ ↦ hx ▸ hL₀U (mem_range_self x)) hUΨ h𝒯
  exact exists_isIntegrable_nhds_disc_of_source J hJ hWU Ψ hΨι σ J₁'' hZ hZW hJZ hO₁
    fun x hx ↦ hX _ ⟨x, hx, rfl⟩

/-- **The integrable structure across one handle, keeping a taming form.** Let `J` be a smooth
almost complex structure on `V`, integrable on an open set `U₀`, and let `W ⊆ U₀` be closed. Let
`ι : F → V` be smooth on `ball 0 r` for some `r > 1`, injective there, with injective
differential at each point of that ball and tangent images there totally real for `J`, and let
the smooth two-form `σ` tame `J` at the points of the image under `ι` of the closed unit ball.
Then there are a smooth almost complex structure `J'` on `V`, a compact set `Z` disjoint from `W`
off which `J' = J`, an open set `O` containing `W` and the image under `ι` of the closed unit
ball, and an open set `T` containing that image, such that `J'` is integrable on `O`, the
tangent images of `ι` at the points of the closed unit ball are totally real for `J'`, and `σ`
tames `J'` at every point of `T`. This is [CieliebakEliashberg2012], Proposition 8.12, for one
disc, relative to `W`, with the taming kept as in the proof of Proposition 13.12 there; unlike
the proposition, it does not make `J'` `C⁰`-close to `J` nor put `Z` inside a given
neighbourhood of the disc. -/
theorem exists_isIntegrable_nhds_disc_of_tames
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {U₀ : Opens V}
    (hJ : (J.restrictOpen U₀).IsIntegrable) {W : Set V} (hW : IsClosed W)
    (hWU : W ⊆ U₀) {ι : F → V} {r : ℝ} (hr : 1 < r)
    (hι : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι (ball 0 r)) (hιinj : InjOn ι (ball 0 r))
    (hιimm : ∀ x ∈ ball (0 : F) r, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x))
    (hιJ : ∀ x ∈ ball (0 : F) r, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (σ : SmoothTwoForm 𝓘(ℝ, E) V)
    (hσ : ∀ x ∈ closedBall (0 : F) 1, ∀ v : TangentSpace 𝓘(ℝ, E) (ι x), v ≠ 0 →
      0 < σ.eval₂ (ι x) v (J (ι x) v)) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) (Z : Set V) (O T : Opens V),
      IsCompact Z ∧ Disjoint Z W ∧ (∀ y ∉ Z, J'.toEndomorphism y = J.toEndomorphism y) ∧
      W ∪ ι '' closedBall 0 1 ⊆ O ∧ (J'.restrictOpen O).IsIntegrable ∧
      (∀ x ∈ closedBall (0 : F) 1, IsTotallyReal (J'.toEndomorphism (ι x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap)) ∧
      ι '' closedBall 0 1 ⊆ T ∧
      ∀ y ∈ T, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 → 0 < σ.eval₂ y v (J' y v) := by
  -- Radii `1 < r₁ < R < r`, and a radial embedding `ρ` of `F` onto `ball 0 R` that is the
  -- identity on `ball 0 r₁`, such that `ι ∘ ρ` is a smooth embedding of all of `F`; it agrees
  -- with `ι` near `closedBall 0 1`.
  set R := (1 + r) / 2
  set r₁ := (1 + R) / 2
  have hRr : closedBall (0 : F) R ⊆ ball 0 r :=
    closedBall_subset_ball (by simp only [R]; linarith)
  obtain ⟨ρ, hρ, hρR, hρr, hιρ, -⟩ := exists_isSmoothEmbedding_eqOn_ball_of_injOn isOpen_ball hι
    (r := r₁) (R := R) (by simp only [R]; linarith) (by simp only [r₁, R]; linarith) hRr
    (hιinj.mono hRr) fun x hx ↦ hιimm x (hRr hx)
  have hρR' (x : F) : ρ x ∈ closedBall (0 : F) R :=
    ball_subset_closedBall (hρR ▸ mem_range_self x)
  have hιd (x : F) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι (ρ x) :=
    (hι.contMDiffAt (isOpen_ball.mem_nhds (hRr (hρR' x)))).mdifferentiableAt (by simp)
  have h1 : closedBall (0 : F) 1 ⊆ ball 0 r₁ :=
    closedBall_subset_ball (by simp only [r₁, R]; linarith)
  have hιρι : EqOn (ι ∘ ρ) ι (ball 0 r₁) := fun x hx ↦ by rw [comp_apply, hρr hx, id]
  have himage : (ι ∘ ρ) '' closedBall 0 1 = ι '' closedBall 0 1 := (hιρι.mono h1).image_eq
  obtain ⟨J', Z, O, T, hZ, hZW, hJZ, hWO, hO, hJ', hDT, hT⟩ :=
    exists_isIntegrable_nhds_disc_of_isSmoothEmbedding J hJ hW hWU hιρ
      (fun x ↦ (hιJ _ (hRr (hρR' x))).range_mfderiv_comp (hιd x)
        (hρ.contMDiff.mdifferentiableAt (by simp))) σ
      (fun x hx ↦ hιρι (h1 hx) ▸ hσ x hx)
  refine ⟨J', Z, O, T, hZ, hZW, hJZ, by rwa [← himage], hO, fun x hx ↦ ?_, by rwa [← himage],
    hT⟩
  have hev : ι ∘ ρ =ᶠ[𝓝 x] ι :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (h1 hx)) hιρι
  have h := hJ' x hx
  rwa [hev.mfderiv_eq, hιρι (h1 hx)] at h

/-- **The integrable structure across one handle.** Let `J` be a smooth almost complex structure
on `V`, integrable on an open set `U₀`, and let `W ⊆ U₀` be closed. Let `ι : F → V` be smooth on
`ball 0 r` for some `r > 1`, injective there, with injective differential at each point of that
ball and tangent images there totally real for `J`. Then there are a smooth almost complex
structure `J'` on `V`, a compact set `Z` disjoint from `W` off which `J' = J`, and an open set
`O` containing `W` and the image under `ι` of the closed unit ball, such that `J'` is integrable
on `O` and the tangent images of `ι` at the points of the closed unit ball are totally real for
`J'`. This is [CieliebakEliashberg2012], Proposition 8.12, for one disc, relative to `W`; unlike
the proposition, it does not make `J'` `C⁰`-close to `J` nor put `Z` inside a given
neighbourhood of the disc. -/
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
  -- Any two-form compatible with `J` tames it, and the taming part of the conclusion is dropped.
  have : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨σ, hσ⟩ := J.exists_compatible
  obtain ⟨J', Z, O, -, hZ, hZW, hJZ, hWO, hO, hJ', -⟩ :=
    exists_isIntegrable_nhds_disc_of_tames J hJ hW hWU hr hι hιinj hιimm hιJ σ
      fun x _ ↦ SmoothTwoForm.tames_iff.1 hσ.tames (ι x)
  exact ⟨J', Z, O, hZ, hZW, hJZ, hWO, hO, hJ'⟩

end TauCeti.SmoothAlmostComplexStructure

end
