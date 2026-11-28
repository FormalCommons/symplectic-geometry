/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.Morse.ChartEstimates
import SymplecticGeometry.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
import SymplecticGeometry.Geometry.Manifold.Morse.LogCutoff
import SymplecticGeometry.Geometry.Manifold.Morse.RadialEstimate
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Chart
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import TauCeti.Geometry.Manifold.Morse.Lemma
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Interpolating Liouville fields near a critical point

Let `(ω, X, f)` be a Weinstein structure on `M`, `p` a point of `M`, and `X'` a smooth Liouville
field of `ω` on an open set `U ∋ p`, gradient-like for `f` near `p`. This file proves, with `ω`
and `f` fixed, that `X` can be deformed through a Weinstein homotopy `t ↦ (ω, Y t, f)` that
starts at `X`, stays equal to `X` off a compact subset of `U`, and ends equal to `X'` near `p`,
provided that `f` has a good normal form at `p`: a Morse–Bott chart (in particular a Morse chart)
or a birth–death chart. These are steps 1 and 2 of the proof of Lemma 12.9 of
[CieliebakEliashberg2012], for an isotropic submanifold that is a point.

The proof follows the book. In a chart `e` at `p`, the difference `X' - X` is the Hamiltonian
field of a function `H` with `H p = 0` and `|H| ≤ A ‖z‖ ‖Df̃‖`
(`TauCeti.IsLiouvilleVectorField.exists_abs_comp_symm_le_mul_norm_mul_norm_fderiv`). With the
logarithmic cut-off `β` of
`SymplecticGeometry.exists_contDiff_tsupport_subset_ball_mul_le_fderiv_apply_add_smul`, put
`G = (β ∘ e) H`, extended by `0`
(`OpenPartialHomeomorph.exists_contMDiff_tsupport_subset_apply_symm_eq_smul`), and
`Y t = X + t X_G`, with `X_G` the Hamiltonian field of `G`. Then:

* `Y t` is a Liouville field, since `X_G` preserves `ω`
  (`TauCeti.IsLiouvilleVectorField.add_smul_of_isHamiltonianVectorField`);
* `Y t` equals `X` off the compact set `e.symm '' B̄(0, r)`, where `G` has its support
  (`TauCeti.SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport`), so it is complete
  (`TauCeti.IsCompleteVectorField.of_eqOn_compl`);
* on the chart ball, `Y t` read in the chart satisfies the gradient-like inequality with a
  constant independent of `t`, by the choice of `β`; with `Y t = X` off the compact set, this
  makes `Y t` gradient-like (`TauCeti.IsGradientLike.of_eqOn_compl_of_mul_le_fderiv_comp_symm`);
* near `p`, where `β = 1`, `Y 1` and `X + X_H = X'` have the same reading in the chart, so they
  agree (`OpenPartialHomeomorph.eventuallyEq_of_eventually_mfderiv_apply_eq`).

The function stays `f`, so the barrier of the constant homotopy
(`SymplecticGeometry.IsWeinsteinHomotopy.refl`) serves. The logarithmic cut-off needs no
smallness of `X' - X`, so one step suffices, where the book takes several.

## Main results

All in the namespace `SymplecticGeometry`.

* `IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField`: adding `t X_G`, for
  a smooth `G` with compact support, gives a Weinstein homotopy as soon as every field is
  gradient-like for `f`.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds_of_mem_maximalAtlas`:
  the step in a chart in which `f` has a model whose derivative is radially controlled.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds_of_morseBottChart`
  and
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds_of_birthDeathChart`:
  the step at the centre of a Morse–Bott chart and of a birth–death chart.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds`: the main theorem, at a
  nondegenerate critical point of `f` (through the Morse chart of
  `TauCeti.IsManifoldNondegenerateCriticalPoint.nonempty_morseChart`) or at the centre of a
  birth–death chart.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.9
-/

public section

open Bundle Set Metric Filter TopologicalSpace TauCeti TauCeti.Manifold
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

/-- **Adding a cut-off Hamiltonian field to a Weinstein structure.** Let `(ω, X, f)` be a
Weinstein structure on `M` and `G : M → ℝ` a smooth function with compact support, with
Hamiltonian field `X_G`. If every field `X + t X_G`, `t ∈ [0, 1]`, is gradient-like for `f`,
then `t ↦ (ω, X + t X_G, f)` is a Weinstein homotopy. -/
theorem isWeinsteinHomotopy_add_smul_hamiltonianVectorField (hW : IsWeinsteinStructure ω X f)
    {G : M → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) G) (hG' : HasCompactSupport G)
    (hf : ∀ t : unitInterval, IsGradientLike f (X + (t : ℝ) • ω.hamiltonianVectorField G)) :
    IsWeinsteinHomotopy (fun _ ↦ ω) (fun t ↦ X + (t : ℝ) • ω.hamiltonianVectorField G)
      (fun _ ↦ f) := by
  have hωn := hW.isSymplectic.isNondegenerate
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X) := hW.contMDiff_field
  have hZs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% (ω.hamiltonianVectorField G)) :=
    hωn.contMDiff_hamiltonianVectorField le_rfl (hG.of_le (by simp))
  have hYs (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
      (T% (X + t • ω.hamiltonianVectorField G)) :=
    hXs.add_section hZs.const_smul_section
  refine ⟨isSmoothFamily_const ω, ?_, hW.isGeneralizedMorse.contMDiff.comp contMDiff_snd,
    fun t ↦ ⟨hW.isSymplectic, hYs t, ?_, ?_, hW.isProperMap, hW.bddBelow, hW.isGeneralizedMorse,
      hf t⟩, (IsWeinsteinHomotopy.refl hW).exists_isRegularBarrier⟩
  · exact (hXs.comp contMDiff_snd).add_sectionAlong
      ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul_totalSpace (hZs.comp contMDiff_snd))
  · exact hW.isLiouvilleVectorField.add_smul_of_isHamiltonianVectorField
      hW.isSymplectic.isClosed (hXs.mdifferentiable (by simp)) (hG.of_le (by simp))
      (hωn.isHamiltonianVectorField_hamiltonianVectorField G) (hZs.mdifferentiable (by simp)) t
  · exact hW.isCompleteVectorField.of_eqOn_compl (hXs.of_le (by simp)) ((hYs t).of_le (by simp))
      hG'.isCompact fun x hx ↦ by
        rw [Pi.add_apply, Pi.smul_apply,
          SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero]

/-- **One cut-off step of interpolating Liouville fields, in a chart.** Let `(ω, X, f)` be a
Weinstein structure on `M`, `X'` a smooth Liouville field, on an open `U ∋ p`, of the restriction
of `ω` to `U`, and `Y'` a field on `M` equal to `X'` on `U` and gradient-like for `f` near `p`.
Let `e` be a chart of the maximal atlas with `e p = 0` in which `f` agrees on the target with a
function `F : E → ℝ` with `‖DF(s z)‖ ≤ K ‖DF(z)‖` for `s ∈ [0, 1]`. Then there is a family
`Y t`, `t ∈ [0, 1]`, of fields such that `t ↦ (ω, Y t, f)` is a Weinstein homotopy, `Y 0 = X`,
every `Y t` equals `X` off one compact subset of `U`, and `Y 1` equals `Y'` (that is, `X'`)
near `p`. -/
theorem exists_isWeinsteinHomotopy_field_eq_nhds_of_mem_maximalAtlas
    (hW : IsWeinsteinStructure ω X f) {p : M} {U : Opens M} (hp : p ∈ U)
    {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    (hY'f : IsGradientLikeAt f Y' p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M) (hpe : p ∈ e.source) (hep : e p = 0)
    {F : E → ℝ} (hfF : EqOn (f ∘ e.symm) F e.target) {K : ℝ}
    (hK : ∀ z : E, ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ F (s • z)‖ ≤ K * ‖fderiv ℝ F z‖) :
    ∃ Y : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x,
      IsWeinsteinHomotopy (fun _ ↦ ω) Y (fun _ ↦ f) ∧ Y 0 = X ∧
      (∃ C : Set M, IsCompact C ∧ C ⊆ U ∧ ∀ t, EqOn (Y t) X Cᶜ) ∧
      ∀ᶠ x in 𝓝 p, Y 1 x = Y' x := by
  classical
  have := hW.isProperMap.sigmaCompactSpace
  have hωc := hW.isSymplectic.isClosed
  have hωn := hW.isSymplectic.isNondegenerate
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X) := hW.contMDiff_field
  obtain ⟨r₀, hr₀, c, hc, A, -, B, H, hH, -, hst, hsU, h⟩ :=
    hW.isLiouvilleVectorField.exists_abs_comp_symm_le_mul_norm_mul_norm_fderiv hωc hωn hXs
      (hW.isGradientLike.isGradientLikeAt p) hp hX' hX'ω hY'X' hY'f he hpe hep hfF hK
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  -- `H` read in the chart is smooth on the ball.
  have hHc : ContDiffOn ℝ (⊤ : ℕ∞) (H ∘ e.symm) (ball 0 r₀) := fun z hz ↦
    (((hH _ (hsU (mem_image_of_mem _ hz))).contMDiffAt
      (U.isOpen.mem_nhds (hsU ⟨z, hz, rfl⟩))).comp z
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (hst hz)))).contDiffAt.contDiffWithinAt
  obtain ⟨β, hβc, -, hβ1, hβs, hβY⟩ :=
    exists_contDiff_tsupport_subset_ball_mul_le_fderiv_apply_add_smul (f := f ∘ e.symm)
      (X := fun z ↦ mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z)))
      (X' := fun z ↦ mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y' (e.symm z)))
      (J := ω.inverseFlatInChart e) hc (hHc.differentiableOn (by simp)) (fun z hz ↦ (h z hz).1)
      (fun z hz ↦ (h z hz).2.1) (fun z hz ↦ (h z hz).2.2.1) (fun z hz ↦ (h z hz).2.2.2.1)
      (fun z hz ↦ (h z hz).2.2.2.2) (half_pos hr₀)
  -- The cut-off Hamiltonian `G = (β ∘ e) H`, extended by `0`, is supported in the compact `C`.
  have hCb : closedBall (0 : E) (r₀ / 2) ⊆ ball 0 r₀ := closedBall_subset_ball (by linarith)
  obtain ⟨G, hGs, hGC, hGe⟩ := e.exists_contMDiff_tsupport_subset_apply_symm_eq_smul he isOpen_ball
    hst (isCompact_closedBall 0 (r₀ / 2)) hCb hHc hβc (hβs.trans ball_subset_closedBall)
  set C : Set M := e.symm '' closedBall 0 (r₀ / 2)
  have hCc : IsCompact C :=
    (isCompact_closedBall 0 _).image_of_continuousOn (e.continuousOn_symm.mono (hCb.trans hst))
  -- The Hamiltonian field `Z` of `G`, and the family `Y t = X + t Z`, equal to `X` off `C`.
  set Z := ω.hamiltonianVectorField G
  set Y : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x := fun t ↦ X + (t : ℝ) • Z with hY
  have hYC (t : unitInterval) (x : M) (hx : x ∉ C) : Y t x = X x := by
    simp [hY, Z, SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun h' ↦
      hx (hGC h')]
  -- The family read in the chart, on the ball.
  have hYe (t : ℝ) (z : E) (hz : z ∈ ball (0 : E) r₀) :
      mvfderiv 𝓘(ℝ, E) e (e.symm z) ((X + t • Z) (e.symm z)) =
        mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z)) +
          t • ω.inverseFlatInChart e z (fderiv ℝ (β * (H ∘ e.symm)) z) := by
    rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul,
      hωn.mvfderiv_hamiltonianVectorField he₁ (hst hz) G]
    congr 3
    exact Filter.EventuallyEq.fderiv_eq
      (eventually_of_mem (e.open_target.mem_nhds (hst hz)) fun w hw ↦
        (hGe w hw).trans (smul_eq_mul _ _))
  -- Every `Y t` is gradient-like for `f`: on the chart ball by the choice of `β`, and off `C`.
  have hgl (t : unitInterval) : IsGradientLike f (Y t) :=
    hW.isGradientLike.of_eqOn_compl_of_mul_le_fderiv_comp_symm he hst (half_pos hc)
      hCc.isClosed (image_mono hCb) (fun _ _ ↦ rfl) (fun x hx ↦ hYC t x hx) fun z hz ↦ by
        rw [hYe t z hz]
        exact hβY t t.property z hz
  refine ⟨Y, hW.isWeinsteinHomotopy_add_smul_hamiltonianVectorField hGs
      (HasCompactSupport.intro hCc fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hGC h'))
      hgl, by simp [hY], ⟨C, hCc, (image_mono hCb).trans hsU, fun t x hx ↦ hYC t x hx⟩, ?_⟩
  -- Near `p`, the cut-off is `1`, so `Y 1` and `Y'` have the same reading in the chart.
  refine e.eventuallyEq_of_eventually_mfderiv_apply_eq he₁ hpe ?_
  rw [hep]
  filter_upwards [ball_mem_nhds (0 : E) hr₀, hβ1.eventually_nhds] with z hz hβz
  have hD : fderiv ℝ (β * (H ∘ e.symm)) z = fderiv ℝ (H ∘ e.symm) z :=
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [hβz] with w hw; simp [hw])
  rw [← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply, hY, hYe _ z hz,
    Set.Icc.coe_one, one_smul, hD, ← (h z hz).2.2.1, add_sub_cancel]

/-- **One cut-off step of interpolating Liouville fields, at a Morse–Bott critical point.** Let
`(ω, X, f)` be a Weinstein structure on `M` and `φ` a Morse–Bott chart of `f` at `p` (for
instance a Morse chart, through `TauCeti.MorseChart.toMorseBottChart`). Let `X'` be a smooth
Liouville field, on an open `U ∋ p`, of the restriction of `ω` to `U`, and `Y'` a field on `M`
equal to `X'` on `U` and gradient-like for `f` near `p`. Then there is a Weinstein homotopy
`t ↦ (ω, Y t, f)` with `Y 0 = X`, every `Y t` equal to `X` off one compact subset of `U`, and
`Y 1` equal to `Y'` near `p`. -/
theorem exists_isWeinsteinHomotopy_field_eq_nhds_of_morseBottChart
    (hW : IsWeinsteinStructure ω X f) {p : M} (φ : MorseBottChart E f p) {U : Opens M}
    (hp : p ∈ U) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    (hY'f : IsGradientLikeAt f Y' p) :
    ∃ Y : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x,
      IsWeinsteinHomotopy (fun _ ↦ ω) Y (fun _ ↦ f) ∧ Y 0 = X ∧
      (∃ C : Set M, IsCompact C ∧ C ⊆ U ∧ ∀ t, EqOn (Y t) X Cᶜ) ∧
      ∀ᶠ x in 𝓝 p, Y 1 x = Y' x := by
  refine hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_mem_maximalAtlas hp hX' hX'ω hY'X' hY'f
    φ.mem_maximalAtlas φ.mem_source φ.apply_self (F := φ.quadratic) (K := 1) (fun z hz ↦ ?_)
    fun z s hs ↦ by simpa using φ.norm_fderiv_quadratic_smul_le hs z
  have := φ.eqOn_quadratic (φ.toChart.map_target hz)
  rwa [Function.comp_apply, φ.toChart.right_inv hz] at this

/-- **One cut-off step of interpolating Liouville fields, at a birth–death point.** Let
`(ω, X, f)` be a Weinstein structure on `M` and `φ` a birth–death chart of `f` at `p`. Let `X'`
be a smooth Liouville field, on an open `U ∋ p`, of the restriction of `ω` to `U`, and `Y'` a
field on `M` equal to `X'` on `U` and gradient-like for `f` near `p`. Then there is a Weinstein
homotopy `t ↦ (ω, Y t, f)` with `Y 0 = X`, every `Y t` equal to `X` off one compact subset of
`U`, and `Y 1` equal to `Y'` near `p`. -/
theorem exists_isWeinsteinHomotopy_field_eq_nhds_of_birthDeathChart
    (hW : IsWeinsteinStructure ω X f) {p : M} (φ : BirthDeathChart E f p) {U : Opens M}
    (hp : p ∈ U) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    (hY'f : IsGradientLikeAt f Y' p) :
    ∃ Y : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x,
      IsWeinsteinHomotopy (fun _ ↦ ω) Y (fun _ ↦ f) ∧ Y 0 = X ∧
      (∃ C : Set M, IsCompact C ∧ C ⊆ U ∧ ∀ t, EqOn (Y t) X Cᶜ) ∧
      ∀ᶠ x in 𝓝 p, Y 1 x = Y' x := by
  obtain ⟨K, -, hK⟩ := φ.exists_norm_fderiv_normalForm_smul_le
  refine hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_mem_maximalAtlas hp hX' hX'ω hY'X' hY'f
    φ.toMorseBottChart.mem_maximalAtlas φ.toMorseBottChart.mem_source
    φ.toMorseBottChart.apply_self (fun z hz ↦ ?_) hK
  have := φ.eqOn_normalForm (φ.toMorseBottChart.toChart.map_target hz)
  rwa [Function.comp_apply, φ.toMorseBottChart.toChart.right_inv hz] at this

/-- **Interpolating Liouville fields near a critical point.** Let `(ω, X, f)` be a Weinstein
structure on `M` and `p` a nondegenerate critical point of `f` or the centre of a birth–death
chart of `f`. Let `X'` be a smooth Liouville field, on an open `U ∋ p`, of the restriction of `ω`
to `U`, and `Y'` a field on `M` equal to `X'` on `U` and gradient-like for `f` near `p`. Then
there is a Weinstein homotopy `t ↦ (ω, Y t, f)` with `Y 0 = X`, every `Y t` equal to `X` off one
compact subset of `U`, and `Y 1` equal to `Y'` (that is, `X'`) near `p`. -/
theorem exists_isWeinsteinHomotopy_field_eq_nhds (hW : IsWeinsteinStructure ω X f) {p : M}
    (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p ∨ Nonempty (BirthDeathChart E f p))
    {U : Opens M} (hp : p ∈ U) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    (hY'f : IsGradientLikeAt f Y' p) :
    ∃ Y : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x,
      IsWeinsteinHomotopy (fun _ ↦ ω) Y (fun _ ↦ f) ∧ Y 0 = X ∧
      (∃ C : Set M, IsCompact C ∧ C ⊆ U ∧ ∀ t, EqOn (Y t) X Cᶜ) ∧
      ∀ᶠ x in 𝓝 p, Y 1 x = Y' x := by
  rcases hpf with hnd | hbd
  · obtain ⟨φ⟩ := hnd.nonempty_morseChart
      (Eventually.of_forall fun y ↦ hW.isGeneralizedMorse.contMDiff y)
    exact hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_morseBottChart φ.toMorseBottChart hp
      hX' hX'ω hY'X' hY'f
  · exact hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_birthDeathChart hbd.some hp hX' hX'ω
      hY'X' hY'f

end IsWeinsteinStructure

end SymplecticGeometry

end
