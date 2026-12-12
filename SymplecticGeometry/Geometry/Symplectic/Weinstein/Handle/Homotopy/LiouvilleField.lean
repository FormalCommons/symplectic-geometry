/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Perturbation
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.Cutoff
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import SymplecticGeometry.Geometry.Manifold.Morse.ChartEstimates
import SymplecticGeometry.Geometry.Manifold.Morse.Bott.Chart.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
import SymplecticGeometry.Geometry.Manifold.Morse.LogCutoff
import SymplecticGeometry.Geometry.Manifold.Morse.RadialEstimate
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import TauCeti.Geometry.Manifold.Morse.Lemma

/-!
# Interpolating Liouville fields near a critical point and along a disc

Let `(ω, X, f)` be a Weinstein structure on `M`, `p` a point of `M`, and `X'` a smooth Liouville
field of `ω` on an open set `U ∋ p`, gradient-like for `f` near `p`. This file proves, with `ω`
and `f` fixed, that `X` can be deformed through a Weinstein homotopy `t ↦ (ω, Y t, f)` that
starts at `X`, stays equal to `X` off a compact subset of `U`, and is the segment
`(1 - t) X + t X'` near `p` at every time `t`, so that it ends equal to `X'` there,
provided that `f` has a good normal form at `p`: a Morse–Bott chart (in particular a Morse chart)
or a birth–death chart. These are steps 1 and 2 of the proof of Lemma 12.9 of
[CieliebakEliashberg2012], for an isotropic submanifold that is a point. The book's lemma for an
isotropic submanifold of positive dimension on which the fields differ is not proved here.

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
  makes `Y t` gradient-like (`IsGradientLike.of_eqOn_compl_of_mul_le_fderiv_comp_symm`);
* near `p`, where `β = 1`, `Y 1` and `X + X_H = X'` have the same reading in the chart, so they
  agree (`OpenPartialHomeomorph.eventuallyEq_of_eventually_mfderiv_apply_eq`); so `X_G = X' - X`
  there, and `Y t = (1 - t) X + t X'`.

The function stays `f`. The homotopy is assembled by
`IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField`, the case `a = 1`,
`b = 0` of `IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul`,
whose barrier is the time-independent one of
`IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl`. The logarithmic cut-off needs no
smallness of `X' - X`, so one step suffices, where the book takes several.

The file also proves the version along a disc `Δ = ι '' closedBall 0 1`, the image of the closed
unit ball under a smooth embedding `ι`, on which `X' = X`, with `X' = X` also on an open `O`
and `f` without critical points on `Δ \ O`. Here `X' - X` is the Hamiltonian field of a
function `H` defined near `Δ` that vanishes to first order along `Δ` and near `Δ ∩ O`
(`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens_of_eq_image_closedBall`).
For a cut-off `β` equal to `1` near `Δ`, the field `X + t X_{βH}` is
`(1 - t β) X + t β X' + t H X_β` near `Δ`. The last term is measured in the metric of an almost
complex structure compatible with `ω` (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`),
in which `‖X_β‖ = ‖dβ‖` (`TauCeti.SmoothTwoForm.norm_hamiltonianVectorField_of_inner_eq`),
so the cut-off of `IsCompact.exists_cutoff_of_forall_eq_zero`, with `|H| ‖dβ‖` small, makes it
small. Then `SymplecticGeometry.exists_isOpen_forall_isGradientLikeAt_one_sub_smul_add_smul_add`
keeps the fields gradient-like near `Δ`; away from the support of `β` they equal `X`, and
where `β = 1` they are `(1 - t) X + t X'`.

## Main results

All in the namespace `SymplecticGeometry`.

* `IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul`: adding
  `(a t) X_G` to the field and `(b t) h` to the function, for `G` with compact support and `h`
  vanishing off a compact set `C`, gives a Weinstein homotopy as soon as every pair is
  gradient-like and every critical point in `C` is nondegenerate or a birth–death point; every
  regular value of `f` outside a set containing the values on `C` stays regular. It is assembled
  from `IsWeinsteinStructure.of_eqOn_compl` and
  `IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl`.
* `IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField`: its case of a
  fixed function, adding `t X_G`.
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
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhdsSet_image_closedBall`: the
  version along a disc, with the field also unchanged near a given compact subset of `O`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.9, step 1 of its proof for the version along a disc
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

/-- **Changing the field by a Hamiltonian field and the function on a compact set.** Let
`(ω, X, f)` be a Weinstein structure, `G` a smooth function with compact support and Hamiltonian
field `X_G`, `h` a smooth function vanishing off a compact set `C`, and `a, b ∈ ℝ`. Suppose that,
for every `t ∈ [0, 1]`, the field `X + (a t) X_G` is gradient-like for `f + (b t) h`, whose
critical points in `C` are nondegenerate or birth–death points, and whose values on `C` lie in a
set `S` bounded above. Then `t ↦ (ω, X + (a t) X_G, f + (b t) h)` is a Weinstein homotopy, and
every regular value of `f` outside `S` is a regular value of every `f + (b t) h`. -/
theorem isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul
    (hW : IsWeinsteinStructure ω X f) {G h : M → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) G)
    (hG' : HasCompactSupport G) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) h) {C : Set M}
    (hC : IsCompact C) (hhC : ∀ x ∉ C, h x = 0) (a b : ℝ)
    (hgl : ∀ t : unitInterval, IsGradientLike (fun x ↦ f x + b * t * h x)
      (X + (a * t) • ω.hamiltonianVectorField G))
    (hcrit : ∀ t : unitInterval, ∀ x ∈ C,
      x ∈ criticalPoints 𝓘(ℝ, E) (fun x ↦ f x + b * t * h x) →
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun x ↦ f x + b * t * h x) x ∨
          Nonempty (BirthDeathChart E (fun x ↦ f x + b * t * h x) x))
    {S : Set ℝ} (hS : BddAbove S)
    (hCS : ∀ t : unitInterval, (fun x ↦ f x + b * t * h x) '' C ⊆ S) :
    IsWeinsteinHomotopy (fun _ ↦ ω) (fun t ↦ X + (a * t) • ω.hamiltonianVectorField G)
        (fun t x ↦ f x + b * t * h x) ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ S →
        ∀ t : unitInterval, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x ↦ f x + b * t * h x) c := by
  have hωn := hW.isSymplectic.isNondegenerate
  have hf := hW.isGeneralizedMorse.contMDiff
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X) := hW.contMDiff_field
  have hZs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% (ω.hamiltonianVectorField G)) :=
    hωn.contMDiff_hamiltonianVectorField le_rfl (hG.of_le (by simp))
  have hFC (u : ℝ) : EqOn (fun x ↦ f x + u * h x) f Cᶜ := fun x hx ↦ by
    simp [hhC x hx]
  have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      fun q : unitInterval × M ↦ (q.1 : ℝ) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  -- Each time slice is a Weinstein structure: the field changes only on the support of `G`,
  -- the function only on `C`.
  have hWt (t : unitInterval) : IsWeinsteinStructure ω (X + (a * t) • ω.hamiltonianVectorField G)
      (fun x ↦ f x + b * t * h x) :=
    hW.of_eqOn_compl hC hG'.isCompact (hXs.add_section hZs.const_smul_section)
      (hW.isLiouvilleVectorField.add_smul_of_isHamiltonianVectorField
        hW.isSymplectic.isClosed (hXs.mdifferentiable (by simp)) (hG.of_le (by simp))
        (hωn.isHamiltonianVectorField_hamiltonianVectorField G) (hZs.mdifferentiable (by simp)) _)
      (fun x hx ↦ by
        rw [Pi.add_apply, Pi.smul_apply,
          SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero])
      (hf.add (contMDiff_const.mul hh)) (hgl t) (hFC _) (hcrit t)
  exact hW.isWeinsteinHomotopy_of_eqOn_compl
    ((hXs.comp contMDiff_snd).add_sectionAlong
      ((contMDiff_const.mul ht).smul_totalSpace (hZs.comp contMDiff_snd)))
    ((hf.comp contMDiff_snd).add ((contMDiff_const.mul ht).mul (hh.comp contMDiff_snd)))
    hWt hC.isClosed (fun _ ↦ hFC _) hS hCS

/-- **Adding a cut-off Hamiltonian field to a Weinstein structure.** Let `(ω, X, f)` be a
Weinstein structure on `M` and `G : M → ℝ` a smooth function with compact support, with
Hamiltonian field `X_G`. If every field `X + t X_G`, `t ∈ [0, 1]`, is gradient-like for `f`,
then `t ↦ (ω, X + t X_G, f)` is a Weinstein homotopy. -/
theorem isWeinsteinHomotopy_add_smul_hamiltonianVectorField (hW : IsWeinsteinStructure ω X f)
    {G : M → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) G) (hG' : HasCompactSupport G)
    (hf : ∀ t : unitInterval, IsGradientLike f (X + (t : ℝ) • ω.hamiltonianVectorField G)) :
    IsWeinsteinHomotopy (fun _ ↦ ω) (fun t ↦ X + (t : ℝ) • ω.hamiltonianVectorField G)
      (fun _ ↦ f) := by
  simpa using (hW.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul hG hG'
    (contMDiff_const (c := (0 : ℝ))) isCompact_empty (fun _ _ ↦ rfl) 1 0 (by simpa using hf)
    (by simp) bddAbove_empty (by simp)).1

/-- **One cut-off step of interpolating Liouville fields, in a chart.** Let `(ω, X, f)` be a
Weinstein structure on `M`, `X'` a smooth Liouville field, on an open `U ∋ p`, of the restriction
of `ω` to `U`, and `Y'` a field on `M` equal to `X'` on `U` and gradient-like for `f` near `p`.
Let `e` be a chart of the maximal atlas with `e p = 0` in which `f` agrees on the target with a
function `F : E → ℝ` with `‖DF(s z)‖ ≤ K ‖DF(z)‖` for `s ∈ [0, 1]`. Then there is a family
`Y t`, `t ∈ [0, 1]`, of fields such that `t ↦ (ω, Y t, f)` is a Weinstein homotopy, `Y 0 = X`,
every `Y t` equals `X` off one compact subset of `U`, and near `p` every `Y t` is
`(1 - t) X + t Y'` (so `Y 1` equals `Y'`, that is, `X'`, there). -/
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
      ∀ᶠ x in 𝓝 p, ∀ t : unitInterval, Y t x = (1 - (t : ℝ)) • X x + (t : ℝ) • Y' x := by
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
  -- Near `p`, the cut-off is `1`, so `Y 1` and `Y'` have the same reading in the chart.
  have hY1 : ∀ᶠ x in 𝓝 p, Y 1 x = Y' x := by
    refine e.eventuallyEq_of_eventually_mfderiv_apply_eq he₁ hpe ?_
    rw [hep]
    filter_upwards [ball_mem_nhds (0 : E) hr₀, hβ1.eventually_nhds] with z hz hβz
    have hD : fderiv ℝ (β * (H ∘ e.symm)) z = fderiv ℝ (H ∘ e.symm) z :=
      Filter.EventuallyEq.fderiv_eq (by filter_upwards [hβz] with w hw; simp [hw])
    rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, hY, hYe _ z hz,
      Set.Icc.coe_one, one_smul, hD, ← (h z hz).2.2.1, add_sub_cancel]
  refine ⟨Y, hW.isWeinsteinHomotopy_add_smul_hamiltonianVectorField hGs
      (hCc.of_isClosed_subset (isClosed_tsupport G) hGC) hgl,
      by simp [hY], ⟨C, hCc, (image_mono hCb).trans hsU, fun t x hx ↦ hYC t x hx⟩, ?_⟩
  -- So `Z = Y' - X` near `p`, and `Y t = X + t Z` is the segment there.
  filter_upwards [hY1] with x hx t
  have hZx : Z x = Y' x - X x := by
    rw [← hx]
    simp [hY]
  simp only [hY, Pi.add_apply, Pi.smul_apply, hZx]
  module

/-- **One cut-off step of interpolating Liouville fields, at a Morse–Bott critical point.** Let
`(ω, X, f)` be a Weinstein structure on `M` and `φ` a Morse–Bott chart of `f` at `p` (for
instance a Morse chart, through `TauCeti.MorseChart.toMorseBottChart`). Let `X'` be a smooth
Liouville field, on an open `U ∋ p`, of the restriction of `ω` to `U`, and `Y'` a field on `M`
equal to `X'` on `U` and gradient-like for `f` near `p`. Then there is a Weinstein homotopy
`t ↦ (ω, Y t, f)` with `Y 0 = X`, every `Y t` equal to `X` off one compact subset of `U`, and
equal to `(1 - t) X + t Y'` near `p`. -/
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
      ∀ᶠ x in 𝓝 p, ∀ t : unitInterval, Y t x = (1 - (t : ℝ)) • X x + (t : ℝ) • Y' x := by
  refine hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_mem_maximalAtlas hp hX' hX'ω hY'X' hY'f
    φ.mem_maximalAtlas φ.mem_source φ.apply_self (F := φ.quadratic) (K := 1)
    (fun z hz ↦ φ.eqOn_comp_symm_quadratic hz)
    fun z s hs ↦ by simpa using φ.norm_fderiv_quadratic_smul_le hs z

/-- **One cut-off step of interpolating Liouville fields, at a birth–death point.** Let
`(ω, X, f)` be a Weinstein structure on `M` and `φ` a birth–death chart of `f` at `p`. Let `X'`
be a smooth Liouville field, on an open `U ∋ p`, of the restriction of `ω` to `U`, and `Y'` a
field on `M` equal to `X'` on `U` and gradient-like for `f` near `p`. Then there is a Weinstein
homotopy `t ↦ (ω, Y t, f)` with `Y 0 = X`, every `Y t` equal to `X` off one compact subset of
`U`, and equal to `(1 - t) X + t Y'` near `p`. -/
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
      ∀ᶠ x in 𝓝 p, ∀ t : unitInterval, Y t x = (1 - (t : ℝ)) • X x + (t : ℝ) • Y' x := by
  obtain ⟨K, -, hK⟩ := φ.exists_norm_fderiv_normalForm_smul_le
  refine hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_mem_maximalAtlas hp hX' hX'ω hY'X' hY'f
    φ.toMorseBottChart.mem_maximalAtlas φ.toMorseBottChart.mem_source
    φ.toMorseBottChart.apply_self (fun z hz ↦ φ.eqOn_comp_symm_normalForm hz) hK

/-- **Interpolating Liouville fields near a critical point.** Let `(ω, X, f)` be a Weinstein
structure on `M` and `p` a nondegenerate critical point of `f` or the centre of a birth–death
chart of `f`. Let `X'` be a smooth Liouville field, on an open `U ∋ p`, of the restriction of `ω`
to `U`, and `Y'` a field on `M` equal to `X'` on `U` and gradient-like for `f` near `p`. Then
there is a Weinstein homotopy `t ↦ (ω, Y t, f)` with `Y 0 = X`, every `Y t` equal to `X` off one
compact subset of `U`, and equal to `(1 - t) X + t Y'` near `p` (so `Y 1` equals `Y'`, that is,
`X'`, there). -/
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
      ∀ᶠ x in 𝓝 p, ∀ t : unitInterval, Y t x = (1 - (t : ℝ)) • X x + (t : ℝ) • Y' x := by
  rcases hpf with hnd | hbd
  · obtain ⟨φ⟩ := hnd.nonempty_morseChart
      (Eventually.of_forall fun y ↦ hW.isGeneralizedMorse.contMDiff y)
    exact hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_morseBottChart φ.toMorseBottChart hp
      hX' hX'ω hY'X' hY'f
  · exact hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_birthDeathChart hbd.some hp hX' hX'ω
      hY'X' hY'f

/-- **Interpolating Liouville fields along a disc.** Let `(ω, X, f)` be a Weinstein structure on
`M`, `U` an open set, and `X'` a smooth Liouville field, on `U`, of the restriction of `ω` to `U`;
let `Y'` be a field on `M` equal to `X'` on `U`. Let `ι : F → M` be a smooth embedding of a
finite-dimensional real normed space whose disc `Δ = ι '' closedBall 0 1` lies in `U`, and `O` an
open set, such that `Y' = X` at the points of `Δ` and of `U ∩ O`, `Y'` is gradient-like for `f`
near each point of `Δ`, and `f` has no critical point in `Δ \ O`. Then for every compact `L ⊆ O`
there is a family `Y t`, `t ∈ [0, 1]`, of fields such that `t ↦ (ω, Y t, f)` is a Weinstein
homotopy, `Y 0 = X`, every `Y t` equals `X` off one compact subset of `U` and on one open set
containing `L`, and near `Δ` every `Y t` is `(1 - t) X + t Y'` (so `Y 1` equals `Y'`, that is,
`X'`, there). -/
theorem exists_isWeinsteinHomotopy_field_eq_nhdsSet_image_closedBall
    (hW : IsWeinsteinStructure ω X f) {U : Opens M} {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι)
    (hΔ : ι '' closedBall 0 1 ⊆ U) (hY'Δ : ∀ x ∈ ι '' closedBall 0 1, Y' x = X x)
    {O : Set M} (hO : IsOpen O) (hY'O : ∀ x ∈ (U : Set M) ∩ O, Y' x = X x)
    (hY'f : ∀ x ∈ ι '' closedBall 0 1, IsGradientLikeAt f Y' x)
    (hcrit : ∀ x ∈ ι '' closedBall 0 1 \ O, x ∉ criticalPoints 𝓘(ℝ, E) f)
    {L : Set M} (hL : IsCompact L) (hLO : L ⊆ O) :
    ∃ Y : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x,
      IsWeinsteinHomotopy (fun _ ↦ ω) Y (fun _ ↦ f) ∧ Y 0 = X ∧
      (∃ C : Set M, IsCompact C ∧ C ⊆ U ∧ ∀ t, EqOn (Y t) X Cᶜ) ∧
      (∃ O' : Set M, IsOpen O' ∧ L ⊆ O' ∧ ∀ t, EqOn (Y t) X O') ∧
      ∀ᶠ x in 𝓝ˢ (ι '' closedBall 0 1), ∀ t : unitInterval,
        Y t x = (1 - (t : ℝ)) • X x + (t : ℝ) • Y' x := by
  classical
  have := hW.isProperMap.sigmaCompactSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hωn := hW.isSymplectic.isNondegenerate
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X) := hW.contMDiff_field
  set Δ := ι '' closedBall (0 : F) 1
  have hΔc : IsCompact Δ := (isCompact_closedBall 0 1).image hι.isEmbedding.continuous
  -- Near `Δ`, `X' - X` is the Hamiltonian field of `H`, with `H` and `dH` zero along `Δ`.
  obtain ⟨V, hVU, hΔV, H, hHs, hH0, ⟨O₁, hO₁, hΔO₁, hHO₁⟩, hdH⟩ :=
    hW.isLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens_of_eq_image_closedBall
      hW.isSymplectic.isClosed hXs hX' hX'ω hι hΔ
      (fun x hx ↦ (hY'X' x (hΔ hx)).symm.trans (hY'Δ x hx)) hO
      (fun x hx hxO ↦ (hY'X' x hx).symm.trans (hY'O x ⟨hx, hxO⟩))
  have hHa (x : M) (hx : x ∈ V) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) H x :=
    (hHs x hx).contMDiffAt (V.isOpen.mem_nhds hx)
  have hXH (x : M) (hx : x ∈ V) : ω.hamiltonianVectorField H x = Y' x - X x := by
    refine (SmoothTwoForm.hamiltonianVectorField_eq_iff_of_isInvertible_flat
      (hωn.isInvertible_flat x)).2 fun w ↦ ?_
    rw [SmoothBundleForm.eval₂_sub_left, hY'X' x (hVU hx), hdH x hx w]
  -- The metric of a compatible almost complex structure, for which `‖X_φ‖ = ‖dφ‖`.
  obtain ⟨J, hJ⟩ := hωn.exists_compatible
  let := hJ.riemannianBundle
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne
    (I := 𝓘(ℝ, E)) (M := M)
  -- Along `Δ`, small perturbations of convex combinations of `X` and `Y'` stay gradient-like.
  obtain ⟨V₃, hV₃, hΔV₃, ε, hε, hgl⟩ :=
    exists_isOpen_forall_isGradientLikeAt_one_sub_smul_add_smul_add hΔc hO₁ hJ.metric
      (fun x _ ↦ hW.isGradientLike.isGradientLikeAt x) hY'f
      (fun x _ ↦ (hW.isGeneralizedMorse.contMDiff x).of_le (by simp))
      (fun x hx ↦ hcrit x ⟨hx.1, fun hxO ↦ hx.2 (hΔO₁ ⟨hx.1, hxO⟩)⟩)
  -- A cut-off `β`, equal to `1` near `Δ`, with `|H| ‖dβ‖ ≤ ε`.
  have hΔW : Δ ⊆ V ∩ V₃ ∩ (O₁ ∪ Lᶜ) := fun x hx ↦ by
    refine ⟨⟨hΔV hx, hΔV₃ hx⟩, ?_⟩
    by_cases hxL : x ∈ L
    exacts [Or.inl (hΔO₁ ⟨hx, hLO hxL⟩), Or.inr hxL]
  obtain ⟨β, hβs, hβI, hβ1, hβc, hβW, hβH⟩ :=
    hΔc.exists_cutoff_of_forall_eq_zero V.isOpen hΔV (hHs.of_le (by simp))
      (fun x hx ↦ (hH0 x hx).1) hε
      ((V.isOpen.inter hV₃).inter (hO₁.union hL.isClosed.isOpen_compl)) hΔW
  have hβV {x : M} (hx : x ∈ tsupport β) : x ∈ V := (hβW hx).1.1
  have hβa (x : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) β x := (hβs x).mdifferentiableAt (by simp)
  have hGs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (β * H) := contMDiff_of_tsupport fun x hx ↦
    (hβs x).mul (hHa x (hβV (tsupport_mul_subset_left hx)))
  -- The Hamiltonian field `Z` of `β H`: zero off the support of `β`, and
  -- `β (Y' - X) + H X_β` on `V`.
  set Z := ω.hamiltonianVectorField (β * H) with hZ
  have hZoff (x : M) (hx : x ∉ tsupport β) : Z x = 0 :=
    SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun h ↦
      hx (tsupport_mul_subset_left h)
  have hYoff (t : ℝ) (x : M) (hx : x ∉ tsupport β) : (X + t • Z) x = X x := by
    simp [hZoff x hx]
  have hZV (x : M) (hx : x ∈ V) :
      Z x = β x • (Y' x - X x) + H x • ω.hamiltonianVectorField β x := by
    rw [hZ, SmoothTwoForm.hamiltonianVectorField_mul (hβa x)
      ((hHa x hx).mdifferentiableAt (by simp)), hXH x hx]
  have hbound (x : M) : ‖H x • ω.hamiltonianVectorField β x‖ ≤ ε := by
    rw [norm_smul, SmoothTwoForm.norm_hamiltonianVectorField_of_inner_eq hJ.inner_eq_eval₂,
      Real.norm_eq_abs]
    rcases eq_or_ne (H x) 0 with h0 | h0
    · simp [h0, hε.le]
    have hpos : 0 < |H x| := abs_pos.2 h0
    rw [mul_comm, ← le_div_iff₀ hpos]
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hε.le hpos.le) fun v ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm,
      ← norm_mfderiv_apply_eq_norm_mvfderiv_apply]
    exact hβH x v
  -- Every `X + t Z` is gradient-like for `f`.
  have hYgl (t : unitInterval) : IsGradientLike f (X + (t : ℝ) • Z) := by
    refine isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_
    by_cases hx : x ∈ V₃
    · -- Near `Δ`, `X + t Z = (1 - t β) X + t β Y' + t H X_β`.
      have hP (y : M) : (t : ℝ) • (Z y - β y • (Y' y - X y)) =
          if y ∈ V then (t : ℝ) • (H y • ω.hamiltonianVectorField β y) else 0 := by
        split_ifs with hy
        · rw [hZV y hy, add_sub_cancel_left]
        · have hy' : y ∉ tsupport β := fun h ↦ hy (hβV h)
          rw [hZoff y hy', image_eq_zero_of_notMem_tsupport hy', zero_smul, sub_zero, smul_zero]
      have := hgl (fun y ↦ (t : ℝ) * β y)
        (fun y _ ↦ ⟨mul_nonneg (unitInterval.nonneg t) (hβI y).1,
          (mul_le_of_le_one_left (hβI y).1 (unitInterval.le_one t)).trans (hβI y).2⟩)
        (fun y ↦ (t : ℝ) • (Z y - β y • (Y' y - X y)))
        (fun y _ ↦ by
          rw [hP]
          split_ifs
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg t)]
            exact (mul_le_of_le_one_left (norm_nonneg _) (unitInterval.le_one t)).trans (hbound y)
          · simp [hε.le])
        (fun y hy ↦ by
          rw [hP]
          split_ifs
          · rw [hHO₁ y hy.2, zero_smul, smul_zero]
          · rfl) x hx
      convert this using 2 with y
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    · refine (hW.isGradientLike.isGradientLikeAt x).congr_field ?_
      have hx' : x ∉ tsupport β := fun h ↦ hx (hβW h).1.2
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hx'] with y hy
      exact hYoff t y hy
  refine ⟨fun t ↦ X + (t : ℝ) • Z,
    hW.isWeinsteinHomotopy_add_smul_hamiltonianVectorField hGs hβc.mul_right hYgl, by simp,
    ⟨tsupport β, hβc, fun x hx ↦ hVU (hβV hx), fun t ↦ hYoff t⟩,
    ⟨(tsupport β)ᶜ ∪ (V ∩ O ∩ O₁),
      (isClosed_tsupport β).isOpen_compl.union ((V.isOpen.inter hO).inter hO₁),
      fun x hxL ↦ ?_, fun t x hx ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ tsupport β
    · exact Or.inr ⟨⟨hβV hx, hLO hxL⟩, (hβW hx).2.resolve_right (· hxL)⟩
    · exact Or.inl hx
  · rcases hx with hx | ⟨⟨hxV, hxO⟩, hxO₁⟩
    · exact hYoff t x hx
    · beta_reduce
      rw [Pi.add_apply, Pi.smul_apply, hZV x hxV, hY'O x ⟨hVU hxV, hxO⟩, hHO₁ x hxO₁, sub_self,
        smul_zero, zero_smul, add_zero, smul_zero, add_zero]
  · -- Near `Δ`, `β = 1`, so `Z = Y' - X` there, and `X + t Z` is the segment.
    filter_upwards [hβ1.eventually_nhdsSet, V.isOpen.mem_nhdsSet.2 hΔV] with x hx hxV t
    have hXβ : ω.hamiltonianVectorField β x = 0 :=
      SmoothTwoForm.hamiltonianVectorField_eq_zero_of_eventuallyEq hx
    rw [Pi.add_apply, Pi.smul_apply, hZV x hxV, hXβ, hx.self_of_nhds, smul_zero, add_zero,
      one_smul]
    module

end IsWeinsteinStructure

end SymplecticGeometry

end
