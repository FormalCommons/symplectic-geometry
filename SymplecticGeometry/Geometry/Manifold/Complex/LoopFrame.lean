/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Convex.Contractible
import SymplecticGeometry.Analysis.Normed.Ring.ContDiffCurve
import SymplecticGeometry.Geometry.Manifold.Complex.FamilyFrame
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.Algebra.Order.Floor

/-!
# Smooth periodic complex frames along a loop

Let `M` be a smooth manifold with a model `I` on a finite-dimensional real space `E`, possibly with
boundary or corners, `γ : ℝ → M` a smooth loop of period one, and `J t` real-linear maps of
`T_(γ t) M` with `J t ∘ J t = -1`, smooth in tangent coordinates and of period one in `t`. For a
finite-dimensional complex space `F` with `dim_ℝ E = 2 dim_ℂ F`, there is a family
`ψ t : F → T_(γ t) M` of real-linear isomorphisms, of period one, smooth into the tangent bundle
on each vector, with `ψ t (i v) = J t (ψ t v)`
(`SymplecticGeometry.exists_contMDiff_periodic_complexFrame`). The same holds when
`t ↦ (γ t, J t)` is smooth into the bundle of endomorphisms of `TM`, which is the same as
smoothness of `γ` and of `J` in tangent coordinates
(`SymplecticGeometry.exists_contMDiff_periodic_complexFrame_of_contMDiff_hom`).

The proof starts from a smooth complex frame `ψ₀` along `γ` on all of `ℝ`
(`SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_complexFrame`). Its shift
`t ↦ ψ₀ (t - 1)` is another one, since `γ` and `J` have period one, so the two differ by a smooth
family `h t = ψ₀(t)⁻¹ ∘ ψ₀(t - 1)` of complex automorphisms of `F`
(`Bundle.contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt`). The units of `F →L[ℂ] F`
are path connected (Tau Ceti's `TauCeti.instPathConnectedSpaceUnitsContinuousLinearMap`),
so `h`, read as a family of complex-linear maps through Tau Ceti's
`ContinuousLinearMap.complexLinearPartL`, is reached from the identity: there is a smooth family
`c t` of complex automorphisms with `c t = 1` for `t ≤ 1/3` and `c t = h t` for `t ≥ 2/3`
(`Units.exists_contDiff_eq_one_eq`). The composite `ψ₁ t = ψ₀ t ∘ c t` is then a smooth complex
frame equal to `ψ₀` for `t ≤ 1/3` and to its shift for `t ≥ 2/3`,
so that `ψ₁ (s + 1) = ψ₁ s` near `s = 0`. Its periodic extension `t ↦ ψ₁ (fract t)` is then the
frame sought: near every point it agrees with an integer translate of `ψ₁` (Tau Ceti's
`TauCeti.apply_fract_snd_eventuallyEq`), as in the proof of Tau Ceti's
`TauCeti.SymplecticForm.exists_contDiff_frame_comp_add_one`, which periodizes a path of linear
maps in the same way.

This is the smooth counterpart of the closing up of continuous unitary frames along loops in
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_seam`, which
also corrects a frame along a path by a path of complex automorphisms from the identity to the
defect at the seam.

## Main results

* `SymplecticGeometry.exists_contMDiff_periodic_complexFrame`: a smooth periodic family of complex
  structures along a smooth loop has a smooth periodic complex frame.
* `SymplecticGeometry.exists_contMDiff_periodic_complexFrame_of_contMDiff_hom`: the same, for a
  family of complex structures given as a smooth loop in the endomorphism bundle of `TM`.
-/

public section

noncomputable section

open Manifold Set Filter Bundle Module
open scoped ContDiff Topology

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A smooth family `h t` of invertible real-linear maps of `F` commuting with `i` is reached from
the identity: there is a smooth family `c t` of such maps with `c t = 1` for `t ≤ 1/3` and
`c t = h t` for `t ≥ 2/3`. This is `Units.exists_contDiff_eq_one_eq` in `F →L[ℂ] F`, applied to
the complex-linear maps `h t`, lifted smoothly by Tau Ceti's
`ContinuousLinearMap.complexLinearPartL`. -/
private theorem exists_contDiff_eq_id_eq {h : ℝ → F →L[ℝ] F} (hh : ContDiff ℝ ∞ h)
    (hhL : ∀ t, (h t).IsInvertible) (hhI : ∀ t v, h t (Complex.I • v) = Complex.I • h t v) :
    ∃ c : ℝ → F →L[ℝ] F, ContDiff ℝ ∞ c ∧ (∀ t, (c t).IsInvertible) ∧
      (∀ t v, c t (Complex.I • v) = Complex.I • c t v) ∧
      (∀ t ≤ 1 / 3, c t = ContinuousLinearMap.id ℝ F) ∧ ∀ t, 2 / 3 ≤ t → c t = h t := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- The maps `h t` as complex-linear maps.
  have hCe (t : ℝ) : (h t).complexLinearPart = (h t).complexOfMapISmul (hhI t) := by
    rw [← complexLinearPart_restrictScalars ((h t).complexOfMapISmul (hhI t)),
      restrictScalars_complexOfMapISmul]
  have hCh (t : ℝ) : ((h t).complexLinearPart).restrictScalars ℝ = h t := by
    rw [hCe, restrictScalars_complexOfMapISmul]
  have hCU (t : ℝ) : IsUnit (h t).complexLinearPart := by
    obtain ⟨e, he⟩ := hhL t
    have heI (v : F) : e (Complex.I • v) = Complex.I • e v := by
      simpa only [← he, ContinuousLinearEquiv.coe_coe] using hhI t v
    refine ⟨(ContinuousLinearEquiv.unitsEquiv ℂ F).symm (e.complexOfMapISmul heI), ?_⟩
    ext v
    rw [hCe, coe_complexOfMapISmul, ← he, ← ContinuousLinearEquiv.unitsEquiv_apply,
      MulEquiv.apply_symm_apply, ContinuousLinearEquiv.complexOfMapISmul_apply,
      ContinuousLinearEquiv.coe_coe]
  obtain ⟨c, hc, hcU, hc₀, hc₁⟩ := Units.exists_contDiff_eq_one_eq (n := ⊤)
    (h := fun t ↦ complexLinearPartL (h t)) (complexLinearPartL.contDiff.comp hh :)
    (by simpa only [complexLinearPartL_apply] using hCU)
  refine ⟨fun t ↦ (c t).restrictScalars ℝ, (restrictScalarsL ℂ F F ℝ ℝ).contDiff.comp hc,
    fun t ↦ ?_, fun t v ↦ by simp, fun t ht ↦ by ext v; simp [hc₀ t ht], fun t ht ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hcU t
    refine IsInvertible.restrictScalars ⟨ContinuousLinearEquiv.unitsEquiv ℂ F u, ?_⟩
    ext v
    simp [← hu, ContinuousLinearEquiv.unitsEquiv_apply]
  · simp only [hc₁ t ht, complexLinearPartL_apply, hCh]

variable (F) in
/-- Along a smooth loop `γ` of period one with a smooth periodic family `J` of complex structures,
there is a smooth complex frame `ψ₁` on all of `ℝ` that agrees with its shift by one near `0`:
`ψ₁ (s + 1) = ψ₁ s` for `|s| ≤ 1/3`. -/
private theorem exists_complexFrame_add_one_eq (hdim : finrank ℝ E = 2 * finrank ℂ F)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    {J : ℝ → E →L[ℝ] E}
    (hJ : ∀ t₀, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I γ γ J t₀) t₀)
    (hJp : Function.Periodic J 1) (hJJ : ∀ t v, J t (J t v) = -v) :
    ∃ ψ₁ : ℝ → F →L[ℝ] E,
      (∀ t₀, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, F) I (fun _ ↦ (0 : F)) γ ψ₁ t₀) t₀) ∧
      (∀ t, (ψ₁ t).IsInvertible) ∧ (∀ t v, ψ₁ t (Complex.I • v) = J t (ψ₁ t v)) ∧
      ∀ s, -(1 / 3) ≤ s → s ≤ 1 / 3 → ψ₁ (s + 1) = ψ₁ s := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  -- A smooth complex frame `ψ₀` along `γ`, and its shift `ψ₂`.
  obtain ⟨ψ₀', hψ₀', hψ₀I, hψ₀L⟩ := exists_contMDiffAt_inTangentCoordinates_complexFrame
    (IX := 𝓘(ℝ)) (G := F) hdim hγ hJ hJJ
  let ψ₀ : ℝ → F →L[ℝ] E := fun t ↦ ψ₀' t
  let ψ₂ : ℝ → F →L[ℝ] E := fun t ↦ ψ₀ (t - 1)
  have hψ₀ (t₀ : ℝ) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, F) I (fun _ ↦ (0 : F)) γ ψ₀ t₀) t₀ :=
    hψ₀' _ t₀
  have hγ1 (t : ℝ) : γ (t - 1) = γ t := hγp.sub_eq t
  have hψ₂ (t₀ : ℝ) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, F) I (fun _ ↦ (0 : F)) γ ψ₂ t₀) t₀ := by
    have hsub : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t - 1) t₀ :=
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    refine ((hψ₀ (t₀ - 1)).comp t₀ hsub).congr_of_eventuallyEq ?_
    have hO : γ ⁻¹' (chartAt H (γ t₀)).source ∈ 𝓝 t₀ :=
      hγ.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H (γ t₀)).open_source.mem_nhds (mem_chart_source H (γ t₀)))
    filter_upwards [hO] with t ht
    have ht' : γ (t - 1) ∈ (chartAt H (γ (t₀ - 1))).source := by rwa [hγ1, hγ1]
    refine (inTangentCoordinates_eq_tangentCoordChange_comp I (f := fun _ ↦ (0 : F))
      ψ₂ ht).trans (Eq.trans ?_ (inTangentCoordinates_eq_tangentCoordChange_comp I
        (f := fun _ ↦ (0 : F)) ψ₀ ht').symm)
    simp only [hγ1, ψ₂]
  -- `ψ₀` and `ψ₂` are complex frames for `J`.
  have hψ₀I' (t : ℝ) (v : F) : ψ₀ t (Complex.I • v) = J t (ψ₀ t v) := hψ₀I t v
  have hψ₂I (t : ℝ) (v : F) : ψ₂ t (Complex.I • v) = J t (ψ₂ t v) := by
    simp only [ψ₂, hψ₀I', hJp.sub_eq t]
  have hψ₀L' (t : ℝ) : (ψ₀ t).IsInvertible := hψ₀L t
  have hψ₂L (t : ℝ) : (ψ₂ t).IsInvertible := hψ₀L (t - 1)
  -- The transition `h t = ψ₀(t)⁻¹ ∘ ψ₂(t)`, a smooth family of complex automorphisms of `F`.
  let h : ℝ → F →L[ℝ] F := fun t ↦ (ψ₀ t).inverse ∘L ψ₂ t
  have hv {ψ : ℝ → F →L[ℝ] E} (hψ : ∀ t₀, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, F) I (fun _ ↦ (0 : F)) γ ψ t₀) t₀) (w : F) :
      ContMDiff 𝓘(ℝ) I.tangent ∞ fun t ↦ (⟨γ t, ψ t w⟩ : TangentBundle I M) :=
    (contMDiff_of_contMDiffAt_inTangentCoordinates I hγ hψ).comp
      (contMDiff_id.prodMk contMDiff_const)
  let A (t : ℝ) : F ≃L[ℝ] TangentSpace I (γ t) := (hψ₀L' t).choose
  have hA (t : ℝ) : (A t : F →L[ℝ] TangentSpace I (γ t)) = ψ₀ t := (hψ₀L' t).choose_spec
  have hh : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.2 fun t₀ ↦
    (Bundle.contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt (f := γ) (A := A)
      (ψ := ψ₂) (fun v ↦ by
        have := hv hψ₀ v t₀
        simp only [← hA] at this
        exact this)
      (fun w ↦ hv hψ₂ w t₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        simp only [h, ← hA]
        exact congrArg (· ∘L ψ₂ t) (ContinuousLinearMap.inverse_equiv (A t)))
  have hψ₀h (t : ℝ) : ψ₀ t ∘L h t = ψ₂ t := by
    simp only [h, ← ContinuousLinearMap.comp_assoc, (hψ₀L' t).self_comp_inverse,
      ContinuousLinearMap.id_comp]
  have hhI (t : ℝ) (v : F) : h t (Complex.I • v) = Complex.I • h t v := by
    have key (w : F) : ψ₀ t (h t w) = ψ₂ t w := by
      rw [← ContinuousLinearMap.comp_apply, hψ₀h]
    refine (hψ₀L' t).injective ?_
    rw [key, hψ₂I, hψ₀I', key]
  have hhL (t : ℝ) : (h t).IsInvertible := (hψ₀L' t).inverse.comp (hψ₂L t)
  -- The frame `ψ₁ t = ψ₀ t ∘ c t`, equal to `ψ₀` for `t ≤ 1/3` and to `ψ₂` for `t ≥ 2/3`.
  obtain ⟨c, hc, hcL, hcI, hc₀, hc₁⟩ := exists_contDiff_eq_id_eq hh hhL hhI
  refine ⟨fun t ↦ ψ₀ t ∘L c t, fun t₀ ↦ ContMDiffAt.inTangentCoordinates_clm_comp I
    (hψ₀ t₀) hc.contMDiff.contMDiffAt, fun t ↦ (hψ₀L' t).comp (hcL t),
    fun t v ↦ by simp only [ContinuousLinearMap.comp_apply, hcI, hψ₀I'], fun s hs₀ hs₁ ↦ ?_⟩
  simp only [hc₀ s hs₁, hc₁ (s + 1) (by linarith), hψ₀h, ContinuousLinearMap.comp_id, ψ₂,
    add_sub_cancel_right]

/-- **Smooth periodic complex frames along a loop.** Let `M` be a smooth manifold with a model `I`
on a finite-dimensional real space `E`, `γ : ℝ → M` a smooth map of period one, and `J t`
real-linear maps of `T_(γ t) M` with `J t ∘ J t = -1`, smooth in tangent coordinates and of period
one in `t`. For a finite-dimensional complex space `F` with `dim_ℝ E = 2 dim_ℂ F`, there are
invertible real-linear maps `ψ t : F → T_(γ t) M`, of period one in `t`, smooth into the tangent
bundle on each vector, with `ψ t (i v) = J t (ψ t v)`. -/
theorem exists_contMDiff_periodic_complexFrame (hdim : finrank ℝ E = 2 * finrank ℂ F)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    {J : ℝ → E →L[ℝ] E}
    (hJ : ∀ t₀, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I γ γ J t₀) t₀)
    (hJp : Function.Periodic J 1) (hJJ : ∀ t, (J t).comp (J t) = -ContinuousLinearMap.id ℝ E) :
    ∃ ψ : ℝ → F →L[ℝ] E, (∀ t, (ψ t).IsInvertible) ∧ Function.Periodic ψ 1 ∧
      (∀ v, ContMDiff 𝓘(ℝ) I.tangent ∞
        fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M)) ∧
      ∀ t v, ψ t (Complex.I • v) = J t (ψ t v) := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ψ₁, hψ₁, hψ₁L, hψ₁I, hψ₁_add⟩ :=
    exists_complexFrame_add_one_eq F hdim hγ hγp hJ hJp fun t v ↦ by
      simpa using ContinuousLinearMap.ext_iff.1 (hJJ t) v
  -- The periodic extension of `ψ₁`.
  refine ⟨fun t ↦ ψ₁ (Int.fract t), fun t ↦ hψ₁L _, fun t ↦ by simp [Int.fract_add_one],
    fun v ↦ ?_, fun t v ↦ ?_⟩
  · have hψ₁v : ContMDiff 𝓘(ℝ) I.tangent ∞
        fun t ↦ (⟨γ t, ψ₁ t v⟩ : TangentBundle I M) :=
      (contMDiff_of_contMDiffAt_inTangentCoordinates I hγ hψ₁).comp
        (contMDiff_id.prodMk contMDiff_const)
    intro t₀
    have hsub : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t - ⌊t₀⌋) t₀ :=
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    refine ((hψ₁v (t₀ - ⌊t₀⌋)).comp t₀ hsub).congr_of_eventuallyEq ?_
    -- Near `t₀`, `ψ₁ ∘ fract` is the translate of `ψ₁` by `⌊t₀⌋`, since `ψ₁ (s + 1) = ψ₁ s`
    -- near `s = 0`.
    have hloc := (TauCeti.apply_fract_snd_eventuallyEq (X := Unit) (G := fun w ↦ ψ₁ w.2)
      (ε := 1 / 3) (by norm_num) (fun _ s hs₀ hs₁ ↦ hψ₁_add s (by linarith) (by linarith))
      ((), t₀)).comp_tendsto
        ((continuous_const.prodMk continuous_id).tendsto t₀ : Tendsto (fun t : ℝ ↦ ((), t))
          (𝓝 t₀) (𝓝 ((), t₀)))
    filter_upwards [hloc] with t ht
    have hγm : γ (t - ⌊t₀⌋) = γ t := by simpa using hγp.sub_int_mul_eq (x := t) ⌊t₀⌋
    simp only [Function.comp_apply, id_eq] at ht ⊢
    rw [hγm, ht]
  · simp only [hψ₁I, hJp.apply_fract t]

/-- **Smooth periodic complex frames along a loop**, for structures smooth in the endomorphism
bundle. Let `M` be a smooth manifold with a model `I` on a finite-dimensional real space `E`,
`γ : ℝ → M` a map of period one, and `J t` real-linear maps of `T_(γ t) M` with
`J t ∘ J t = -1`, of period one in `t`, such that `t ↦ (γ t, J t)` is smooth into the bundle of
endomorphisms of `TM` (so that `γ` is smooth). For a finite-dimensional complex space `F` with
`dim_ℝ E = 2 dim_ℂ F`, there are invertible real-linear maps `ψ t : F → T_(γ t) M`, of period
one in `t`, smooth into the tangent bundle on each vector, with `ψ t (i v) = J t (ψ t v)`.

This is `exists_contMDiff_periodic_complexFrame`, since smoothness into the endomorphism bundle
is smoothness of `γ` together with smoothness of `J` in tangent coordinates
(`contMDiffAt_hom_bundle`). -/
theorem exists_contMDiff_periodic_complexFrame_of_contMDiff_hom
    (hdim : finrank ℝ E = 2 * finrank ℂ F) {γ : ℝ → M} (hγp : Function.Periodic γ 1)
    {J : ℝ → E →L[ℝ] E}
    (hJ : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun t ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ t) (J t))
    (hJp : Function.Periodic J 1) (hJJ : ∀ t, (J t).comp (J t) = -ContinuousLinearMap.id ℝ E) :
    ∃ ψ : ℝ → F →L[ℝ] E, (∀ t, (ψ t).IsInvertible) ∧ Function.Periodic ψ 1 ∧
      (∀ v, ContMDiff 𝓘(ℝ) I.tangent ∞
        fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M)) ∧
      ∀ t v, ψ t (Complex.I • v) = J t (ψ t v) :=
  exists_contMDiff_periodic_complexFrame hdim (fun t ↦ ((contMDiffAt_hom_bundle _).1 (hJ t)).1)
    hγp (fun t₀ ↦ ((contMDiffAt_hom_bundle _).1 (hJ t₀)).2) hJp hJJ

end SymplecticGeometry

end
