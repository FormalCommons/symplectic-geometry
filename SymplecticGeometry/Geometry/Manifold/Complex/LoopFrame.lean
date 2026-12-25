/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import SymplecticGeometry.Analysis.Normed.Ring.ContDiffCurve
import SymplecticGeometry.Geometry.Manifold.Complex.FamilyFrame
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Smooth periodic complex frames along a loop

Let `M` be a manifold modelled on a finite-dimensional real space `E`, `γ : ℝ → M` a smooth loop of
period one, and `J t` real-linear maps of `T_(γ t) M` with `J t ∘ J t = -1`, smooth in tangent
coordinates and of period one in `t`. For a finite-dimensional complex space `F` with
`dim_ℝ E = 2 dim_ℂ F`, there is a family `ψ t : F → T_(γ t) M` of real-linear isomorphisms, of
period one, smooth into the tangent bundle on each vector, with `ψ t (i v) = J t (ψ t v)`
(`SymplecticGeometry.exists_contMDiff_periodic_complexFrame`).

The proof starts from a smooth complex frame `ψ₀` along `γ` on all of `ℝ`
(`SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_complexFrame`). Its shift
`t ↦ ψ₀ (t - 1)` is another one, since `γ` and `J` have period one, so the two differ by a smooth
family `h t = ψ₀(t)⁻¹ ∘ ψ₀(t - 1)` of complex automorphisms of `F`
(`SymplecticGeometry.contMDiffAt_inverse_comp_of_inTangentCoordinates`). The units of
`F →L[ℂ] F` are path connected (Tau Ceti's `TauCeti.instPathConnectedSpaceUnitsContinuousLinearMap`),
so `h(1/2)` is joined to the identity by a smooth path, constant near its ends
(`Units.exists_contDiff_curve`). Composing `ψ₀` with `h` at a reparametrized time and with this
path gives a smooth complex frame `ψ₁` equal to `ψ₀` for `t ≤ 1/3` and to its shift for `t ≥ 2/3`,
so that `ψ₁ (s + 1) = ψ₁ s` near `s = 0`. Its periodic extension `t ↦ ψ₁ (fract t)` is then the
frame sought: near every point it agrees with an integer translate of `ψ₁`.

This is the smooth counterpart of the closing up of continuous unitary frames along loops in
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_seam`, which
also corrects a frame along a path by a path of complex automorphisms from the identity to the
defect at the seam.

## Main results

* `SymplecticGeometry.exists_contMDiff_periodic_complexFrame`: a smooth periodic family of complex
  structures along a smooth loop has a smooth periodic complex frame.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Section 2.6
  (trivializations of complex vector bundles over the circle).
-/

public section

noncomputable section

open Manifold Set Filter Bundle Module
open scoped ContDiff Topology

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A smooth function of time that is constant `1/2` for `t ≤ 1/2` and the identity for
`t ≥ 2/3`. -/
private def reparam (t : ℝ) : ℝ := 1 / 2 + Real.smoothTransition (6 * t - 3) * (t - 1 / 2)

private theorem contDiff_reparam : ContDiff ℝ ∞ reparam := by
  unfold reparam
  have := (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.mul contDiff_id |>.sub
    contDiff_const : ContDiff ℝ ∞ fun t : ℝ ↦ 6 * t - 3)
  exact contDiff_const.add (this.mul (contDiff_id.sub contDiff_const))

private theorem reparam_of_le {t : ℝ} (ht : t ≤ 1 / 2) : reparam t = 1 / 2 := by
  rw [reparam, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem reparam_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : reparam t = t := by
  rw [reparam, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- **Smooth periodic complex frames along a loop.** Let `M` be a manifold modelled on a
finite-dimensional real space `E`, `γ : ℝ → M` a smooth map of period one, and `J t` real-linear
maps of `T_(γ t) M` with `J t ∘ J t = -1`, smooth in tangent coordinates and of period one in `t`.
For a finite-dimensional complex space `F` with `dim_ℝ E = 2 dim_ℂ F`, there are invertible
real-linear maps `ψ t : F → T_(γ t) M`, of period one in `t`, smooth into the tangent bundle on
each vector, with `ψ t (i v) = J t (ψ t v)`. -/
theorem exists_contMDiff_periodic_complexFrame (hdim : finrank ℝ E = 2 * finrank ℂ F)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ) (hγp : Function.Periodic γ 1)
    {J : ℝ → E →L[ℝ] E}
    (hJ : ∀ t₀, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) γ γ J t₀) t₀)
    (hJp : Function.Periodic J 1) (hJJ : ∀ t v, J t (J t v) = -v) :
    ∃ ψ : ℝ → F →L[ℝ] E, (∀ t, (ψ t).IsInvertible) ∧ Function.Periodic ψ 1 ∧
      (∀ v, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
        fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      ∀ t v, ψ t (Complex.I • v) = J t (ψ t v) := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- A smooth complex frame `ψ₀` along `γ`, and its shift `ψ₂`.
  obtain ⟨ψ₀', hψ₀', hψ₀I, hψ₀L⟩ := exists_contMDiffAt_inTangentCoordinates_complexFrame
    (IX := 𝓘(ℝ)) (G := F) hdim hγ hJ hJJ
  let ψ₀ : ℝ → F →L[ℝ] E := fun t ↦ ψ₀' t
  let ψ₂ : ℝ → F →L[ℝ] E := fun t ↦ ψ₀ (t - 1)
  have hψ₀ (t₀ : ℝ) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, F) 𝓘(ℝ, E) (fun _ ↦ (0 : F)) γ ψ₀ t₀) t₀ :=
    hψ₀' _ t₀
  have hγ1 (t : ℝ) : γ (t - 1) = γ t := hγp.sub_eq t
  have hψ₂ (t₀ : ℝ) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, F) 𝓘(ℝ, E) (fun _ ↦ (0 : F)) γ ψ₂ t₀) t₀ := by
    have hsub : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t - 1) t₀ :=
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    refine ((hψ₀ (t₀ - 1)).comp t₀ hsub).congr_of_eventuallyEq ?_
    have hO : γ ⁻¹' (chartAt E (γ t₀)).source ∈ 𝓝 t₀ :=
      hγ.continuous.continuousAt.preimage_mem_nhds
        ((chartAt E (γ t₀)).open_source.mem_nhds (mem_chart_source E (γ t₀)))
    filter_upwards [hO] with t ht
    have ht' : γ (t - 1) ∈ (chartAt E (γ (t₀ - 1))).source := by rwa [hγ1, hγ1]
    refine (inTangentCoordinates_eq_tangentCoordChange_comp 𝓘(ℝ, E) (f := fun _ ↦ (0 : F))
      ψ₂ ht).trans (Eq.trans ?_ (inTangentCoordinates_eq_tangentCoordChange_comp 𝓘(ℝ, E)
        (f := fun _ ↦ (0 : F)) ψ₀ ht').symm)
    simp only [hγ1]
    rfl
  -- `ψ₀` and `ψ₂` are complex frames for `J`.
  have hψ₀I' (t : ℝ) (v : F) : ψ₀ t (Complex.I • v) = J t (ψ₀ t v) := hψ₀I t v
  have hψ₂I (t : ℝ) (v : F) : ψ₂ t (Complex.I • v) = J t (ψ₂ t v) := by
    simp only [ψ₂, hψ₀I', hJp.sub_eq t]
  have hψ₀L' (t : ℝ) : (ψ₀ t).IsInvertible := hψ₀L t
  have hψ₂L (t : ℝ) : (ψ₂ t).IsInvertible := hψ₀L (t - 1)
  -- The transition `h t = ψ₀(t)⁻¹ ∘ ψ₂(t)`, a smooth family of complex automorphisms of `F`.
  let h : ℝ → F →L[ℝ] F := fun t ↦ (ψ₀ t).inverse ∘L ψ₂ t
  have hh : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.2 fun t₀ ↦ contMDiffAt_iff_contDiffAt.1
    (contMDiffAt_inverse_comp_of_inTangentCoordinates 𝓘(ℝ, E) hγ.continuous.continuousAt
      (hψ₀ t₀) (hψ₂ t₀) (hψ₀L' t₀))
  have hψ₀h (t : ℝ) : ψ₀ t ∘L h t = ψ₂ t := by
    simp only [h, ← ContinuousLinearMap.comp_assoc, (hψ₀L' t).self_comp_inverse,
      ContinuousLinearMap.id_comp]
  have hhI (t : ℝ) (v : F) : h t (Complex.I • v) = Complex.I • h t v := by
    have key (w : F) : ψ₀ t (h t w) = ψ₂ t w := by
      rw [← ContinuousLinearMap.comp_apply, hψ₀h]
    refine (hψ₀L' t).injective ?_
    rw [key, hψ₂I, hψ₀I', key]
  have hhL (t : ℝ) : (h t).IsInvertible := (hψ₀L' t).inverse.comp (hψ₂L t)
  -- A smooth path `P` of complex automorphisms from `h (1/2)⁻¹` to the identity.
  obtain ⟨eh, heh⟩ := hhL (1 / 2)
  have hehI (v : F) : eh (Complex.I • v) = Complex.I • eh v := by
    have := hhI (1 / 2) v
    rwa [← heh] at this
  let U : F ≃L[ℂ] F := eh.complexOfMapISmul hehI
  obtain ⟨P, hP, hPU, hP₀, hP₁⟩ := Units.exists_contDiff_curve (n := ⊤)
    ((ContinuousLinearEquiv.unitsEquiv ℂ F).symm U.symm) 1
  let q : ℝ → F →L[ℝ] F := fun t ↦ (P (6 * t - 2)).restrictScalars ℝ
  have hq : ContDiff ℝ ∞ q :=
    (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).contDiff.comp
      (hP.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hqI (t : ℝ) (v : F) : q t (Complex.I • v) = Complex.I • q t v := by
    simp [q]
  have hqL (t : ℝ) : (q t).IsInvertible := by
    obtain ⟨u, hu⟩ := hPU (6 * t - 2)
    refine IsInvertible.restrictScalars ⟨ContinuousLinearEquiv.unitsEquiv ℂ F u, ?_⟩
    ext v
    simp [← hu, ContinuousLinearEquiv.unitsEquiv_apply]
  -- The corrected frame `ψ₁ t = ψ₀ t ∘ h (reparam t) ∘ q t`.
  let c : ℝ → F →L[ℝ] F := fun t ↦ h (reparam t) ∘L q t
  let ψ₁ : ℝ → F →L[ℝ] E := fun t ↦ ψ₀ t ∘L c t
  have hc : ContDiff ℝ ∞ c := (hh.comp contDiff_reparam).clm_comp hq
  have hψ₁ (t₀ : ℝ) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, F) 𝓘(ℝ, E) (fun _ ↦ (0 : F)) γ ψ₁ t₀) t₀ := by
    exact ContMDiffAt.inTangentCoordinates_clm_comp 𝓘(ℝ, E) (hψ₀ t₀) hc.contMDiff.contMDiffAt
  have hψ₁I (t : ℝ) (v : F) : ψ₁ t (Complex.I • v) = J t (ψ₁ t v) := by
    simp only [ψ₁, c, ContinuousLinearMap.comp_apply, hqI, hhI, hψ₀I']
  have hψ₁L (t : ℝ) : (ψ₁ t).IsInvertible :=
    (hψ₀L' t).comp ((hhL _).comp (hqL t))
  have hψ₁_low {t : ℝ} (ht : t ≤ 1 / 3) : ψ₁ t = ψ₀ t := by
    have hqt : q t = (eh.symm : F →L[ℝ] F) := by
      ext v
      rw [ContinuousLinearMap.coe_restrictScalars', hP₀ (6 * t - 2) (by linarith),
        ← ContinuousLinearEquiv.unitsEquiv_apply, MulEquiv.apply_symm_apply]
      simp [U]
    simp only [ψ₁, c, reparam_of_le (show t ≤ 1 / 2 by linarith), hqt, ← heh]
    ext v
    simp
  have hψ₁_high {t : ℝ} (ht : 2 / 3 ≤ t) : ψ₁ t = ψ₂ t := by
    have hqt : q t = ContinuousLinearMap.id ℝ F := by
      ext v
      simp [q, hP₁ (6 * t - 2) (by linarith)]
    simp only [ψ₁, c, reparam_of_ge ht, hqt, ContinuousLinearMap.comp_id, hψ₀h]
  have hψ₁_add {s : ℝ} (hs₀ : -(1 / 3) ≤ s) (hs₁ : s ≤ 1 / 3) : ψ₁ (s + 1) = ψ₁ s := by
    rw [hψ₁_high (by linarith), hψ₁_low hs₁]
    simp [ψ₂]
  -- The periodic extension of `ψ₁`.
  refine ⟨fun t ↦ ψ₁ (Int.fract t), fun t ↦ hψ₁L _, fun t ↦ by simp [Int.fract_add_one],
    fun v ↦ ?_, fun t v ↦ ?_⟩
  · have hψ₁v : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
        fun t ↦ (⟨γ t, ψ₁ t v⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      (contMDiff_of_contMDiffAt_inTangentCoordinates 𝓘(ℝ, E) hγ hψ₁).comp
        (contMDiff_id.prodMk contMDiff_const)
    intro t₀
    set m := ⌊t₀⌋
    have hsub : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t - m) t₀ :=
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    refine ((hψ₁v (t₀ - m)).comp t₀ hsub).congr_of_eventuallyEq ?_
    have hm₀ : (m : ℝ) ≤ t₀ := Int.floor_le t₀
    have hm₁ : t₀ < m + 1 := Int.lt_floor_add_one t₀
    filter_upwards [Ioo_mem_nhds (show (m : ℝ) - 1 / 3 < t₀ by linarith)
      (show t₀ < m + 4 / 3 by linarith)] with t ht
    have hfr : ψ₁ (Int.fract t) = ψ₁ (t - m) := by
      -- `fract t = t - ⌊t⌋`, and `⌊t⌋` is `m - 1`, `m` or `m + 1`.
      have hk₀ : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have hk₁ : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
      have h₁ : ⌊t⌋ < m + 2 := by exact_mod_cast (show (⌊t⌋ : ℝ) < m + 2 by linarith [ht.2])
      have h₂ : m - 2 < ⌊t⌋ := by exact_mod_cast (show (m : ℝ) - 2 < ⌊t⌋ by linarith [ht.1])
      rw [Int.fract]
      obtain hk | hk | hk : ⌊t⌋ = m - 1 ∨ ⌊t⌋ = m ∨ ⌊t⌋ = m + 1 := by omega
      · rw [hk] at hk₁ ⊢
        push_cast at hk₁ ⊢
        rw [show t - (m - 1) = t - m + 1 by ring]
        exact hψ₁_add (by linarith [ht.1]) (by linarith)
      · rw [hk]
      · rw [hk] at hk₀ ⊢
        push_cast at hk₀ ⊢
        rw [show t - m = t - (m + 1) + 1 by ring]
        exact (hψ₁_add (by linarith) (by linarith [ht.2])).symm
    have hγm : γ (t - m) = γ t := by simpa using hγp.sub_int_mul_eq (x := t) m
    simp only [Function.comp_apply]
    rw [hγm, hfr]
  · have hJm : J (Int.fract t) = J t := by
      rw [← Int.self_sub_floor]
      simpa only [mul_one] using hJp.sub_int_mul_eq (x := t) ⌊t⌋
    simp only [hψ₁I, hJm]

end SymplecticGeometry

end
