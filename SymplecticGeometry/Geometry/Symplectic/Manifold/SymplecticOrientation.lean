/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.Darboux
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Symplectic.Orientation
import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# Symplectic orientations and changes of chart

On a manifold `M` modelled on `E`, with a nondegenerate two-form `σ`, an open set `U ∋ p` and a
nondegenerate two-form `σ'` on `U`, let `ψ : M → M` fix `p` with `ψ^* σ = σ'` at `p`. Read in the
chart at `p`, the derivative of `ψ` at `p` carries the form of `σ'` at `p` to that of `σ`, so by
`TauCeti.SymplecticForm.det_pos_iff_orientation_eq` and
`TauCeti.SymplecticForm.det_neg_iff_orientation_ne` (`Geometry/Symplectic/Orientation.lean`) the
sign of its determinant compares the symplectic orientations of `σ'` and `σ` at `p`.

Conversely, if `σ` and `σ'` are symplectic and their symplectic orientations at `p` agree,
there is such a `ψ` with positive determinant, smooth on an open `O ∋ p` inside `U`, with
`ψ^* σ = σ'` on `O`: the inverse of a Darboux chart of `σ` after a Darboux chart of `σ'`,
both onto the standard model and centred at `p`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm_of_finrank_eq`).

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.apply_fderiv_chartAt_eq`: the derivative at `p`, read in
  the chart at `p`, of a map fixing `p` that pulls `σ` back to `σ'` at `p` carries the form of
  `σ'` at `p` to that of `σ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.det_fderiv_pos_iff_orientation_eq` and
  `TauCeti.SmoothTwoForm.IsNondegenerate.det_fderiv_neg_iff_orientation_ne`: the same for the
  derivative, read in the chart at `p`, of a map fixing `p` that pulls `σ` back to `σ'` at `p`.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_mpullback_eq_of_orientation_eq`: a change of
  chart at `p`, of positive determinant, carrying `σ` to a symplectic form `σ'` on `U` of the same
  symplectic orientation at `p`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Theorem 3.2.2.
* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Proposition 12.12.
-/

public section

open scoped ContDiff Manifold Topology

open Module

namespace TauCeti

namespace SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M} {U : TopologicalSpace.Opens M} {p : M} {hp : p ∈ U}
  {σ' : SmoothTwoForm 𝓘(ℝ, E) U} {ψ : M → M}

omit [FiniteDimensional ℝ E] in
/-- If `ψ` fixes `p`, is differentiable there, and pulls `σ` back to `σ'` at `p`, then its
derivative at `p`, read in the chart at `p`, carries the form of `σ'` at `p` to that of `σ`. -/
theorem IsNondegenerate.apply_fderiv_chartAt_eq (hσ : σ.IsNondegenerate)
    (hσ' : σ'.IsNondegenerate)
    (hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p) (hψp : ψ p = p)
    (hpull : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) ψ σ.val p = σ'.val ⟨p, hp⟩) (v w : E) :
    (hσ.symplecticFormAt p : SymplecticForm E)
        (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p) v)
        (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p) w) =
      (hσ'.symplecticFormAt ⟨p, hp⟩ : SymplecticForm E) v w := by
  have hD : (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p) : E →L[ℝ] E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p := by
    rw [hψd.mfderiv_eq_fderiv_extChartAt_conj hψp]
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
  -- The forms at `ψ p` and at `p` agree, as functions on the common model space `E`.
  have key : ∀ q, q = p → ∀ a b : E, σ.val q ![a, b] = σ.val p ![a, b] := by
    rintro _ rfl a b
    rfl
  have h := mpullback_apply_pair (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) ψ σ.val p v w
  rw [hpull] at h
  refine (hσ.symplecticFormAt_apply p _ _).trans
    (Eq.trans ?_ (hσ'.symplecticFormAt_apply _ v w).symm)
  simp only [hD]
  rw [SmoothBundleForm.eval₂_apply σ' ⟨p, hp⟩ v w]
  exact (SmoothBundleForm.eval₂_apply σ p _ _).trans ((key _ hψp _ _).symm.trans h.symm)

/-- **The sign of a change of chart compares symplectic orientations.** Let `σ` be a
nondegenerate two-form on `M`, `U ∋ p` open, and `σ'` a nondegenerate two-form on `U`. If
`ψ : M → M` fixes `p`, is differentiable there and pulls `σ` back to `σ'` at `p`, then the
determinant of its derivative at `p`, read in the chart at `p`, is positive exactly when the
symplectic orientations of `σ'` and `σ` at `p` agree. -/
theorem IsNondegenerate.det_fderiv_pos_iff_orientation_eq (hσ : σ.IsNondegenerate)
    (hσ' : σ'.IsNondegenerate) (hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p) (hψp : ψ p = p)
    (hpull : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) ψ σ.val p = σ'.val ⟨p, hp⟩) :
    0 < (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p)).det ↔
      (hσ'.symplecticFormAt ⟨p, hp⟩).orientation (k := finrank ℝ E) rfl =
        (hσ.symplecticFormAt p).orientation rfl :=
  SymplecticForm.det_pos_iff_orientation_eq (V := TangentSpace 𝓘(ℝ, E) p)
    (hσ.apply_fderiv_chartAt_eq (hp := hp) hσ' hψd hψp hpull) rfl

/-- Let `σ` be a nondegenerate two-form on `M`, `U ∋ p` open, and `σ'` a nondegenerate two-form
on `U`. If `ψ : M → M` fixes `p`, is differentiable there and pulls `σ` back to `σ'` at `p`, then
the determinant of its derivative at `p`, read in the chart at `p`, is negative exactly when the
symplectic orientations of `σ'` and `σ` at `p` differ. -/
theorem IsNondegenerate.det_fderiv_neg_iff_orientation_ne (hσ : σ.IsNondegenerate)
    (hσ' : σ'.IsNondegenerate) (hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p) (hψp : ψ p = p)
    (hpull : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) ψ σ.val p = σ'.val ⟨p, hp⟩) :
    (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p)).det < 0 ↔
      (hσ'.symplecticFormAt ⟨p, hp⟩).orientation (k := finrank ℝ E) rfl ≠
        (hσ.symplecticFormAt p).orientation rfl :=
  SymplecticForm.det_neg_iff_orientation_ne (V := TangentSpace 𝓘(ℝ, E) p)
    (hσ.apply_fderiv_chartAt_eq (hp := hp) hσ' hψd hψp hpull) rfl

/-- **A change of chart carrying one symplectic form to another of the same orientation.** Let
`σ` be a symplectic form on a manifold `M` modelled on a finite-dimensional space `E`, `U ∋ p`
open, and `σ'` a symplectic form on `U` whose symplectic orientation at `p` is that of `σ`.
Then there are an open `O` with `p ∈ O ⊆ U` and a map `ψ : M → M`, smooth on `O`, with
`ψ p = p`, whose derivative at `p`, read in the chart at `p`, has positive determinant, and which
pulls `σ` back to `σ'` at every point of `O`. -/
theorem IsSymplectic.exists_mpullback_eq_of_orientation_eq
    (hσ : σ.IsSymplectic) (hσ' : σ'.IsSymplectic)
    (hor : (hσ'.isNondegenerate.symplecticFormAt ⟨p, hp⟩).orientation (k := finrank ℝ E) rfl =
      (hσ.isNondegenerate.symplecticFormAt p).orientation rfl) :
    ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧ ∃ ψ : M → M,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ O ∧ ψ p = p ∧
      0 < (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p)).det ∧
      ∀ y : U, (y : M) ∈ O → mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) ψ σ.val y = σ'.val y := by
  -- Darboux charts of `σ` and of `σ'` onto the standard model, both centred at `p`.
  set n := finrank ℝ E / 2
  have hE : finrank ℝ E = 2 * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.two_mul_div_two_of_even
      (hσ.isNondegenerate.symplecticFormAt p : SymplecticForm E).even_finrank).symm
  have hW := SymplecticGeometry.finrank_stdSpace.trans hE.symm
  obtain ⟨φ, hpφ, hφp, hφ⟩ := hσ.exists_darbouxChart_of_symplecticForm_of_finrank_eq hW
    (SymplecticGeometry.stdForm (Fin n)) p
  obtain ⟨χ, hpχ, hχp, hχ⟩ := hσ'.exists_darbouxChart_of_symplecticForm_of_finrank_eq hW
    (SymplecticGeometry.stdForm (Fin n)) ⟨p, hp⟩
  -- `χ` as a chart on `M`, with source in `U`, and the change of chart `Θ = φ⁻¹ ∘ χ`.
  let ι := PartialDiffeomorph.subtypeVal 𝓘(ℝ, E) ∞ U ⟨⟨p, hp⟩⟩
  let Θ := (ι.symm.trans χ).trans φ.symm
  have hΘ : ⇑Θ ∘ Subtype.val = φ.symm ∘ χ := funext fun y ↦ by
    simp [Θ, ι, PartialDiffeomorph.subtypeVal_symm_apply_coe]
  have hmem {y : U} : (y : M) ∈ Θ.source ↔ y ∈ χ.source ∧ χ y ∈ φ.target := by
    simp [Θ, ι, PartialDiffeomorph.subtypeVal_symm_apply_coe]
  have hpΘ : p ∈ Θ.source := hmem.2 ⟨hpχ, by rw [hχp, ← hφp]; exact φ.map_source hpφ⟩
  have hΘp : Θ p = p := by
    rw [show Θ p = (φ.symm ∘ χ) ⟨p, hp⟩ from congrFun hΘ ⟨p, hp⟩, Function.comp_apply, hχp,
      ← hφp]
    exact φ.left_inv hpφ
  have hsymp : σ'.IsSymplecticMapOn σ (φ.symm ∘ χ) {y | (y : M) ∈ Θ.source} :=
    ((isSymplecticMapOn_constSmooth_symm hφ).comp
      ((isSymplecticMapOn_constSmooth_iff.2 hχ).mono fun y hy ↦ (hmem.1 hy).1)
      (fun y hy ↦ (hmem.1 hy).2)
      (fun y hy ↦ (φ.symm.contMDiffOn_toFun.contMDiffAt
        (φ.symm.open_source.mem_nhds (hmem.1 hy).2)).mdifferentiableAt (by simp))
      (fun y hy ↦ (χ.contMDiffOn_toFun.contMDiffAt
        (χ.open_source.mem_nhds (hmem.1 hy).1)).mdifferentiableAt (by simp)))
  have hpull (y : U) (hy : (y : M) ∈ Θ.source) :
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Θ σ.val y = σ'.val y := by
    rw [← hsymp.mpullback_apply hy, ← hΘ]
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    refine (mpullback_apply _ _ _ v).trans (Eq.trans ?_ (mpullback_apply (I := 𝓘(ℝ, E))
      (I' := 𝓘(ℝ, E)) (Θ ∘ Subtype.val) σ.val y v).symm)
    exact congrArg _ (funext fun i ↦ (Manifold.mfderiv_comp_subtype_val_apply (v i)).symm)
  have hΘd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Θ p :=
    (Θ.contMDiffOn_toFun.contMDiffAt (Θ.open_source.mem_nhds hpΘ)).mdifferentiableAt (by simp)
  refine ⟨Θ.source, Θ.open_source, hpΘ, fun x hx ↦ ?_, Θ, Θ.contMDiffOn_toFun, hΘp,
    (hσ.isNondegenerate.det_fderiv_pos_iff_orientation_eq hσ'.isNondegenerate hΘd hΘp
      (hpull ⟨p, hp⟩ hpΘ)).2 hor, hpull⟩
  simp only [Θ, ι, PartialDiffeomorph.trans_source] at hx
  simpa using hx.1.1

end SmoothTwoForm

end TauCeti

end
