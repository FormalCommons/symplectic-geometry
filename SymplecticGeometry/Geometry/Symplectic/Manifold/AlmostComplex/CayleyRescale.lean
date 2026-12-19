/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.CayleyFamily
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Tames
import TauCeti.Algebra.Algebra.NatCast

/-!
# Rescaling the Cayley coordinates of a family of tame structures

Let `J₀` be a smooth almost complex structure compatible with a smooth two-form `ω`, and let
`J z`, `z ∈ S`, be a family of `ω`-tame smooth almost complex structures, smooth in the charts of
`M` over a set `S` of a normed space of parameters, in the form of Tau Ceti's Floer theory on
manifolds (`TauCeti.Floer.almostComplexInChartAt`). For a weight `κ : P → ℝ`, `Cⁿ` on `S` with
values in `[0, 1]`, the structures whose Cayley coordinate relative to `J₀` is
`κ z • cayleyCoord (J₀ x) (J z x)` form again such a family
(`TauCeti.SmoothTwoForm.Compatible.exists_smul_cayleyCoord_family`): they are tame, since the
Cayley ball is balanced and contains the coordinates of tame structures, and smooth in the charts,
since the Cayley coordinate and parametrization are
(`TauCeti.Floer.contDiffOn_inCoordinates_cayleyCoord`,
`TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_cayleyParam`). The family is `J` where `κ`
is `1`, and `J₀` where `κ` is `0` or where `J` is `J₀`.

At each parameter the structure is Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam` of the rescaled section
`TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord`; this is the pattern of
`TauCeti.SmoothTwoForm.Compatible.cayleyCutoff` with a weight that is constant on `M` and varies
with the parameter.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.exists_smul_cayleyCoord_family`: the rescaled family.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5.
-/

public section

open Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set P} {n : ℕ∞}
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- **Rescaling the Cayley coordinates of a family of tame structures.** Let `J₀` be compatible
with `ω`, let `J z` be tamed by `ω` for `z ∈ S`, with `J` read in the charts of `M` `Cⁿ` on
`S ×ˢ (extChartAt I α).target` for every `α`, and let `κ` be `Cⁿ` on `S` with values in `[0, 1]`
there. Then there is a family `J'` such that, for `z ∈ S`, `J' z` is the Cayley parametrization
of `κ z • cayleyCoord (J₀ x) (J z x)` at every point `x`, it is tamed by `ω`, it is `J z` if
`κ z = 1`, and it is `J₀` if `κ z = 0` or `J z = J₀`; and `J'` read in the charts is `Cⁿ` on the
same sets as `J`. -/
theorem Compatible.exists_smul_cayleyCoord_family (h₀ : ω.Compatible J₀)
    {J : P → SmoothAlmostComplexStructure I M} (hJ : ∀ z ∈ S, ω.Tames (J z))
    (hJs : ∀ α : M, ContDiffOn ℝ n
      (Floer.almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
      (S ×ˢ (extChartAt I α).target))
    {κ : P → ℝ} (hκs : ContDiffOn ℝ n κ S) (hκ : ∀ z ∈ S, κ z ∈ Icc 0 1) :
    ∃ J' : P → SmoothAlmostComplexStructure I M,
      (∀ z ∈ S, ∀ x, (J' z).toEndomorphism x = cayleyParam (J₀.toEndomorphism x)
        (κ z • cayleyCoord (J₀.toEndomorphism x) ((J z).toEndomorphism x))) ∧
      (∀ z ∈ S, ω.Tames (J' z)) ∧
      (∀ z ∈ S, κ z = 1 → J' z = J z) ∧
      (∀ z ∈ S, κ z = 0 → J' z = J₀) ∧
      (∀ z ∈ S, J z = J₀ → J' z = J₀) ∧
      ∀ α : M, ContDiffOn ℝ n
        (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
        (S ×ˢ (extChartAt I α).target) := by
  classical
  have hσ := h₀.isNondegenerate
  have hu : ∀ z ∈ S, ∀ x, IsUnit (J₀.toEndomorphism x + (J z).toEndomorphism x) :=
    fun z hz ↦ h₀.tames.isUnit_toEndomorphism_add (hJ z hz)
  -- the rescaled coordinate lies in the Cayley ball
  have hmem : ∀ z ∈ S, ∀ x, ((κ z • cayleyCoord (J₀.toEndomorphism x)
      ((J z).toEndomorphism x) : TangentSpace I x →L[ℝ] TangentSpace I x) :
        TangentSpace I x →ₗ[ℝ] TangentSpace I x) ∈
        (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) := by
    intro z hz x
    have hb := (hσ.compatible_iff.1 h₀ x).tames.balanced_cayleyBall
    have hk : ‖κ z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hκ z hz).1], (hκ z hz).2⟩
    rw [ContinuousLinearMap.toLinearMap_smul]
    exact hb.smul_mem hk (h₀.cayleyCoord_mem_cayleyBall (hJ z hz) x)
  have hη : ∀ z ∈ S, ∀ x, IsUnit (1 + κ z • cayleyCoord (J₀.toEndomorphism x)
      ((J z).toEndomorphism x)) := by
    intro z hz x
    have h : IsUnit ((1 + κ z • cayleyCoord (J₀.toEndomorphism x) ((J z).toEndomorphism x) :
        TangentSpace I x →L[ℝ] TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
      have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
      simpa using SymplecticForm.isUnit_one_add_of_mem_cayleyBall (hmem z hz x)
    exact (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap (E := E)).2 h
  -- the structure at a parameter of `S`, from Tau Ceti's Cayley parametrization of sections
  let F : ∀ z ∈ S, SmoothAlmostComplexStructure I M := fun z hz ↦
    ((J₀.toContMDiff ⊤).cayleyParam
      (κ z • (J₀.toContMDiff ⊤).cayleyCoord ((J z).toContMDiff ⊤) (by simpa using hu z hz))
      (by simpa using hη z hz)).toSmooth
  have hF : ∀ z (hz : z ∈ S) x, (F z hz).toEndomorphism x = cayleyParam (J₀.toEndomorphism x)
      (κ z • cayleyCoord (J₀.toEndomorphism x) ((J z).toEndomorphism x)) := by
    intro z hz x
    simp [F]
  refine ⟨fun z ↦ if hz : z ∈ S then F z hz else J₀, fun z hz x ↦ ?_, fun z hz ↦ ?_,
    fun z hz h1 ↦ ?_, fun z hz h0 ↦ ?_, fun z hz hJ₀ ↦ ?_, fun α ↦ ?_⟩
  · simp only [hz, ↓reduceDIte, hF]
  · simp only [hz, ↓reduceDIte]
    exact h₀.tames_of_mem_cayleyBall (hmem z hz) (hF z hz)
  · simp only [hz, ↓reduceDIte]
    ext x v
    dsimp only
    have hj (K : SmoothAlmostComplexStructure I M) :
        K.toEndomorphism x * K.toEndomorphism x = -1 := by
      simpa using (K.toContMDiff ⊤).toEndomorphism_mul_self x
    rw [hF z hz, h1, one_smul, cayleyParam_cayleyCoord (IsUnit.ofNat_of_algebra (K := ℝ)
      two_ne_zero.isUnit) (hj J₀) (hj (J z)) (hu z hz x)]
  · simp only [hz, ↓reduceDIte]
    ext x v
    dsimp only
    rw [hF z hz, h0, zero_smul, cayleyParam_zero]
  · simp only [hz, ↓reduceDIte]
    ext x v
    dsimp only
    rw [hF z hz, hJ₀, cayleyCoord_self, smul_zero, cayleyParam_zero]
  · refine Floer.contDiffOn_almostComplexInChartAt_of_cayleyParam (J₀ := J₀)
      (η := fun z x ↦ κ z • cayleyCoord (J₀.toEndomorphism x) ((J z).toEndomorphism x)) ?_
      (fun z hz x _ ↦ hη z hz x) fun z hz x _ ↦ ?_
    · simp only [ContinuousLinearMap.inCoordinates_smul]
      exact (hκs.comp (s := S ×ˢ (extChartAt I α).target) contDiffOn_fst fun _ hp ↦ hp.1).smul
        (Floer.contDiffOn_inCoordinates_cayleyCoord (hJs α) fun z hz x _ ↦ hu z hz x)
    · simp only [hz, ↓reduceDIte, hF]

end TauCeti.SmoothTwoForm
