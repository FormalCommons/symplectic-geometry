/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Path
import TauCeti.Geometry.Symplectic.Cayley.Bundle.Smooth
import TauCeti.Topology.Algebra.Support

/-!
# Cutting off towards a tame structure in the Cayley chart

Let `σ` be a smooth two-form on a manifold `M` compatible with a smooth almost complex
structure `J₀`, let `J` be a field of almost complex structures on the tangent spaces, smooth on
an open set `W` and tamed by `σ` at every point of `W`, and let `κ : M → [0, 1]` be a smooth
weight whose topological support lies in `W`. The *Cayley cut-off*
`TauCeti.SmoothTwoForm.Compatible.cayleyCutoff` is the smooth almost complex structure whose
Cayley coordinate relative to `J₀` is `κ x • cayley (J₀ x) (J x)` at the points `x` of `W`, and
which is `J₀` off `W`. It is tamed by `σ` everywhere, it is `J₀` where `κ` vanishes and where
`J` is `J₀`, and it is `J` where `κ` is one.

This is Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.cutoffInterp` and
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_cutoffInterp`
(`TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Extension.lean`), along the identity, for a
target that is only tame instead of compatible. The proofs adapt those of `cutoffInterp`, its
value lemmas and `contMDiff_cutoffInterp`, and the bundling in
`TauCeti.SmoothTwoForm.Compatible.exists_compatible_eq_of_cutoff`: they only use that
`TauCeti.SymplecticForm.Compatible.cayleyInterp` takes a tame structure. The result is then tame,
by `TauCeti.SymplecticForm.Compatible.tames_cayleyInterp`, but in general not compatible. The
uniqueness statement `eq_cayleyCutoff_of_cayley_eq` follows
`TauCeti.SmoothTwoForm.Compatible.eq_cayleyPath_of_cayley_eq`.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.cayleyCutoff`: the Cayley cut-off.
* `TauCeti.SmoothTwoForm.Compatible.cayley_almostComplexStructureAt_cayleyCutoff_of_mem`: its
  Cayley coordinate on `W`.
* `TauCeti.SmoothTwoForm.Compatible.eq_cayleyCutoff_of_cayley_eq`: it is the only tame smooth
  almost complex structure with that Cayley coordinate on `W` that is `J₀` off `W`.
* `TauCeti.SmoothTwoForm.Compatible.almostComplexStructureAt_cayleyCutoff_of_notMem`,
  `TauCeti.SmoothTwoForm.Compatible.almostComplexStructureAt_cayleyCutoff_of_eq_zero`,
  `TauCeti.SmoothTwoForm.Compatible.almostComplexStructureAt_cayleyCutoff_of_eq`,
  `TauCeti.SmoothTwoForm.Compatible.almostComplexStructureAt_cayleyCutoff_of_eq_one`: its values.
* `TauCeti.SmoothTwoForm.Compatible.tames_cayleyCutoff`: it is tamed by `σ`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Sections 2.5 and 4.1.
-/

public noncomputable section

open Bundle Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.Compatible

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) {W : Set M} (J : M → AlmostComplexStructure E)
  (hJ : ∀ x ∈ W, (h₀.isNondegenerate.symplecticFormAt x).Tames (J x))
  (κ : M → ℝ) (hκ : ∀ x, κ x ∈ Icc 0 1)

open Classical in
/-- The pointwise Cayley cut-off: on `W`, the Cayley interpolation from `J₀` towards `J` with
weight `κ`; elsewhere, `J₀`. -/
private def cayleyCutoffAt (x : M) : AlmostComplexStructure (TangentSpace I x) :=
  if h : x ∈ W then (h₀.compatibleAt x).cayleyInterp (V := E) (hJ x h) (hκ x)
  else J₀.almostComplexStructureAt x

private theorem cayleyCutoffAt_of_mem {x : M} (h : x ∈ W) :
    cayleyCutoffAt h₀ J hJ κ hκ x = (h₀.compatibleAt x).cayleyInterp (V := E) (hJ x h) (hκ x) :=
  dite_eq_left h

private theorem cayleyCutoffAt_of_notMem {x : M} (h : x ∉ W) :
    cayleyCutoffAt h₀ J hJ κ hκ x = J₀.almostComplexStructureAt x :=
  dite_eq_right h

/-- Over `W`, the pointwise cut-off is the Cayley path expression in the operators of `J₀` and
`J`. -/
private theorem toContinuousLinearMap_cayleyCutoffAt {x : M} (h : x ∈ W) :
    LinearMap.toContinuousLinearMap (cayleyCutoffAt h₀ J hJ κ hκ x).toLinearMap =
      cayleyPathFormula (κ x) (J₀.toEndomorphism x)
        (LinearMap.toContinuousLinearMap (J x).toLinearMap) := by
  rw [cayleyCutoffAt_of_mem h₀ J hJ κ hκ h]
  exact (h₀.compatibleAt x).toContinuousLinearMap_cayleyInterp (V := E) (hJ x h) (hκ x)
    (J₀.almostComplexStructureAt_toLinearMap x).symm (LinearMap.coe_toContinuousLinearMap _)

/-- Where the weight vanishes, the pointwise cut-off is `J₀`. -/
private theorem cayleyCutoffAt_of_eq_zero {x : M} (h : κ x = 0) :
    cayleyCutoffAt h₀ J hJ κ hκ x = J₀.almostComplexStructureAt x := by
  by_cases hW : x ∈ W
  · rw [cayleyCutoffAt_of_mem h₀ J hJ κ hκ hW]
    simp only [h]
    exact (h₀.compatibleAt x).cayleyInterp_zero (V := E) (hJ x hW)
  · exact cayleyCutoffAt_of_notMem h₀ J hJ κ hκ hW

/-- The pointwise cut-off is smooth, as a section of the tangent endomorphism bundle, when the
target is smooth on the open set `W` and the weight is smooth with topological support in `W`.
-/
private theorem contMDiff_cayleyCutoffAt (hW : IsOpen W)
    (hJs : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        x (LinearMap.toContinuousLinearMap (J x).toLinearMap)) W)
    (hκs : ContMDiff I 𝓘(ℝ) ∞ κ) (hsupp : tsupport κ ⊆ W) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        x (LinearMap.toContinuousLinearMap (cayleyCutoffAt h₀ J hJ κ hκ x).toLinearMap)) := by
  intro x₀
  by_cases hx₀ : x₀ ∈ W
  · -- Over the open set `W` the cut-off is the Cayley path expression.
    have hu₁ := SymplecticForm.Tames.isUnit_one_sub_mul_of_toLinearMap (V := E)
      (h₀.compatibleAt x₀).tames (hJ x₀ hx₀)
      (J₀.almostComplexStructureAt_toLinearMap x₀).symm (LinearMap.coe_toContinuousLinearMap _)
    have hu₂ := SymplecticForm.Compatible.isUnit_one_sub_smul_cayleyFormula (V := E)
      (h₀.compatibleAt x₀) (hJ x₀ hx₀) (b := κ x₀)
      (by simpa only [abs_of_nonneg (hκ x₀).1] using (hκ x₀).2)
      (J₀.almostComplexStructureAt_toLinearMap x₀).symm (LinearMap.coe_toContinuousLinearMap _)
    refine (ContMDiffAt.cayleyPathFormula_hom_bundle contMDiffAt_id (hκs x₀)
      (J₀.toEndomorphism.contMDiff x₀) ((hJs x₀ hx₀).contMDiffAt (hW.mem_nhds hx₀)) hu₁
      hu₂).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hx₀] with x hx
    exact congrArg (fun L : E →L[ℝ] E ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x L)
      (toContinuousLinearMap_cayleyCutoffAt h₀ J hJ κ hκ hx)
  · -- Away from the support of the weight the cut-off is `J₀`.
    have hz : ∀ᶠ x in 𝓝 x₀, κ x = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx₀ (hsupp h)
    refine (J₀.toEndomorphism.contMDiff x₀).congr_of_eventuallyEq ?_
    filter_upwards [hz] with x hx
    rw [cayleyCutoffAt_of_eq_zero h₀ J hJ κ hκ hx]
    exact congrArg (fun L : E →L[ℝ] E ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x L)
      (ContinuousLinearMap.coe_injective (J₀.almostComplexStructureAt_toLinearMap x))

/-- The **Cayley cut-off** from a compatible structure `J₀` towards a field `J` of structures,
smooth on the open set `W` and tamed there by `σ`, with a smooth weight `κ : M → [0, 1]` whose
topological support lies in `W`: the smooth almost complex structure whose Cayley coordinate
relative to `J₀` is `κ x • cayley (J₀ x) (J x)` at the points `x` of `W`, and which is `J₀` off
`W`. -/
def cayleyCutoff (hW : IsOpen W)
    (hJs : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        x (LinearMap.toContinuousLinearMap (J x).toLinearMap)) W)
    (hκs : ContMDiff I 𝓘(ℝ) ∞ κ) (hsupp : tsupport κ ⊆ W) :
    SmoothAlmostComplexStructure I M where
  toEndomorphism :=
    ⟨fun x ↦ LinearMap.toContinuousLinearMap (cayleyCutoffAt h₀ J hJ κ hκ x).toLinearMap,
      contMDiff_cayleyCutoffAt h₀ J hJ κ hκ hW hJs hκs hsupp⟩
  square_neg x := by
    ext v
    exact (cayleyCutoffAt h₀ J hJ κ hκ x).apply_apply v

variable {κ hκ} (hW : IsOpen W)
  (hJs : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      x (LinearMap.toContinuousLinearMap (J x).toLinearMap)) W)
  (hκs : ContMDiff I 𝓘(ℝ) ∞ κ) (hsupp : tsupport κ ⊆ W)

/-- The structure at a point of the Cayley cut-off is the pointwise cut-off. -/
private theorem almostComplexStructureAt_cayleyCutoff (x : M) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      cayleyCutoffAt h₀ J hJ κ hκ x := by
  apply AlmostComplexStructure.toLinearMap_injective
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  exact LinearMap.coe_toContinuousLinearMap _

/-- On `W`, the Cayley cut-off is the Cayley interpolation from `J₀` towards `J` with weight
`κ`. -/
theorem almostComplexStructureAt_cayleyCutoff_of_mem {x : M} (h : x ∈ W) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      (h₀.compatibleAt x).cayleyInterp (V := E) (hJ x h) (hκ x) := by
  rw [almostComplexStructureAt_cayleyCutoff, cayleyCutoffAt_of_mem h₀ J hJ κ hκ h]

/-- On `W`, the Cayley coordinate of the Cayley cut-off relative to `J₀` is that of `J`, scaled
by the weight `κ`. -/
@[simp]
theorem cayley_almostComplexStructureAt_cayleyCutoff_of_mem {x : M} (h : x ∈ W) :
    (J₀.almostComplexStructureAt x).cayley
        ((h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x) =
      κ x • (J₀.almostComplexStructureAt x).cayley (J x) := by
  rw [almostComplexStructureAt_cayleyCutoff_of_mem h₀ J hJ hW hJs hκs hsupp h]
  exact (h₀.compatibleAt x).cayley_cayleyInterp (V := E) (hJ x h) (hκ x)

/-- Off `W`, the Cayley cut-off is `J₀`. -/
@[simp]
theorem almostComplexStructureAt_cayleyCutoff_of_notMem {x : M} (h : x ∉ W) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      J₀.almostComplexStructureAt x := by
  rw [almostComplexStructureAt_cayleyCutoff, cayleyCutoffAt_of_notMem h₀ J hJ κ hκ h]

/-- Where the weight vanishes, the Cayley cut-off is `J₀`. -/
@[simp]
theorem almostComplexStructureAt_cayleyCutoff_of_eq_zero {x : M} (h : κ x = 0) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      J₀.almostComplexStructureAt x := by
  rw [almostComplexStructureAt_cayleyCutoff, cayleyCutoffAt_of_eq_zero h₀ J hJ κ hκ h]

/-- Where the target is `J₀`, or off `W`, the Cayley cut-off is `J₀`. -/
theorem almostComplexStructureAt_cayleyCutoff_of_eq {x : M}
    (h : x ∈ W → J x = J₀.almostComplexStructureAt x) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      J₀.almostComplexStructureAt x := by
  by_cases hW' : x ∈ W
  · rw [almostComplexStructureAt_cayleyCutoff_of_mem h₀ J hJ hW hJs hκs hsupp hW']
    generalize hJ x hW' = h₁
    revert h₁
    rw [h hW']
    exact fun h₁ ↦ (h₀.compatibleAt x).cayleyInterp_self (V := E) h₁ (hκ x)
  · exact almostComplexStructureAt_cayleyCutoff_of_notMem h₀ J hJ hW hJs hκs hsupp hW'

/-- Where the weight is one, the Cayley cut-off is the target `J`. -/
@[simp]
theorem almostComplexStructureAt_cayleyCutoff_of_eq_one {x : M} (h : κ x = 1) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x = J x := by
  have hxW : x ∈ W := hsupp (TauCeti.preimage_one_subset_tsupport κ h)
  rw [almostComplexStructureAt_cayleyCutoff_of_mem h₀ J hJ hW hJs hκs hsupp hxW]
  simp only [h]
  exact (h₀.compatibleAt x).cayleyInterp_one (V := E) (hJ x hxW)

/-- The Cayley cut-off is tamed by `σ`. -/
theorem tames_cayleyCutoff : σ.Tames (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp) := by
  refine h₀.isNondegenerate.tames_iff.mpr fun x ↦ ?_
  by_cases h : x ∈ W
  · rw [almostComplexStructureAt_cayleyCutoff_of_mem h₀ J hJ hW hJs hκs hsupp h]
    exact (h₀.compatibleAt x).tames_cayleyInterp (V := E) (hJ x h) (hκ x)
  · rw [almostComplexStructureAt_cayleyCutoff_of_notMem h₀ J hJ hW hJs hκs hsupp h]
    exact (h₀.compatibleAt x).tames

/-- A smooth almost complex structure tamed by `σ`, whose Cayley coordinate relative to `J₀` is
`κ x • cayley (J₀ x) (J x)` at the points `x` of `W`, and which is `J₀` off `W`, is the Cayley
cut-off. -/
theorem eq_cayleyCutoff_of_cayley_eq {J' : SmoothAlmostComplexStructure I M} (hJ' : σ.Tames J')
    (hmem : ∀ x ∈ W, (J₀.almostComplexStructureAt x).cayley (J'.almostComplexStructureAt x) =
      κ x • (J₀.almostComplexStructureAt x).cayley (J x))
    (hnotMem : ∀ x ∉ W, J'.almostComplexStructureAt x = J₀.almostComplexStructureAt x) :
    J' = h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp := by
  refine SmoothAlmostComplexStructure.ext_almostComplexStructureAt fun x ↦ ?_
  by_cases h : x ∈ W
  · exact SymplecticForm.Compatible.eq_of_cayley_eq (h₀.compatibleAt x)
      (h₀.isNondegenerate.tames_iff.mp hJ' x)
      (h₀.isNondegenerate.tames_iff.mp (h₀.tames_cayleyCutoff J hJ hW hJs hκs hsupp) x)
      ((hmem x h).trans
        (cayley_almostComplexStructureAt_cayleyCutoff_of_mem h₀ J hJ hW hJs hκs hsupp h).symm)
  · rw [hnotMem x h, almostComplexStructureAt_cayleyCutoff_of_notMem h₀ J hJ hW hJs hκs hsupp h]

end TauCeti.SmoothTwoForm.Compatible

end
