/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Extension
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

At each point it is Tau Ceti's cutoff interpolation
`TauCeti.SmoothTwoForm.IsNondegenerate.cutoffInterp`
(`TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Extension.lean`) along the identity, which
takes a tame target; this file bundles it, by Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_cutoffInterp`, into a smooth almost complex
structure, as the proof of `TauCeti.SmoothTwoForm.Compatible.exists_compatible_eq_of_cutoff` does
for a compatible target, and reads its values off Tau Ceti's lemmas on `cutoffInterp`. Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.tames_cutoffInterp` makes it tame; it is in general not
compatible. The uniqueness statement `eq_cayleyCutoff_of_cayley_eq` follows
`TauCeti.SmoothTwoForm.Compatible.eq_cayleyPath_of_cayley_eq`.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.cayleyCutoff`: the Cayley cut-off.
* `TauCeti.SmoothTwoForm.Compatible.almostComplexStructureAt_cayleyCutoff`: at each point it is
  Tau Ceti's `cutoffInterp` along the identity.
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
    ⟨fun x ↦ LinearMap.toContinuousLinearMap
        (h₀.isNondegenerate.cutoffInterp (f := id) h₀.compatibleAt hJ κ hκ x).toLinearMap,
      h₀.isNondegenerate.contMDiff_cutoffInterp (f := id) h₀.compatibleAt hJ κ hκ contMDiff_id
        hW (by
          simpa only [id,
            SmoothAlmostComplexStructure.toContinuousLinearMap_almostComplexStructureAt]
            using J₀.toEndomorphism.contMDiff) hJs hκs hsupp⟩
  square_neg x := by
    ext v
    exact (h₀.isNondegenerate.cutoffInterp (f := id) h₀.compatibleAt hJ κ hκ x).apply_apply v

variable {κ hκ} (hW : IsOpen W)
  (hJs : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      x (LinearMap.toContinuousLinearMap (J x).toLinearMap)) W)
  (hκs : ContMDiff I 𝓘(ℝ) ∞ κ) (hsupp : tsupport κ ⊆ W)

/-- At each point, the Cayley cut-off is Tau Ceti's cutoff interpolation along the identity, from
`J₀` towards `J` with weight `κ`. -/
theorem almostComplexStructureAt_cayleyCutoff (x : M) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      h₀.isNondegenerate.cutoffInterp (f := id) h₀.compatibleAt hJ κ hκ x := by
  apply AlmostComplexStructure.toLinearMap_injective
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  exact LinearMap.coe_toContinuousLinearMap _

/-- On `W`, the Cayley cut-off is the Cayley interpolation from `J₀` towards `J` with weight
`κ`. -/
theorem almostComplexStructureAt_cayleyCutoff_of_mem {x : M} (h : x ∈ W) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      (h₀.compatibleAt x).cayleyInterp (V := E) (hJ x h) (hκ x) := by
  rw [almostComplexStructureAt_cayleyCutoff,
    h₀.isNondegenerate.cutoffInterp_of_mem (f := id) h₀.compatibleAt hJ κ hκ h]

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
  rw [almostComplexStructureAt_cayleyCutoff,
    h₀.isNondegenerate.cutoffInterp_of_notMem (f := id) h₀.compatibleAt hJ κ hκ h]

/-- Where the weight vanishes, the Cayley cut-off is `J₀`. -/
@[simp]
theorem almostComplexStructureAt_cayleyCutoff_of_eq_zero {x : M} (h : κ x = 0) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      J₀.almostComplexStructureAt x := by
  rw [almostComplexStructureAt_cayleyCutoff,
    h₀.isNondegenerate.cutoffInterp_of_eq_zero (f := id) h₀.compatibleAt hJ κ hκ h]

/-- Where the target is `J₀`, or off `W`, the Cayley cut-off is `J₀`. -/
theorem almostComplexStructureAt_cayleyCutoff_of_eq {x : M}
    (h : x ∈ W → J x = J₀.almostComplexStructureAt x) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x =
      J₀.almostComplexStructureAt x := by
  rw [almostComplexStructureAt_cayleyCutoff]
  exact h₀.isNondegenerate.cutoffInterp_of_eq (f := id) h₀.compatibleAt hJ κ hκ h

/-- Where the weight is one, the Cayley cut-off is the target `J`. -/
@[simp]
theorem almostComplexStructureAt_cayleyCutoff_of_eq_one {x : M} (h : κ x = 1) :
    (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp).almostComplexStructureAt x = J x := by
  have hxW : x ∈ W := hsupp (TauCeti.preimage_one_subset_tsupport κ h)
  rw [almostComplexStructureAt_cayleyCutoff]
  exact h₀.isNondegenerate.cutoffInterp_of_eq_one (f := id) h₀.compatibleAt hJ κ hκ hxW h

/-- The Cayley cut-off is tamed by `σ`. -/
theorem tames_cayleyCutoff : σ.Tames (h₀.cayleyCutoff J hJ κ hκ hW hJs hκs hsupp) := by
  refine h₀.isNondegenerate.tames_iff.mpr fun x ↦ ?_
  rw [almostComplexStructureAt_cayleyCutoff]
  exact h₀.isNondegenerate.tames_cutoffInterp (f := id) h₀.compatibleAt hJ κ hκ x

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
