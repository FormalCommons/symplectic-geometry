/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupMap
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# The kernel condition for the pencil map of the blowup, away from the model

Let `c` be a blowup chart of `M` at `p₀`, `B` a finite set of points of `M` and
`π : B.complOpens → ℂℙ¹`. At a point `x` of the blowup off the exceptional divisor whose blowdown
`y` is not in `B`, the blowdown is a local diffeomorphism at `x`, and the pencil map
`Blowup.pencilMap c π g` is, near `x`, the map `π` read through it. So a two-form on the blowup
that is, at `x`, the pull-back of a two-form `σ` on `M` is nondegenerate on the kernel of the
derivative of the pencil map at `x` exactly when `σ` is nondegenerate on that of `π` at `y`.
Together with `Blowup.isRegularPoint_pencilMap_iff`, which compares the regular points of the two
maps there, this gives the kernel condition below.

For a Lefschetz pencil `π` with base locus `B`, normalized at a base point, and the form
`ω̃_{ψ,l,ε} = hψ.normalizedBlowupForm h` on the blowup, which is the pull-back of `σ` off the
image `K` of `closedNbhd 1 (l + ε)` under the lift of the ball embedding `ψ`, this gives the kernel
condition for the pencil map of the blowup at its regular points off `K`, off the base locus
`Blowup.blowdownPreimage c B` and off the exceptional divisor.

## Main results

* `SymplecticGeometry.Blowup.nondegenerate_restrict_ker_mfderiv_pencilMap_iff`: off the
  exceptional divisor and the preimage of `B`, a two-form that is the pull-back of `σ` at the
  point is nondegenerate on the kernel of the derivative of the pencil map exactly when `σ` is so
  on that of `π` at the blowdown.
* `SymplecticGeometry.IsLefschetzPencil.nondegenerate_restrict_ker_mfderiv_pencilMap`: for a
  Lefschetz pencil normalized at a base point, `ω̃_{ψ,l,ε}` is nondegenerate on the kernel of the
  derivative of the pencil map of the blowup at its regular points off `K`, off the base locus and
  off the exceptional divisor.

The transfer lifts the blowdown near `x` to a local diffeomorphism `f` into `B.complOpens`
(`IsLocalDiffeomorphAt.exists_subtypeVal_comp_eventuallyEq`), with which the pencil map agrees
near `x` as `π ∘ f` (`Blowup.pencilMap_eventuallyEq_comp_of_eventuallyEq`), and then applies
`TauCeti.SmoothTwoForm.nondegenerate_restrict_ker_mfderiv_iff_of_isLocalDiffeomorphAt`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 (Theorem 7.1.21) and the sketch of proof after Theorem 7.4.12.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti GluedAlong

namespace Blowup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T1Space M] {p₀ : M} {c : BlowupChart (n := 1) M p₀}
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 2 → ℂ) ∞ M)]
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {g : GL (Fin 2) ℂ} {x : Blowup c}

/-- Off the exceptional divisor and off the preimage of `B`, let the two-form `τ` on the blowup
be, at `x`, the pull-back of the two-form `σ` on `M` by the blowdown. Then `τ` is nondegenerate
on the kernel of the derivative of the pencil map of the blowup at `x` exactly when the
restriction of `σ` to `B.complOpens` is nondegenerate on the kernel of the derivative of `π` at
the blowdown of `x`. -/
theorem nondegenerate_restrict_ker_mfderiv_pencilMap_iff
    {τ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) (Blowup c)} {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M}
    (hτ : τ.val x = (SmoothForm.mpullback (blowdown c) (contMDiff_blowdown_real c) σ).val x)
    (hx : x ∉ exceptionalDivisor c) (hB : blowdown c x ∈ B.complOpens) :
    ((τ.bilinFormAt x).restrict
        (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (pencilMap c π g) x).ker).Nondegenerate ↔
      (((SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).bilinFormAt
          ⟨blowdown c x, hB⟩).restrict
        (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π ⟨blowdown c x, hB⟩).ker).Nondegenerate := by
  obtain ⟨f, hfd, hf⟩ :=
    (isLocalDiffeomorphAt_blowdown_real c hx).exists_subtypeVal_comp_eventuallyEq hB
  have hfx : f x = ⟨blowdown c x, hB⟩ := Subtype.ext hf.eq_of_nhds
  rw [← hfx]
  refine SmoothTwoForm.nondegenerate_restrict_ker_mfderiv_iff_of_isLocalDiffeomorphAt
    (I'' := 𝓘(ℝ, Fin 1 → ℂ)) (by simp) hfd (fun v w ↦ ?_)
    (pencilMap_eventuallyEq_comp_of_eventuallyEq hx hf)
  rw [SmoothForm.eval₂_mpullback_mfderiv_of_comp_eventuallyEq contMDiff_subtypeVal σ
    (hfd.contMDiffAt.mdifferentiableAt (by simp)) hf, SmoothBundleForm.eval₂_apply, hτ,
    ← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback]

end Blowup

namespace IsLefschetzPencil

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {b : M} {δ : ℝ}
  {ψ₀ : StdSpace (Fin 2) → M} {hN : IsNormalizedAt σ J b δ ψ₀} {ψ : StdSpace (Fin 2) → M}
  {r l ε : ℝ}

/-- **The kernel condition for the pencil of the blowup, away from the model.** Let `π` be a
Lefschetz pencil for `(σ, J)` with base locus `B`, `hN` a normalization of `(σ, J)` at `b`, and
`ψ` a normalized ball embedding for it, with lift `ψ̃ = hψ.ballLiftPartialDiffeomorph`. At a point
`x` of the blowup off `ψ̃ '' closedNbhd 1 (l + ε)`, off the base locus
`Blowup.blowdownPreimage hN.blowupChart B` and off the exceptional divisor, which is a regular
point of the pencil map of the blowup, the blowup form `hψ.normalizedBlowupForm h` is
nondegenerate on the kernel of the derivative of the pencil map. -/
theorem nondegenerate_restrict_ker_mfderiv_pencilMap (hP : IsLefschetzPencil σ J B π)
    (hψ : IsNormalizedBallEmbedding hN ψ r l ε) (h : ℝ → ℝ) (g : GL (Fin 2) ℂ)
    {x : Blowup hN.blowupChart}
    (hxK : x ∉ hψ.ballLiftPartialDiffeomorph '' BlowupModel.closedNbhd 1 (l + ε))
    (hxB : x ∉ Blowup.blowdownPreimage hN.blowupChart B)
    (hxD : x ∉ Blowup.exceptionalDivisor hN.blowupChart)
    (hreg : IsRegularPoint 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      (Blowup.pencilMap hN.blowupChart π g) x) :
    (((hψ.normalizedBlowupForm h).bilinFormAt x).restrict
        (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
          (Blowup.pencilMap hN.blowupChart π g) x).ker).Nondegenerate := by
  have hB : Blowup.blowdown hN.blowupChart x ∈ B.complOpens :=
    Finset.mem_complOpens.2 fun h ↦ hxB (Blowup.mem_blowdownPreimage.2
      ⟨h, by rwa [Ne, Blowup.blowdown_eq_center_iff]⟩)
  rw [Blowup.nondegenerate_restrict_ker_mfderiv_pencilMap_iff
    (hψ.normalizedBlowupForm_eq_on_compl x hxK) hxD hB]
  exact hP.isLefschetzFibration.isNondegenerate_ker _
    ((Blowup.isRegularPoint_pencilMap_iff hxD hB).1 hreg)

end IsLefschetzPencil

end SymplecticGeometry

end
