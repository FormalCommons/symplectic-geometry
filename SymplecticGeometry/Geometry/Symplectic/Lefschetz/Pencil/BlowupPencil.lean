/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupMap
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupBase
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupCritical
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupKernel
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold

/-!
# The Lefschetz pencil on the blowup at one normalized base point

Let `π` be a Lefschetz pencil on `M` for `(σ, J)`, with base locus `B`, and let `hN` be a
normalization of `(σ, J)` at `b`, with blowup chart `c = hN.blowupChart`, such that `π` is
`x ↦ g • [c x]` on the source of `c` off `b`. Let `ψ` be a normalized ball embedding for `hN`,
of weight `l` and width `ε`, pseudoholomorphic on the closed ball of radius `l + ε` and mapping it
into `ψ₀ '' ball 0 δ`. Then the pencil map `Blowup.pencilMap c π g` of the blowup, restricted to
the complement of `Blowup.blowdownPreimage c B`, is a Lefschetz pencil for the blowup form
`hψ.normalizedBlowupForm h` and the almost complex blowup of `J`.

The proof applies `SymplecticGeometry.IsLefschetzPencil.of_isLefschetzChart`, with the critical
set of the pencil map of the blowup as the set of points where Lefschetz charts are given:

* tameness is `SymplecticGeometry.IsNormalizedBallEmbedding.compatible_normalizedBlowupForm`;
* smoothness is `SymplecticGeometry.Blowup.contMDiffAt_pencilMap`;
* the Lefschetz charts and the injectivity on critical points come from those of `π`
  (`SymplecticGeometry.Blowup.exists_isLefschetzChart_pencilMap`,
  `SymplecticGeometry.Blowup.injOn_pencilMap_criticalSet`), as the critical points are off the
  exceptional divisor;
* the kernel condition holds on the part of the blowup that comes from the model because the
  pencil map is pseudoholomorphic there (`SymplecticGeometry.Blowup.isPseudoholomorphicAt_pencilMap`
  with `TauCeti.SmoothTwoForm.Tames.nondegenerate_restrict_ker_mfderiv`), and elsewhere because
  the form is the pull-back of `σ`
  (`SymplecticGeometry.IsLefschetzPencil.nondegenerate_restrict_ker_mfderiv_pencilMap`); the
  inclusion of `ψ` into `ψ₀ '' ball 0 δ` makes the region where the form differs from that
  pull-back lie in the model part;
* the charts at the base points are `SymplecticGeometry.IsLefschetzPencil.exists_chart_blowup`.

That the blowdown matches the critical points of the two pencils is
`SymplecticGeometry.Blowup.bijOn_blowdown_criticalSet_pencilMap`.

## Main results

* `SymplecticGeometry.IsLefschetzPencil.blowup`: the pencil map of the blowup at one normalized
  base point is a Lefschetz pencil for the blowup form and the almost complex blowup.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 (Theorem 7.1.21) and the sketch of proof after Theorem 7.4.12.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti GluedAlong

namespace IsLefschetzPencil

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {b : M} {δ : ℝ}
  {ψ₀ : StdSpace (Fin 2) → M} {hN : IsNormalizedAt σ J b δ ψ₀} {ψ : StdSpace (Fin 2) → M}
  {r l ε : ℝ} {g : GL (Fin 2) ℂ} {h : ℝ → ℝ}

/-- **The blowup at one normalized base point carries a Lefschetz pencil.** Let `π` be a
Lefschetz pencil for `(σ, J)` with base locus `B`, and `hN` a normalization of `(σ, J)` at `b`
with blowup chart `c`, such that `π` is `x ↦ g • [c x]` on the source of `c` off `b`. Let `ψ` be
a normalized ball embedding for `hN` of weight `l` and width `ε`, pseudoholomorphic from the
standard structure to `J` on the closed ball of radius `l + ε`, which it maps into
`ψ₀ '' ball 0 δ`, and let `h` be a blowup profile. Then the pencil map
`Blowup.pencilMap c π g`, on the complement of `Blowup.blowdownPreimage c B`, is a Lefschetz
pencil with base locus `Blowup.blowdownPreimage c B` for the blowup form
`hψ.normalizedBlowupForm h` and the almost complex blowup of `J`. -/
theorem blowup (hP : IsLefschetzPencil σ J B π)
    (hπ : ∀ x : B.complOpens, (x : M) ∈ hN.blowupChart.source → ∀ hx : hN.blowupChart x ≠ 0,
      π x = g • Projectivization.mk ℂ (hN.blowupChart x) hx)
    (hψ : IsNormalizedBallEmbedding hN ψ r l ε) (hh : BlowupModel.IsBlowupProfile l ε h)
    (hJψ : ∀ z ∈ closedBall (0 : StdSpace (Fin 2)) (l + ε),
      IsPseudoholomorphicAt (stdComplexStructure (Fin 2)).constSmooth J ψ z)
    (hsub : ψ '' closedBall 0 (l + ε) ⊆ ψ₀ '' ball 0 δ) :
    IsLefschetzPencil (hψ.normalizedBlowupForm h)
      (Blowup.almostComplexStructure hN.blowupChart J hN.blowupChart_isHolomorphic)
      (Blowup.blowdownPreimage hN.blowupChart B)
      (fun x ↦ Blowup.pencilMap hN.blowupChart π g x) := by
  have hω := (hψ.compatible_normalizedBlowupForm hh hJψ).tames
  have hK := hψ.ballLiftPartialDiffeomorph_image_closedNbhd_subset_range_inr
    hψ.weight_add_width_lt hsub
  -- The exceptional divisor lies in the part of the blowup that comes from the model.
  have hD {x : Blowup hN.blowupChart}
      (hr : x ∉ range (inr (Blowup.gluingHomeomorph hN.blowupChart))) :
      x ∉ Blowup.exceptionalDivisor hN.blowupChart := fun hx ↦ hr (by
    obtain ⟨y, -, rfl⟩ := (Blowup.mem_exceptionalDivisor_iff _).1 hx
    exact mem_range_self y)
  refine IsLefschetzPencil.of_isLefschetzChart
    (A := criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (Blowup.pencilMap hN.blowupChart π g)) hω
    (fun x hx ↦ Blowup.contMDiffAt_pencilMap hP.isLefschetzFibration.contMDiff hπ hx)
    (fun a ha haB ↦ ?_) (Blowup.injOn_pencilMap_criticalSet hπ
      hP.isLefschetzFibration.injOn_criticalPoints)
    (fun x _ hx ↦ not_not.1 (mt mem_criticalSet_iff.2 hx)) (fun x hxB hx ↦ ?_)
    (fun b hb ↦ hP.exists_chart_blowup hN.blowupChart_isHolomorphic g hb)
  · have haD := Blowup.notMem_exceptionalDivisor_of_mem_criticalSet_pencilMap hπ ha
    obtain ⟨φ, i, hφ, -⟩ := Blowup.exists_isLefschetzChart_pencilMap J
      hN.blowupChart_isHolomorphic hP.isLefschetzFibration haD
      ((Blowup.blowdown_mem_complOpens_iff haD).2 haB) ha
    exact ⟨φ, i, hφ⟩
  · have hreg := not_not.1 (mt mem_criticalSet_iff.2 hx)
    by_cases hr : x ∈ range (inr (Blowup.gluingHomeomorph hN.blowupChart))
    · exact hω.nondegenerate_restrict_ker_mfderiv
        (Blowup.isPseudoholomorphicAt_pencilMap J hN.blowupChart_isHolomorphic hπ hr)
    · exact hP.nondegenerate_restrict_ker_mfderiv_pencilMap hψ h g (fun hxK ↦ hr (hK hxK)) hxB
        (hD hr) hreg

end IsLefschetzPencil

end SymplecticGeometry

end
