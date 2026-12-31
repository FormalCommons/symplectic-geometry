/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Cover
public import SymplecticGeometry.Data.Set.UnionLift
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.LocalInverse
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Maps on the smoothed tree from maps off the necks

Let `C : TreeCurve L` be a tree of spheres whose radii `r` fit the necks
(`TreeCurve.NeckDiscs`), and let `Φ` be a map on the normalization `Σ _ : C.V, OnePoint ℂ` of `C`
that takes the same value at two points off the necks whenever `TreeCurve.smoothingIncl` sends
them to the same point of the glued curve of the smoothed tree `C.smoothing τ h hy`; by
`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff` these are the points that the plumbing
identifies. This file turns `Φ` into a map `TreeCurve.NeckDiscs.smoothingLift` on that glued
curve, as in the construction of maps on smoothed nodal curves in McDuff–Salamon's Appendix D and
Pardon's §C.1.

Every point of the glued curve is the image of a point off the necks
(`TreeCurve.NeckDiscs.surjective_domRestrict_smoothingIncl`), and the lift takes at a point the
value of `Φ` at a chosen such preimage: it is `Set.liftCoverRange` for the single map `Φ` along
the restriction of `TreeCurve.smoothingIncl` to the points off the necks. It sends the image of a
point `p` off the necks to `Φ p` (`TreeCurve.NeckDiscs.smoothingLift_smoothingIncl`), and is the
only map that does (`TreeCurve.NeckDiscs.eq_smoothingLift`).

Its regularity comes from the holomorphic local inverses of `TreeCurve.smoothingIncl`
(`TreeCurve.NeckDiscs.exists_contMDiff_eventually_mem_offNecks_smoothingIncl_eq`): near each point
`x` of the normalization of the smoothed tree, the lift composed with the quotient map is `Φ`
composed with a holomorphic map into the points off the necks. So that composite is `C^n`
everywhere when `Φ` is `C^n` on the points off the necks
(`TreeCurve.NeckDiscs.contMDiff_smoothingLift_quotient_mk`), and `C^n` at each point that is not
a flag point of the smoothed tree when `Φ` is `C^n` on the points off the necks that are not flag
points of a node with `τ f = 0`
(`TreeCurve.NeckDiscs.contMDiffAt_smoothingLift_quotient_mk_of_notMem_flagPointSet`). The lift
is continuous when `Φ` is continuous on the points off the necks
(`TreeCurve.NeckDiscs.continuous_smoothingLift`), since the glued curve carries the quotient
topology. Smoothness is stated on the normalization of the smoothed tree, for a field `𝕜` over
which `ℂ` is a normed algebra: `𝕜 = ℝ` for smooth maps into a real manifold, `𝕜 = ℂ` for
holomorphic ones.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.smoothingLift`: the map on the glued curve
  of the smoothed tree given by a map off the necks.

## Main results

* `TreeCurve.NeckDiscs.smoothingLift_smoothingIncl`: it sends the image of a point `p` off the
  necks to `Φ p`.
* `TreeCurve.NeckDiscs.eq_smoothingLift`: it is the only map that does.
* `TreeCurve.NeckDiscs.continuous_smoothingLift`: it is continuous when `Φ` is continuous off the
  necks.
* `TreeCurve.NeckDiscs.contMDiff_smoothingLift_quotient_mk`: on the normalization of the smoothed
  tree it is `C^n` when `Φ` is `C^n` off the necks.
* `TreeCurve.NeckDiscs.continuousAt_smoothingLift_quotient_mk`,
  `TreeCurve.NeckDiscs.contMDiffAt_smoothingLift_quotient_mk`: on the normalization of the
  smoothed tree it is continuous, or `C^n`, at a point where `Φ` is so at each preimage off the
  necks.
* `TreeCurve.NeckDiscs.contMDiffAt_smoothingLift_quotient_mk_of_notMem_flagPointSet`: away from
  the flag points of the smoothed tree it is `C^n` when `Φ` is `C^n` off the necks and off the
  flag points of the nodes with `τ f = 0`.

All names above are in the namespace `SymplecticGeometry.StableCurve`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L} {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ} {r : C.Flag → ℝ} {M : Type*}

namespace NeckDiscs

variable (hr : C.NeckDiscs Z y τ r) (h : ∃ r, C.NeckDiscs Z y τ r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (Φ : (Σ _ : C.V, OnePoint ℂ) → M)

/-- **The map on the smoothed tree given by a map off the necks.** If the radii `r` fit the necks,
the map on the glued curve of `C.smoothing τ h hy` that takes at a point the value of `Φ` at a
point off the necks that `TreeCurve.smoothingIncl` sends there: the map that `Set.liftCoverRange`
glues from the single map `Φ` along the restriction of `TreeCurve.smoothingIncl` to the points
off the necks. When `Φ` takes the same value at two points off the necks with the same image, it
sends the image of each point `p` off the necks to `Φ p`
(`TreeCurve.NeckDiscs.smoothingLift_smoothingIncl`). -/
noncomputable def smoothingLift : GluedCurve (C.smoothing τ h hy).data → M :=
  Set.liftCoverRange (fun _ : Unit ↦ (C.offNecks Z τ r).domRestrict (C.smoothingIncl τ h hy))
    (fun _ ↦ (C.offNecks Z τ r).domRestrict Φ)
    (by rw [Set.iUnion_const]; exact hr.surjective_domRestrict_smoothingIncl.range_eq)

theorem smoothingLift_def :
    hr.smoothingLift h hy Φ =
      Set.liftCoverRange
        (fun _ : Unit ↦ (C.offNecks Z τ r).domRestrict (C.smoothingIncl τ h hy))
        (fun _ ↦ (C.offNecks Z τ r).domRestrict Φ)
        (by rw [Set.iUnion_const]; exact hr.surjective_domRestrict_smoothingIncl.range_eq) :=
  (rfl)

variable {hr h hy Φ}
  (hΦ : ∀ p ∈ C.offNecks Z τ r, ∀ q ∈ C.offNecks Z τ r,
    C.smoothingIncl τ h hy p = C.smoothingIncl τ h hy q → Φ p = Φ q)

include hΦ

/-- **The lift sends the image of a point off the necks to its value.** If `Φ` takes the same
value at two points off the necks with the same image in the glued curve of the smoothed tree,
the lift sends the image of a point `p` off the necks to `Φ p`. -/
theorem smoothingLift_smoothingIncl {p : Σ _ : C.V, OnePoint ℂ} (hp : p ∈ C.offNecks Z τ r) :
    hr.smoothingLift h hy Φ (C.smoothingIncl τ h hy p) = Φ p := by
  rw [smoothingLift_def]
  refine Set.liftCoverRange_apply (X := fun _ : Unit ↦ C.offNecks Z τ r) _ ?_ () ⟨p, hp⟩
  rintro - - ⟨x, hx⟩ ⟨x', hx'⟩ e
  exact hΦ x hx x' hx' e

/-- **Uniqueness of the lift.** If `Φ` takes the same value at two points off the necks with the
same image in the glued curve of the smoothed tree, a map on that glued curve that sends the
image of each point `p` off the necks to `Φ p` is the lift. -/
theorem eq_smoothingLift {u : GluedCurve (C.smoothing τ h hy).data → M}
    (hu : ∀ p ∈ C.offNecks Z τ r, u (C.smoothingIncl τ h hy p) = Φ p) :
    u = hr.smoothingLift h hy Φ := by
  rw [smoothingLift_def]
  refine Set.eq_liftCoverRange _ ?_ ?_
  · rintro - - ⟨x, hx⟩ ⟨x', hx'⟩ e
    exact hΦ x hx x' hx' e
  · rintro - ⟨x, hx⟩
    exact hu x hx

/-- **The lift through a local inverse.** Near a point `x` of the normalization of the smoothed
tree, the lift composed with the quotient map is `Φ ∘ g`, for a map `g` that near `x` takes values
off the necks and is a right inverse of `TreeCurve.smoothingIncl` over the quotient map. -/
theorem smoothingLift_quotient_mk_eventuallyEq
    {g : (Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ) → Σ _ : C.V, OnePoint ℂ}
    {x : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ}
    (hg : ∀ᶠ x' in 𝓝 x, g x' ∈ C.offNecks Z τ r ∧
      C.smoothingIncl τ h hy (g x') = Quotient.mk _ x') :
    (fun x' ↦ hr.smoothingLift h hy Φ (Quotient.mk _ x')) =ᶠ[𝓝 x] Φ ∘ g := by
  filter_upwards [hg] with x' hx'
  rw [Function.comp_apply, ← hx'.2, smoothingLift_smoothingIncl hΦ hx'.1]

/-- **The lift is continuous at a point where `Φ` is continuous at its preimages.** If `Φ` takes
the same value at two points off the necks with the same image in the glued curve of the smoothed
tree, and is continuous at each point off the necks that `TreeCurve.smoothingIncl` sends to the
class of `x`, the lift composed with the quotient map is continuous at `x`. -/
theorem continuousAt_smoothingLift_quotient_mk [TopologicalSpace M]
    {x : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ}
    (hc : ∀ p ∈ C.offNecks Z τ r, C.smoothingIncl τ h hy p = Quotient.mk _ x → ContinuousAt Φ p) :
    ContinuousAt (fun x' ↦ hr.smoothingLift h hy Φ (Quotient.mk _ x')) x := by
  obtain ⟨g, hgc, -, hev⟩ := hr.exists_contMDiff_eventually_mem_offNecks_smoothingIncl_eq x
  have hgx := hev.self_of_nhds
  exact ((hc _ hgx.1 hgx.2).comp hgc.continuous.continuousAt).congr
    (smoothingLift_quotient_mk_eventuallyEq hΦ hev).symm

/-- **The lift is continuous** when `Φ` is continuous on the points off the necks and takes the
same value at two points off the necks with the same image in the glued curve of the smoothed
tree. -/
theorem continuous_smoothingLift [TopologicalSpace M] (hc : ContinuousOn Φ (C.offNecks Z τ r)) :
    Continuous (hr.smoothingLift h hy Φ) := by
  rw [isQuotientMap_quotient_mk'.continuous_iff, continuous_iff_continuousAt]
  exact fun _ ↦ continuousAt_smoothingLift_quotient_mk hΦ fun p hp _ ↦
    (hc p hp).continuousAt ((C.isOpen_offNecks τ r hr.det_ne_zero hr.pos).mem_nhds hp)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- **The lift is `C^n` where `Φ` is `C^n` along a holomorphic local inverse.** Let `g` be a
holomorphic map from the normalization of the smoothed tree that near `x` takes values off the
necks and is a right inverse of `TreeCurve.smoothingIncl` over the quotient map. If `Φ` is `C^n`
at `g x`, the lift composed with the quotient map is `C^n` at `x`. -/
theorem contMDiffAt_smoothingLift_quotient_mk_of_eventually
    {g : (Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ) → Σ _ : C.V, OnePoint ℂ}
    (hgc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g) {x : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ}
    (hev : ∀ᶠ x' in 𝓝 x, g x' ∈ C.offNecks Z τ r ∧
      C.smoothingIncl τ h hy (g x') = Quotient.mk _ x')
    (hs : ContMDiffAt 𝓘(𝕜, ℂ) I n Φ (g x)) :
    ContMDiffAt 𝓘(𝕜, ℂ) I n (fun x' ↦ hr.smoothingLift h hy Φ (Quotient.mk _ x')) x := by
  -- A holomorphic map is `C^n` over `𝕜`.
  have hg : ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n g := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((hgc.mdifferentiable (by simp)).contMDiff (n := n)).restrictScalars 𝕜
  exact (hs.comp x (hg x)).congr_of_eventuallyEq (smoothingLift_quotient_mk_eventuallyEq hΦ hev)

/-- **The lift is `C^n` at a point where `Φ` is `C^n` at its preimages.** If `Φ` takes the same
value at two points off the necks with the same image in the glued curve of the smoothed tree, and
is `C^n` at each point off the necks that `TreeCurve.smoothingIncl` sends to the class of `x`, the
lift composed with the quotient map is `C^n` at `x`. -/
theorem contMDiffAt_smoothingLift_quotient_mk {x : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ}
    (hs : ∀ p ∈ C.offNecks Z τ r, C.smoothingIncl τ h hy p = Quotient.mk _ x →
      ContMDiffAt 𝓘(𝕜, ℂ) I n Φ p) :
    ContMDiffAt 𝓘(𝕜, ℂ) I n (fun x' ↦ hr.smoothingLift h hy Φ (Quotient.mk _ x')) x := by
  obtain ⟨g, hgc, -, hev⟩ := hr.exists_contMDiff_eventually_mem_offNecks_smoothingIncl_eq x
  have hgx := hev.self_of_nhds
  exact contMDiffAt_smoothingLift_quotient_mk_of_eventually hΦ hgc hev (hs _ hgx.1 hgx.2)

/-- **The lift is `C^n` on the normalization of the smoothed tree** when `Φ` is `C^n` on the
points off the necks and takes the same value at two points off the necks with the same image in
the glued curve: the lift composed with the quotient map from the normalization of the smoothed
tree is `C^n`. -/
theorem contMDiff_smoothingLift_quotient_mk
    (hs : ContMDiffOn 𝓘(𝕜, ℂ) I n Φ (C.offNecks Z τ r)) :
    ContMDiff 𝓘(𝕜, ℂ) I n (fun x' ↦ hr.smoothingLift h hy Φ (Quotient.mk _ x')) :=
  fun _ ↦ contMDiffAt_smoothingLift_quotient_mk hΦ fun p hp _ ↦
    (hs p hp).contMDiffAt ((C.isOpen_offNecks τ r hr.det_ne_zero hr.pos).mem_nhds hp)

/-- **Off the flag points, the lift is `C^n` where `Φ` is `C^n` off the necks and off the flag
points of the nodes with `τ f = 0`.** If no flag vector `y (.inl e)` vanishes, `Φ` takes the same
value at two points off the necks with the same image in the glued curve of the smoothed tree,
and `Φ` is `C^n` on the points off the necks that are not flag points of a node with `τ f = 0`,
then the lift composed with the quotient map from the normalization of the smoothed tree is `C^n`
at every point that is not a flag point of the smoothed tree. -/
theorem contMDiffAt_smoothingLift_quotient_mk_of_notMem_flagPointSet
    (hy0 : ∀ e, y (.inl e) ≠ 0)
    (hs : ContMDiffOn 𝓘(𝕜, ℂ) I n Φ (C.offNecks Z τ r \ C.zeroFlagPoints y τ))
    {x : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ}
    (hx : x ∉ flagPointSet (C.smoothing τ h hy).data) :
    ContMDiffAt 𝓘(𝕜, ℂ) I n (fun x' ↦ hr.smoothingLift h hy Φ (Quotient.mk _ x')) x := by
  obtain ⟨g, hgc, hev⟩ := hr.exists_contMDiff_eventually_smoothingIncl_eq hy0 hx
  have hgx := hev.self_of_nhds.1
  exact contMDiffAt_smoothingLift_quotient_mk_of_eventually hΦ hgc
    (hev.mono fun _ hx' ↦ ⟨hx'.1.1, hx'.2⟩)
    ((hs _ hgx).contMDiffAt ((C.isOpen_offNecks_diff_zeroFlagPoints y τ r hr.det_ne_zero
      hr.pos).mem_nhds hgx))

end NeckDiscs

end TreeCurve

end SymplecticGeometry.StableCurve

end
