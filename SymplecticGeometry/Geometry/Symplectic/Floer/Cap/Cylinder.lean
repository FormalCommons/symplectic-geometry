/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.Cap.Area

/-!
# Smooth cylinders from curves and from smooth based caps

Three basic facts relating Tau Ceti's smooth cylinders (`TauCeti.IsSmoothCylinder`) and smooth
based caps (`TauCeti.Floer.IsSmoothBasedCap`), kept apart from the heavier theory that uses them
so that a user needs to import only Tau Ceti's two files where these notions live.

* `TauCeti.isSmoothCylinder_comp_fst`: for a smooth curve `ℓ`, the map `(s, t) ↦ ℓ s` is a smooth
  cylinder between loops that are constant at `ℓ 0` and at `ℓ 1`.
* `TauCeti.Floer.IsSmoothBasedCap.apply_one_eq`: a smooth based cap of a loop at `x` takes the
  value `x` on the whole line `s = 1`, by periodicity in `t`.
* `TauCeti.Floer.IsSmoothBasedCap.isSmoothCylinder`: a smooth based cap is a smooth cylinder from
  the periodic extension of its loop to the constant loop at its centre.

The cylinders are built with Tau Ceti's constructor `TauCeti.IsSmoothCylinder.mk`, and the
values on the line `s = 1` come from comparing the cap with the constant cap
(`TauCeti.Floer.IsSmoothBasedHomotopy.apply_one_eq_apply_zero`).
-/

public section

open Set
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **The cylinder of constant loops along a smooth curve.** For a smooth curve `ℓ : ℝ → M`, the
map `(s, t) ↦ ℓ s` is a smooth cylinder from a loop `γ₀` that is constant at `ℓ 0` to a loop `γ₁`
that is constant at `ℓ 1` on `[0, 1]`. -/
theorem isSmoothCylinder_comp_fst {ℓ : ℝ → M} (hℓ : ContMDiff 𝓘(ℝ) I ∞ ℓ) {γ₀ γ₁ : ℝ → M}
    (h₀ : ∀ t, ℓ 0 = γ₀ t) (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ℓ 1 = γ₁ t) :
    IsSmoothCylinder I γ₀ γ₁ (ℓ ∘ Prod.fst) :=
  IsSmoothCylinder.mk (hℓ.comp contDiff_fst.contMDiff) h₀ h₁ fun _ _ ↦ rfl

namespace Floer

/-- **A smooth based cap stays at its centre on the whole line `s = 1`.** For a smooth based cap
`u` of a loop at `x`, `u (1, t) = x` for every `t : ℝ`, not only for `t ∈ [0, 1]`, since `u` is
`1`-periodic in `t`. -/
theorem IsSmoothBasedCap.apply_one_eq {x : M} {γ : Ω M x} {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I γ u) (t : ℝ) : u (1, t) = x :=
  hu.apply_one_eq_apply_zero (isSmoothBasedCap_refl x) t

/-- **A smooth based cap is a smooth cylinder to the constant loop.** A smooth based cap `u` of a
loop `γ` at `x` is a smooth cylinder from the loop `t ↦ u (0, t)`, the periodic extension of `γ`,
to the constant loop at `x`. -/
theorem IsSmoothBasedCap.isSmoothCylinder {x : M} {γ : Ω M x} {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I γ u) : IsSmoothCylinder I (fun t ↦ u (0, t)) (fun _ ↦ x) u :=
  IsSmoothCylinder.mk hu.contMDiff (fun _ ↦ rfl)
    (fun t ht ↦ (hu.apply_one ⟨t, ht⟩).trans (Path.refl_apply _ _))
    (fun s hs ↦ (hu.apply_seam_one ⟨s, hs⟩).trans (hu.apply_seam ⟨s, hs⟩).symm)

end Floer

end TauCeti

end
