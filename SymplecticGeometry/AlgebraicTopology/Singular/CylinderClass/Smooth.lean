/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Geometry.Manifold.SmoothApprox.SeamedPath

/-!
# Smooth representatives of classes of cylinders

Let `x y : C(AddCircle 1, M)` be two loops of a Hausdorff boundaryless manifold `M` modelled on a
finite-dimensional space whose periodic extensions `t ↦ x t`, `t ↦ y t` to `ℝ` are smooth. This
file shows that every class `c : SymplecticGeometry.CylinderClass x y` of cylinders from `x` to
`y` is the class of a cylinder `w` that is the restriction of a smooth cylinder in the sense of
Tau Ceti, `TauCeti.IsSmoothCylinder I (fun t ↦ x t) (fun t ↦ y t) u`, through
`w (s, t) = u (s, t)` for `s ∈ [0, 1]` and `t : ℝ`
(`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`). Tau Ceti's cylinders run from their
first loop at `s = 0` to their second at `s = 1`, as homotopies do, so `u` runs from `x` to `y`.

Read as a path of free loops, a homotopy joining `x` to `y` becomes a path of `id`-seamed paths
(`TauCeti.SeamedPath.reflFreeLoopHomeomorph` after `AddCircle.freeLoopHomeomorphCircle`). Tau Ceti's
smoothing of paths of seamed paths, `TauCeti.exists_contMDiff_seamed_homotopic`, replaces such a
path by the path of a smooth map `u` of the plane, periodic in its second variable, homotopic to
it relative to its ends. Read back as cylinders, that homotopy is one relative to the two ends
`{0, 1} × AddCircle 1` (`ContinuousMap.Homotopy.Homotopic.of_continuous`), so the two cylinders
have one class (`SymplecticGeometry.CylinderClass.mk_eq_mk_of_homotopic`). The argument follows
Tau Ceti's `TauCeti.Floer.IsSmoothReferenceCylinder.exists_seamedPath_homotopic`, which does the
same for its reference cylinders of seamed paths.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CylinderClass

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {x y : C(AddCircle (1 : ℝ), M)}

/-- **Smooth representatives of classes of cylinders.** Take two loops `x`, `y` of a Hausdorff
boundaryless manifold modelled on a finite-dimensional space, whose periodic extensions
`t ↦ x t` and `t ↦ y t` to `ℝ` are smooth. Every class of cylinders from `x` to `y` is the class
of a cylinder `w` that is the restriction of a smooth cylinder `u` from `t ↦ x t` to `t ↦ y t`
(`TauCeti.IsSmoothCylinder`): `w (s, t) = u (s, t)` for `s ∈ [0, 1]` and `t : ℝ`. -/
theorem exists_isSmoothCylinder (hx : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ x t)
    (hy : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ y t) (c : CylinderClass x y) :
    ∃ (u : ℝ × ℝ → M) (w : ContinuousMap.Homotopy x y),
      IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u ∧
        (∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t)) ∧ mk w = c := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  -- Free loops on `AddCircle 1` are the seamed paths of the identity.
  let e : C(AddCircle (1 : ℝ), M) ≃ₜ SeamedPath ⇑(Homeomorph.refl M) :=
    (AddCircle.freeLoopHomeomorphCircle M).trans (SeamedPath.reflFreeLoopHomeomorph M).symm
  have he (γ : C(AddCircle (1 : ℝ), M)) (t : unitInterval) : (e γ).val t = γ (t : ℝ) := by
    simp [e]
  have he' (γ : SeamedPath ⇑(Homeomorph.refl M)) (t : unitInterval) :
      e.symm γ (t : ℝ) = γ.val t := by
    rw [← he, Homeomorph.apply_symm_apply]
  have hper (γ : C(AddCircle (1 : ℝ), M)) (t : ℝ) :
      γ ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = Homeomorph.refl M (γ t) := by
    simp
  -- The cylinder `w` as a path of seamed paths, and its smoothing.
  let P : Path (e x) (e y) := (ContinuousMap.Homotopy.equivPath w).map e.continuous
  obtain ⟨u, hu, hu₁, hu₀, hu₁', P', hP', hPP⟩ :=
    exists_contMDiff_seamed_homotopic (n := ⊤) contMDiff_id contMDiff_id hx (hper x) (he x)
      hy (hper y) (he y) P
  -- The smooth cylinder read on `unitInterval × AddCircle 1`.
  let w' : ContinuousMap.Homotopy x y := ContinuousMap.Homotopy.equivPath.symm
    ((P'.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm)
  have hw'e (q : unitInterval × AddCircle (1 : ℝ)) : w' q = e.symm (P' q.1) q.2 := by
    simp [w']
  have hw' (s : unitInterval) (t : ℝ) : w' (s, t) = u (s, t) :=
    (Homeomorph.refl M).injective.eq_of_apply_add_one (g₁ := fun t : ℝ ↦ w' (s, t))
      (g₂ := fun t : ℝ ↦ u (s, t)) (fun t ↦ by simp) (fun t ↦ hu₁ (s, t))
      (fun t ↦ (hw'e _).trans ((he' _ t).trans (hP' s t))) t
  refine ⟨u, w', IsSmoothCylinder.mk hu hu₀ (fun t _ ↦ hu₁' t)
    (fun s _ ↦ by simpa using hu₁ (s, 0)), hw', ?_⟩
  -- The homotopy from `P'` to `P` is one of cylinders relative to their ends.
  obtain ⟨F⟩ := hPP
  refine mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.of_continuous
    (fun q : unitInterval × unitInterval × AddCircle (1 : ℝ) ↦ e.symm (F (q.2.1, q.1)) q.2.2)
    ?_ ?_ ?_ ?_ ?_)
  · exact continuous_eval.comp ((e.symm.continuous.comp (F.continuous.comp
      (continuous_snd.fst.prodMk continuous_fst))).prodMk continuous_snd.snd)
  · intro a θ
    simp only [Path.Homotopy.source, Homeomorph.symm_apply_apply]
  · intro a θ
    simp only [Path.Homotopy.target, Homeomorph.symm_apply_apply]
  · intro s θ
    simp [hw'e]
  · intro s θ
    simp [P]

end CylinderClass

end SymplecticGeometry

end
