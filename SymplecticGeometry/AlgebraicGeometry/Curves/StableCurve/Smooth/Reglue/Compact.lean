/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Separated
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Continuous
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Thick
import SymplecticGeometry.Analysis.Normed.Group.Pi

/-!
# The image of the regluing with an extra point is compact

Let `C` be a stable tree of spheres with invertible matrices `Z e` of Möbius coordinates at the
branches and separated branch coordinates (`TreeCurve.BranchCoordsSeparated`). This file shows
that for `((σ, τ), x)` near `((0, 0), x₀)` the set of the points
`C.reglueMove hC y Z σ τ x v w` of the universal curve `Moduli (Option (K ⊕ M))`, over every
component `v` and every nonzero `w` of the plumbed domain `TreeCurve.regluePlumbedDomain` of
`(σ, τ)` on `v`, is compact (`TreeCurve.eventually_isCompact_iUnion_image_reglueMove`).

The argument has two steps.

* The image of the nonzero points of the plumbed domains is that of the nonzero points of the
  thick domains `TreeCurve.reglueThickDomain`. A point of the plumbed domain outside the thick
  domain is related by the plumbing to a point of the thick domain of the other side of a node
  (`TreeCurve.eventually_exists_regluePlumbingRel_of_notMem_reglueThickDomain`), and related
  points have the same image (`TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel`).
  Conversely, the nonzero points of the thick domain lie in the plumbed domain once `‖τ f‖ < 1`
  (`TreeCurve.mem_regluePlumbedDomain_of_mem_reglueThickDomain_of_ne_zero`).
* Neither the regluing nor the thick domain changes when `w` is multiplied by a nonzero number
  (`TreeCurve.reglueMove_smul`, `TreeCurve.smul_mem_reglueThickDomain`), so that image is the
  image of the unit vectors of the thick domains (`TreeCurve.exists_mem_sphere_reglueMove_eq`).
  These form a closed subset of the unit sphere (`TreeCurve.isClosed_setOf_mem_reglueThickDomain`),
  hence a compact set, on which the regluing is continuous
  (`TreeCurve.eventually_forall_continuousWithinAt_reglueMove`); there are finitely many
  components.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_isCompact_iUnion_image_reglueMove`: near
  `((0, 0), x₀)`, the image of the nonzero points of the plumbed domains under the regluing with
  an extra point is compact.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Filter Topology Metric TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (C : TreeCurve (K ⊕ M)) {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {v : C.V}
  {w : Fin 2 → ℂ}

/-- **The regluing with an extra point at a nonzero point of the thick domain is its value at a
unit vector of the thick domain.** For `w ≠ 0` in the thick domain of `(σ, τ)` on `v`, the unit
vector `‖w‖⁻¹ • w` lies in the thick domain and has the same image under the regluing. -/
theorem exists_mem_sphere_reglueMove_eq (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (hw : w ≠ 0) (hwT : w ∈ C.reglueThickDomain Z σ τ v) :
    ∃ u ∈ sphere (0 : Fin 2 → ℂ) 1, u ∈ C.reglueThickDomain Z σ τ v ∧
      C.reglueMove hC y Z σ τ x v u = C.reglueMove hC y Z σ τ x v w :=
  ⟨(‖w‖ : ℂ)⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw),
    C.smul_mem_reglueThickDomain _ hwT, C.reglueMove_smul hC y Z σ τ x v w (by simpa using hw)⟩

variable (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The image of the regluing with an extra point is compact.** Let `C` be stable, let the
matrices `Z e` be invertible and the branch coordinates separated
(`TreeCurve.BranchCoordsSeparated`), and let `y` be homogeneous coordinates of the special points
as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special
points of `C` (`hyC`). Then for `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`,
the set of the points `C.reglueMove hC y Z σ τ x v w`, over all components `v` and all `w ≠ 0` in
the plumbed domain of `(σ, τ)` on `v`, is compact. -/
theorem eventually_isCompact_iUnion_image_reglueMove (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      IsCompact (⋃ v, C.reglueMove hC y Z p.1.1 p.1.2 p.2 v ''
        {w | w ≠ 0 ∧ w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v}) := by
  have hτ : ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), ∀ f, ‖p.2 f‖ < 1 :=
    (continuous_snd.tendsto (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ))).eventually
      (Pi.eventually_forall_norm_lt one_pos)
  filter_upwards [(continuous_fst.tendsto _).eventually hτ, (continuous_fst.tendsto _).eventually
      (C.eventually_exists_regluePlumbingRel_of_notMem_reglueThickDomain hdet hsep),
    C.eventually_reglueMove_eq_of_regluePlumbingRel y hy hZ hC hdet hyC hsep,
    C.eventually_forall_continuousWithinAt_reglueMove y hy hZ hC hdet hyC]
    with p hτ hT hrel hcont
  -- The image of the plumbed domains is that of the unit vectors of the thick domains.
  have heq : ⋃ v, C.reglueMove hC y Z p.1.1 p.1.2 p.2 v ''
      {w | w ≠ 0 ∧ w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v} =
      ⋃ v, C.reglueMove hC y Z p.1.1 p.1.2 p.2 v ''
        (sphere 0 1 ∩ C.reglueThickDomain Z p.1.1 p.1.2 v) := by
    refine Subset.antisymm (iUnion_subset fun v ↦ ?_) (iUnion_subset fun v ↦ ?_)
    · rintro _ ⟨w, ⟨hw, hwP⟩, rfl⟩
      by_cases hwT : w ∈ C.reglueThickDomain Z p.1.1 p.1.2 v
      · obtain ⟨u, hu, huT, hu'⟩ := C.exists_mem_sphere_reglueMove_eq (x := p.2) hC y hw hwT
        exact mem_iUnion.2 ⟨v, u, ⟨hu, huT⟩, hu'⟩
      · -- A point outside the thick domain has the image of a point of another thick domain.
        obtain ⟨e, w', hv, -, hr, hw', -, -, hw'T⟩ := hT v w hwP hwT
        obtain ⟨u, hu, huT, hu'⟩ := C.exists_mem_sphere_reglueMove_eq (x := p.2) hC y hw' hw'T
        exact mem_iUnion.2 ⟨_, u, ⟨hu, huT⟩, hu'.trans (hrel v _ e hv rfl w w' hr).symm⟩
    · rintro _ ⟨u, ⟨hu, huT⟩, rfl⟩
      have hu₀ : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
      exact mem_iUnion.2 ⟨v, u, ⟨hu₀,
        C.mem_regluePlumbedDomain_of_mem_reglueThickDomain_of_ne_zero hτ (fun e _ _ ↦ hdet e) huT
          hu₀⟩, rfl⟩
  rw [heq]
  -- The unit vectors of a thick domain form a compact set, on which the regluing is continuous.
  refine isCompact_iUnion fun v ↦
    ((isCompact_sphere 0 1).inter_right ?_).image_of_continuousOn fun u hu ↦ ?_
  · exact (C.isClosed_setOf_mem_reglueThickDomain (Z := Z) (v := v)).preimage
      (Continuous.prodMk_right p)
  · exact (hcont v u (ne_zero_of_mem_sphere one_ne_zero ⟨u, hu.1⟩)).comp
      (Continuous.prodMk_right p).continuousWithinAt fun _ h ↦ h.2

end TreeCurve

end SymplecticGeometry.StableCurve

end
