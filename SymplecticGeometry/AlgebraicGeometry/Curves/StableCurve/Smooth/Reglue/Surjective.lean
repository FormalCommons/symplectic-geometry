/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.FibreNodes
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Compact
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Open
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OpenAtNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Proj
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.Connected.Clopen

/-!
# The regluing with an extra point covers the fibre

The regluing with an extra point `TreeCurve.reglueMove` sends the nonzero points `w` of the
plumbed domains `TreeCurve.regluePlumbedDomain` of the components of a stable tree of spheres `C`
into the fibre of the universal curve `proj` over the regluing `TreeCurve.reglueBase`. This file
shows that, for `((σ, τ), x)` near `((0, 0), x₀)`, they fill that fibre
(`TreeCurve.eventually_iUnion_image_reglueMove_eq_preimage_proj`).

The argument is the open-and-closed one. Let `S` be the image of the nonzero points of the
plumbed domains, inside the fibre `F`.

* `S` is compact (`TreeCurve.eventually_isCompact_iUnion_image_reglueMove`), hence closed.
* `S` is a neighbourhood within `F` of each of its points. At a point at no node that stays this
  is `TreeCurve.eventually_reglueMove_image_mem_nhdsWithin`. At a point `w` at a node that stays,
  `w` is a multiple of the moved flag point of the branch of that node, which has the same image
  (`TreeCurve.reglueMove_eq_of_det_eq_zero`), and the images of the two sides of the node fill a
  neighbourhood of it (`TreeCurve.eventually_reglueMove_image_union_mem_nhdsWithin_of_eq_zero`).
* `S` is nonempty: the coordinates of a point of a component that is not special lie in its
  plumbed domain (`TreeCurve.eventually_toHomogeneous_mem_regluePlumbedDomain`).
* `F` is connected (`SymplecticGeometry.StableCurve.isConnected_preimage_proj`).

## Main results

* `TreeCurve.eventually_iUnion_image_reglueMove_eq_preimage_proj`: near `((0, 0), x₀)`, the image
  of the nonzero points of the plumbed domains under the regluing with an extra point is the
  fibre of the universal curve over the regluing.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}

variable (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The regluing with an extra point covers the fibre over the regluing.** Let `C` be stable,
let every `Z e` be invertible, and let `y` be homogeneous coordinates of the actual special points
of `C` (`hyC`) such that two special points of one component with dependent coordinates are
equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed discs of radius `2` in the coordinates
`Z e` be pairwise disjoint on each component and miss its marks (`TreeCurve.RadiusTwoDiscs`).
Then for `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the set of the points
`C.reglueMove hC y Z σ τ x v w`, over all components `v` and all `w ≠ 0` in the plumbed domain of
`(σ, τ)` on `v`, is the fibre of `proj` over `C.reglueBase hC y Z σ τ x`. -/
theorem eventually_iUnion_image_reglueMove_eq_preimage_proj
    [hL : Fact (3 ≤ Fintype.card (K ⊕ M))] (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ⋃ v, C.reglueMove hC y Z p.1.1 p.1.2 p.2 v ''
          {w | w ≠ 0 ∧ w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v} =
        proj hL.out ⁻¹' {C.reglueBase hC y Z p.1.1 p.1.2 p.2} := by
  have hsep := hD.branchCoordsSeparated
  -- A point of some component that is not special.
  obtain ⟨v₀⟩ := (inferInstance : Nonempty C.V)
  obtain ⟨z, hz⟩ := C.marking.nonempty_compl_specialPoints v₀
  filter_upwards [C.eventually_isCompact_iUnion_image_reglueMove y hy hZ hC hdet hyC hsep,
    C.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain y hy hZ hL.out hC hdet hyC hsep,
    C.eventually_forall_proj_reglueMove_of_isAtStayingNode y hy hZ hL.out hC hdet hyC hsep,
    C.eventually_reglueMove_image_mem_nhdsWithin y hy hZ hL.out hC hdet hyC hD,
    C.eventually_reglueMove_image_union_mem_nhdsWithin_of_eq_zero y hy hZ hC hdet hyC hD,
    (continuous_fst.tendsto _).eventually
      (C.eventually_toHomogeneous_mem_regluePlumbedDomain y hZ hdet hyC hz)]
    with p hK hP hPs hO hN hz₀
  set S := ⋃ v, C.reglueMove hC y Z p.1.1 p.1.2 p.2 v ''
    {w | w ≠ 0 ∧ w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v}
  set F := proj hL.out ⁻¹' {C.reglueBase hC y Z p.1.1 p.1.2 p.2}
  have hSF : S ⊆ F := iUnion_subset fun v ↦ by
    rintro _ ⟨w, ⟨hw, hwP⟩, rfl⟩
    by_cases hs : C.IsAtStayingNode Z p.1.1 p.1.2 v w
    exacts [hPs v w hw hs, hP v w hw hwP hs]
  -- `S` is a neighbourhood within `F` of each of its points.
  have hnhds : ∀ q ∈ S, S ∈ 𝓝[F] q := by
    intro q hq
    obtain ⟨v, w, ⟨hw, hwP⟩, rfl⟩ := mem_iUnion.1 hq
    by_cases hs : C.IsAtStayingNode Z p.1.1 p.1.2 v w
    · -- At a node that stays, both sides of the node fill a neighbourhood of its image.
      obtain ⟨e, hev, he, hd⟩ := (C.isAtStayingNode_def Z p.1.1 p.1.2 v w).1 hs
      have hne (f : (serreGraph C.data).E) : Z f *ᵥ ![p.1.1 f, 1] ≠ 0 :=
        mulVec_vecCons_one_ne_zero (hdet f) _
      rw [C.reglueMove_eq_of_det_eq_zero hC y Z _ _ _ v (hne e) hw hd]
      refine mem_of_superset (hN v _ e ((serreGraph_src e).trans hev) rfl he {0}ᶜ
        (isOpen_compl_singleton.mem_nhds (hne e)) {0}ᶜ
        (isOpen_compl_singleton.mem_nhds (hne _))) ?_
      rintro _ (⟨u, ⟨hu, huP⟩, rfl⟩ | ⟨u, ⟨hu, huP⟩, rfl⟩) <;>
        exact mem_iUnion.2 ⟨_, u, ⟨hu, huP⟩, rfl⟩
    · refine mem_of_superset (hO v w hw hwP hs {0}ᶜ (isOpen_compl_singleton.mem_nhds hw)) ?_
      rintro _ ⟨u, ⟨hu, huP⟩, rfl⟩
      exact mem_iUnion.2 ⟨v, u, ⟨hu, huP⟩, rfl⟩
  -- `S` is closed and open in the connected fibre `F`, and meets it, so it is `F`.
  have hS₀ : C.reglueMove hC y Z p.1.1 p.1.2 p.2 v₀ (OnePoint.toHomogeneous z) ∈ S :=
    mem_iUnion.2 ⟨v₀, _, ⟨OnePoint.toHomogeneous_ne_zero z, hz₀⟩, rfl⟩
  exact hSF.antisymm <| IsPreconnected.subset_of_mem_nhdsWithin
    (isConnected_preimage_proj _ _).isPreconnected hK.isClosed (fun q hq ↦ hnhds q hq.2)
    ⟨_, hSF hS₀, hS₀⟩

end TreeCurve

end SymplecticGeometry.StableCurve

end
