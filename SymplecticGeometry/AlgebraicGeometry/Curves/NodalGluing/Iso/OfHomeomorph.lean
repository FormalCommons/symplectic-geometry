/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.HolomorphicLift
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.TopologicalNodes
import TauCeti.Geometry.Manifold.Connected
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Isomorphisms of nodal curves from homeomorphisms holomorphic on the components

Let `h : GluedCurve d ≃ₜ GluedCurve d'` be a homeomorphism of glued complex curves, with Hausdorff
components and finitely many flag pairs, that is holomorphic on the components away from a closed
discrete set `S` of the normalization: near every point `x ∉ S`, `h` is covered by a map of the
normalizations that is holomorphic at `x`. Then, for every smoothness level `n` (such as `∞` or
`ω`), `h` is induced by a unique `C^n` isomorphism of nodal curves
(`TauCeti.NodalGluing.existsUnique_iso_gluedCurveHomeomorph_eq_of_eventually`).

No assumption that `h` preserves the nodes is needed: that holds for every homeomorphism by
`TauCeti.NodalGluing.mem_nodeSet_iff_of_homeomorph_complex`. Off `S` and off the flag points the
normalization lift `TauCeti.NodalGluing.liftHomeomorph` of `h` agrees with the given local maps,
because the quotient map is injective at points that are not flag points, so the lift is
holomorphic off a closed discrete set
(`TauCeti.NodalGluing.mdifferentiable_liftHomeomorph_of_eventually`). Tau Ceti's removable
singularity theorem `Set.Finite.mdifferentiable_of_continuous_of_compl`, in its codiscrete form
`TauCeti.mdifferentiable_of_continuous_of_mdifferentiableOn_compl`, removes these points, so the
lift is holomorphic everywhere. A holomorphic map is `C^n` for every `n`, and so is the inverse
of the lift by `Homeomorph.mdifferentiable_symm`, so
`TauCeti.NodalGluing.Iso.ofGluedCurveHomeomorph` gives the isomorphism; uniqueness holds because
an isomorphism is the one this construction gives for the homeomorphism it induces
(`TauCeti.NodalGluing.Iso.ofGluedCurveHomeomorph_gluedCurveHomeomorph`). This construction adapts
Tau Ceti's `TauCeti.NodalGluing.Iso.ofHolomorphicLift` and
`TauCeti.NodalGluing.existsUnique_iso_gluedCurveHomeomorph_eq_iff` from `ω` to any `n`.

For marked curves, if moreover `h` carries the image in the glued curve of each mark to the image
of the mark with the same label, the isomorphism is an arrow `TauCeti.NodalGluing.AuxiliaryIso`
with the identity permutation, and it is the only arrow inducing `h`
(`TauCeti.NodalGluing.AuxiliaryIso.existsUnique_gluedCurveHomeomorph_eq_of_eventually`). Marks
are not flag points, so a mark is the only point of the normalization with its image in the
glued curve (`TauCeti.NodalGluing.Marking.mk_eq_mk_point_iff`). For trees of spheres this gives
an arrow `C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve`.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*][RobbinSalamon2006]
* [O. Forster, *Lectures on Riemann Surfaces*][Forster1981], §2, for removable singularities
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] [∀ i, T2Space (X i)] [Finite Flag]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace ℂ (X' i)] [∀ i, T2Space (X' i)] [Finite Flag']
  [IsManifold 𝓘(ℂ) 1 (Σ i, X i)] [IsManifold 𝓘(ℂ) 1 (Σ i, X' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}

/-- The normalization lift of a node-preserving homeomorphism `h` of glued complex curves is
holomorphic if, away from a closed discrete set `S`, the map `h` is covered near each point `x` by
a map of the normalizations that is holomorphic at `x`. -/
theorem mdifferentiable_liftHomeomorph_of_eventually {h : GluedCurve d ≃ₜ GluedCurve d'}
    {hN : ∀ z, h z ∈ nodeSet d' ↔ z ∈ nodeSet d}
    {hX : ∀ x ∈ flagPointSet d, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})}
    {hX' : ∀ x ∈ flagPointSet d', ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})}
    {S : Set (Σ i, X i)} (hS : Sᶜ ∈ codiscrete (Σ i, X i))
    (hh : ∀ x ∉ S, ∃ g : (Σ i, X i) → Σ i, X' i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x ∧
      ∀ᶠ y in 𝓝 x, Quotient.mk (gluedRelSetoid d') (g y) = h (Quotient.mk (gluedRelSetoid d) y)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (liftHomeomorph h hN hX hX') := by
  set L := liftHomeomorph h hN hX hX'
  have := ChartedSpace.t1Space ℂ (Σ i, X i)
  have := ChartedSpace.t1Space ℂ (Σ i, X' i)
  refine mdifferentiable_of_continuous_of_mdifferentiableOn_compl (s := S ∪ flagPointSet d)
    L.continuous ?_ fun x hx ↦ ?_
  · rw [compl_union]
    exact inter_mem hS (flagPointSet_finite d).compl_mem_codiscrete
  rw [mem_compl_iff, mem_union, not_or] at hx
  obtain ⟨g, hg, hgh⟩ := hh x hx.1
  have hLx : L x ∉ flagPointSet d' := (liftHomeomorph_mem_flagPointSet_iff x).not.2 hx.2
  have hL : ∀ᶠ y in 𝓝 x, L y ∉ flagPointSet d' :=
    L.continuous.continuousAt.preimage_mem_nhds
      ((flagPointSet_finite d').isClosed.isOpen_compl.mem_nhds hLx)
  refine (hg.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
  filter_upwards [hgh, hL] with y hy hLy
  exact eq_of_mk_eq_of_notMem_flagPointSet hLy (by rw [mk_liftHomeomorph, hy])

/-- **A homeomorphism of glued complex curves that is holomorphic on the components is induced by
a unique isomorphism of nodal curves.** Let the components be Hausdorff, the flag pairs finitely
many, and let `h : GluedCurve d ≃ₜ GluedCurve d'` be covered, near each point `x` of the
normalization off a closed discrete set `S`, by a map of the normalizations that is holomorphic at
`x`. Then, for every smoothness level `n` (such as `∞` or `ω`), there is a unique isomorphism
`e : Iso 𝓘(ℂ) n d d'` of nodal curves with `e.gluedCurveHomeomorph = h`. Nothing is assumed of the
nodes: `h` maps them to nodes by `mem_nodeSet_iff_of_homeomorph_complex`. -/
theorem existsUnique_iso_gluedCurveHomeomorph_eq_of_eventually (n : WithTop ℕ∞)
    (h : GluedCurve d ≃ₜ GluedCurve d') {S : Set (Σ i, X i)} (hS : Sᶜ ∈ codiscrete (Σ i, X i))
    (hh : ∀ x ∉ S, ∃ g : (Σ i, X i) → Σ i, X' i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x ∧
      ∀ᶠ y in 𝓝 x, Quotient.mk (gluedRelSetoid d') (g y) = h (Quotient.mk (gluedRelSetoid d) y)) :
    ∃! e : Iso 𝓘(ℂ) n d d', e.gluedCurveHomeomorph = h := by
  have hN := mem_nodeSet_iff_of_homeomorph_complex h
  have hX : ∀ x ∈ flagPointSet d, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) :=
    fun x _ _ ↦ exists_mem_nhds_subset_isConnected_sdiff_singleton
      Complex.one_lt_rank_real_complex x
  have hX' : ∀ x ∈ flagPointSet d', ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) :=
    fun x _ _ ↦ exists_mem_nhds_subset_isConnected_sdiff_singleton
      Complex.one_lt_rank_real_complex x
  have hL : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (liftHomeomorph h hN hX hX') :=
    mdifferentiable_liftHomeomorph_of_eventually hS hh
  refine ⟨Iso.ofGluedCurveHomeomorph 𝓘(ℂ) n h hN hX hX' hL.contMDiff
    ((liftHomeomorph h hN hX hX').mdifferentiable_symm hL).contMDiff,
    Iso.gluedCurveHomeomorph_ofGluedCurveHomeomorph, ?_⟩
  rintro e rfl
  exact (Iso.ofGluedCurveHomeomorph_gluedCurveHomeomorph e).symm

/-- **A homeomorphism of glued complex curves that is holomorphic on the components and keeps the
marks is induced by a unique arrow of marked curves.** Let the components be Hausdorff, the flag
pairs finitely many, and let `h : GluedCurve d ≃ₜ GluedCurve d'` carry the image of the mark of
each label `l` of `m` to the image of the mark of `l` of `m'`, and be covered, near each point `x`
of the normalization off a closed discrete set `S`, by a map of the normalizations that is
holomorphic at `x`. Then, for every smoothness level `n`, there is a unique arrow
`e : AuxiliaryIso 𝓘(ℂ) n m m'` with `e.toIso.gluedCurveHomeomorph = h`, and every arrow that
induces `h` has the identity as its permutation of the auxiliary labels. -/
theorem AuxiliaryIso.existsUnique_gluedCurveHomeomorph_eq_of_eventually (n : WithTop ℕ∞)
    {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}
    (h : GluedCurve d ≃ₜ GluedCurve d')
    (hm : ∀ l, h (Quotient.mk (gluedRelSetoid d) (m.point l)) =
      Quotient.mk (gluedRelSetoid d') (m'.point l))
    {S : Set (Σ i, X i)} (hS : Sᶜ ∈ codiscrete (Σ i, X i))
    (hh : ∀ x ∉ S, ∃ g : (Σ i, X i) → Σ i, X' i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x ∧
      ∀ᶠ y in 𝓝 x, Quotient.mk (gluedRelSetoid d') (g y) = h (Quotient.mk (gluedRelSetoid d) y)) :
    (∃! e : AuxiliaryIso 𝓘(ℂ) n m m', e.toIso.gluedCurveHomeomorph = h) ∧
      ∀ e : AuxiliaryIso 𝓘(ℂ) n m m', e.toIso.gluedCurveHomeomorph = h → e.perm = 1 := by
  obtain ⟨f, hf, hu⟩ := existsUnique_iso_gluedCurveHomeomorph_eq_of_eventually n h hS hh
  have hp (l : N ⊕ R) : f (m.point l) = m'.point l :=
    (m'.mk_eq_mk_point_iff l _).1 (by rw [← Iso.gluedCurveHomeomorph_mk, hf, hm])
  have he₀ (e : AuxiliaryIso 𝓘(ℂ) n m m') (he : e.toIso.gluedCurveHomeomorph = h) :
      e = AuxiliaryIso.ofApplyEq f hp :=
    AuxiliaryIso.toIso_injective ((hu e.toIso he).trans (AuxiliaryIso.toIso_ofApplyEq f hp).symm)
  refine ⟨⟨AuxiliaryIso.ofApplyEq f hp,
    (congrArg Iso.gluedCurveHomeomorph (AuxiliaryIso.toIso_ofApplyEq f hp)).trans hf, he₀⟩,
    fun e he ↦ ?_⟩
  rw [he₀ e he, AuxiliaryIso.perm_ofApplyEq, Equiv.Perm.one_def]

end NodalGluing

end TauCeti

end
