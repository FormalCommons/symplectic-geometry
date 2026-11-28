/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import SymplecticGeometry.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Integrals over the total space of a trivialization

Let `e` be a trivialization of a map `proj : M → B` with model fibre `F`, and let `φ : U → B` be a
map whose range lies in the base set of `e`. This file studies the map
`Φ : U × F → M`, `Φ (u, y) = e⁻¹ (φ u, y)`, which reads the part of `M` over the range of `φ`
through `φ` and `e`. Applied to a chart `e = A.trivAt b` of a smooth atlas `A` of `proj`
(`TauCeti.MapFiber.Atlas.IsContMDiff`), whose inverse is smooth on its target by
`TauCeti.MapFiber.Atlas.IsContMDiff.contMDiffOn_trivAt_symm`, it computes integrals of top forms
over `M` supported over the range of `φ` as integrals over `U × F`.

## Main results

* `Bundle.Trivialization.range_symm_comp_prodMap`: the range of `Φ` is `proj ⁻¹' range φ`.
* `Bundle.Trivialization.isOpenEmbedding_symm_comp_prodMap`: if `φ` is an open embedding, then so
  is `Φ`.
* `Bundle.Trivialization.contMDiff_symm_comp_prodMap`: if `φ` and the inverse of `e` are `C^n`,
  then so is `Φ`.
* `Bundle.Trivialization.isOrientationPreservingAt_symm_comp_prodMap`: if `φ` preserves
  orientation from `oU` to `oB`, `e` preserves orientation from `oM` to `oB.prod oF` on its source
  and the inverse of `e` is differentiable on its target, then `Φ` preserves orientation from
  `oU.prod oF` to `oM` at every point.
* `Bundle.Trivialization.integralTopForm_mpullback_symm_comp_prodMap`: under these hypotheses, and
  if `φ` is an open embedding, the integral over `U × F` of the pull-back along `Φ` of a top form
  on `M` supported in `proj ⁻¹' range φ` is its integral over `M`.

## Implementation notes

The open embedding is Tau Ceti's `OpenPartialHomeomorph.isOpenEmbedding_comp` applied to the
inverse of `e` and to `Prod.map φ id`. The orientation statement composes Tau Ceti's
`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.prodMap` with the inverse of `e`, which
preserves orientation by
`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.openPartialHomeomorph_symm`. The integral
is then Tau Ceti's change of variables
`Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 16.6.
-/

public section

open Function Set Topology
open scoped Manifold ContDiff

namespace Bundle.Trivialization

section Topology

variable {B F M U : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace M]
  [TopologicalSpace U] {proj : M → B} (e : Trivialization F proj) {φ : U → B}

omit [TopologicalSpace U] in
/-- If the range of `φ : U → B` lies in the base set of a trivialization `e` of `proj`, the map
`(u, y) ↦ e⁻¹ (φ u, y)` from `U × F` to `M` has range `proj ⁻¹' range φ`. -/
theorem range_symm_comp_prodMap (hφe : range φ ⊆ e.baseSet) :
    range (fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (φ p.1, p.2)) = proj ⁻¹' range φ := by
  ext x
  constructor
  · rintro ⟨⟨u, y⟩, rfl⟩
    exact ⟨u, (e.proj_symm_apply (x := (φ u, y)) (e.mem_target.2 (hφe ⟨u, rfl⟩))).symm⟩
  · rintro ⟨u, hu⟩
    have hx : x ∈ e.source := e.mem_source.2 (hu ▸ hφe ⟨u, rfl⟩)
    refine ⟨(u, (e x).2), ?_⟩
    simp only [hu, ← e.coe_fst hx, Prod.mk.eta]
    exact e.left_inv hx

/-- If `φ : U → B` is an open embedding whose range lies in the base set of a trivialization `e`
of `proj`, the map `(u, y) ↦ e⁻¹ (φ u, y)` from `U × F` to `M` is an open embedding. -/
theorem isOpenEmbedding_symm_comp_prodMap (hφ : IsOpenEmbedding φ) (hφe : range φ ⊆ e.baseSet) :
    IsOpenEmbedding fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (φ p.1, p.2) := by
  refine e.toOpenPartialHomeomorph.symm.isOpenEmbedding_comp (hφ.prodMap .id) ?_
  rintro _ ⟨⟨u, y⟩, rfl⟩
  exact e.mem_target.2 (hφe ⟨u, rfl⟩)

end Topology

section ContMDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace 𝕜 EU] {HU : Type*} [TopologicalSpace HU]
  {IU : ModelWithCorners 𝕜 EU HU} {U : Type*} [TopologicalSpace U] [ChartedSpace HU U]
  {proj : M → B} (e : Trivialization F proj) {φ : U → B}

/-- If `φ : U → B` is `C^n` with range in the base set of a trivialization `e` of `proj` whose
inverse is `C^n` on its target, the map `(u, y) ↦ e⁻¹ (φ u, y)` from `U × F` to `M` is `C^n`. -/
theorem contMDiff_symm_comp_prodMap
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (hφ : ContMDiff IU IB n φ) (hφe : range φ ⊆ e.baseSet) :
    ContMDiff (IU.prod IF) IM n fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (φ p.1, p.2) :=
  he.comp_contMDiff ((hφ.comp contMDiff_fst).prodMk contMDiff_snd)
    fun p ↦ e.mem_target.2 (hφe ⟨p.1, rfl⟩)

end ContMDiff

section Orientation

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 1 F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU} {U : Type*}
  [TopologicalSpace U] [ChartedSpace HU U] [IsManifold IU 1 U]
  {proj : M → B} (e : Trivialization F proj) {φ : U → B} {m k : ℕ}
  {oB : TauCeti.Manifold.Orientation IB B (Fin m)} {oF : TauCeti.Manifold.Orientation IF F (Fin k)}
  {oM : TauCeti.Manifold.Orientation IM M (Fin (m + k))}
  {oU : TauCeti.Manifold.Orientation IU U (Fin m)}

/-- Let `e` be a trivialization of `proj` whose inverse is differentiable on its target and which
preserves orientation, from `oM` to the product orientation `oB.prod oF`, at every point of its
source. If `φ : U → B` preserves orientation from `oU` to `oB` at every point and has range in the
base set of `e`, the map `(u, y) ↦ e⁻¹ (φ u, y)` preserves orientation from `oU.prod oF` to `oM`
at every point of `U × F`. -/
theorem isOrientationPreservingAt_symm_comp_prodMap
    (hd : MDifferentiableOn (IB.prod IF) IM e.toOpenPartialHomeomorph.symm e.target)
    (he : ∀ x ∈ e.source, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oM (oB.prod oF)
      e x)
    (hφ : ∀ u, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oU oB φ u)
    (hφe : range φ ⊆ e.baseSet) (p : U × F) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt (oU.prod oF) oM
      (fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (φ p.1, p.2)) p := by
  have hq : (φ p.1, p.2) ∈ e.target := e.mem_target.2 (hφe ⟨p.1, rfl⟩)
  have hsymm : TauCeti.Manifold.Orientation.IsOrientationPreservingAt (oB.prod oF) oM
      e.toOpenPartialHomeomorph.symm (φ p.1, p.2) :=
    .openPartialHomeomorph_symm hq (he _ (e.map_target hq))
      ((hd _ hq).mdifferentiableAt (e.open_target.mem_nhds hq))
  exact hsymm.comp (f := Prod.map φ id) <|
    (hφ p.1).prodMap (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id oF p.2)

/-- **Integrals over the total space through a trivialization.** Let `e` be a trivialization of
`proj` whose inverse is differentiable on its target and which preserves orientation, from `oM` to
`oB.prod oF`, at every point of its source. Let `φ : U → B` be an open embedding that preserves
orientation from `oU` to `oB` at every point, with range in the base set of `e`. Then for every top
form `η` on `M` supported in `proj ⁻¹' range φ`, the integral of the pull-back of `η` along
`(u, y) ↦ e⁻¹ (φ u, y)` over `U × F`, oriented by `oU.prod oF`, is the integral of `η` over `M`,
oriented by `oM`. -/
theorem integralTopForm_mpullback_symm_comp_prodMap
    (hd : MDifferentiableOn (IB.prod IF) IM e.toOpenPartialHomeomorph.symm e.target)
    (he : ∀ x ∈ e.source, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oM (oB.prod oF)
      e x)
    (hφo : IsOpenEmbedding φ)
    (hφ : ∀ u, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oU oB φ u)
    (hφe : range φ ⊆ e.baseSet) {η : TauCeti.RoughForm IM M ℝ (m + k)}
    (hη : tsupport (α := EM [⋀^Fin (m + k)]→L[ℝ] ℝ) η ⊆ proj ⁻¹' range φ) :
    TauCeti.integralTopForm (oU.prod oF) (TauCeti.mpullback (IU.prod IF) IM
      (fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (φ p.1, p.2)) η) =
      TauCeti.integralTopForm oM η :=
  (e.isOpenEmbedding_symm_comp_prodMap hφo
    hφe).integralTopForm_mpullback_of_isOrientationPreservingAt
    (e.isOrientationPreservingAt_symm_comp_prodMap hd he hφ hφe)
    (hη.trans (e.range_symm_comp_prodMap hφe).ge)

end Orientation

end Bundle.Trivialization

end
