/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import TauCeti.Geometry.Manifold.IsManifold.Pi

/-!
# Perturbation terms from inhomogeneous terms

A perturbation term `SymplecticGeometry.StableMap.Perturbation C E J` of the Cauchy–Riemann
equation may depend on all of the map `u`. This file builds those that depend on `u` only through
its value `u z` at the point and its values `u (q k)` at finitely many fixed points `q k` of the
normalization `Σ i, C i`. The library uses such terms in place of the term of Pardon's moving
marks ([Pardon2016], Definition 9.2.5), which differs from them: it depends on `u` through the
points of `u⁻¹(D_α)`, marks that move with `u`, and has a meaning only for maps near a thickened
map. The perturbation that the library builds from terms of this file is to have the same
linearization as Pardon's term at the thickened map, which is all that regularity uses. The
constructors are:

* `SymplecticGeometry.StableMap.Perturbation.IsMultipointTerm`: the conditions on a family of maps
  `T z y ys : T_z C →L[ℝ] T_y M`, for `z` in the normalization, `y ∈ M` and `ys : κ → M`: each is
  complex antilinear for the complex structure of the component of `z` and for `J y`, and at each
  fixed `z` its reading in the trivializations of the tangent bundle of `M` is `C¹` jointly in
  `(y, ys)`, on the manifold `M × (κ → M)`. Nothing is asked of its dependence on `z`;
* `SymplecticGeometry.StableMap.Perturbation.ofMultipoint`: from such a family and points
  `q : κ → Σ i, C i`, the perturbation with parameters `e : ℝ` given by
  `η u z e = e • T z (u z) (fun k ↦ u (q k))`;
* `SymplecticGeometry.StableMap.Perturbation.IsPointwiseTerm` and
  `SymplecticGeometry.StableMap.Perturbation.ofPointwise`: the case of terms `T z y` that do not
  depend on the values `ys`, with `η u z e = e • T z (u z)`
  (`SymplecticGeometry.StableMap.Perturbation.IsPointwiseTerm.isMultipointTerm`);
* `SymplecticGeometry.StableMap.Perturbation.ofMultipointLinear`: from multipoint terms
  `T z y ys e` linear in a parameter `e` of a finite-dimensional space `E`, the perturbation with
  parameters in `E` given by `η u z e = T z (u z) (fun k ↦ u (q k)) e`: the sum, over a basis of
  `E`, of the perturbations of the basis vectors read on the coordinates
  (`SymplecticGeometry.StableMap.Perturbation.comp`);
* `SymplecticGeometry.StableMap.Perturbation.ofPointwiseLinear`: its case of pointwise terms
  `T z y e`, with `η u z e = T z (u z) e`.
  Pointwise terms are closed under sums and real multiples
  (`SymplecticGeometry.StableMap.Perturbation.IsPointwiseTerm.add`, `IsPointwiseTerm.smul`,
  `IsPointwiseTerm.sum`).

The derivative along a smooth family of maps is read in the extended chart of `M` at `u 0 z`, in
which, near `t = 0`, the term is `e t • R (c t)` for the reading `R` of `T z` in the
trivialization of the tangent bundle of `M` at `u 0 z`, written in the extended chart of
`M × (κ → M)` at `(u 0 z, fun k ↦ u 0 (q k))`, which is `C¹` on the chart target
(`ContMDiffOn.contDiffOn_comp_extChartAt_symm`), and the chart coordinates `c t` of `u t z` and of
the `u t (q k)`; on the chart source
that trivialization is the derivative of the extended chart
(`TangentBundle.continuousLinearMapAt_trivializationAt`). The derivative of `c` at `t = 0` is the
variation of the family at `z` and at the `q k`, so the chain rule gives a derivative that is
linear in the variation and in `∂_t e`.

Tau Ceti's inhomogeneous terms `TauCeti.InhomogeneousTerm j J` are `Cⁿ` sections `ν` over a
product `P × M` of the bundle of real-linear maps `T_p P → T_y M`, antilinear for an almost
complex structure `j` of the domain `P` and a family `J` of almost complex structures of `M`
parametrized by `P × M` (McDuff–Salamon, Appendix B). Taking for `P` each component `C i` of the
normalization, with its complex structure, and for the family the constant family of the almost
complex structure `J` of `M`, such terms read at a point give pointwise terms for
`n ≥ 1` (`SymplecticGeometry.StableMap.Perturbation.isPointwiseTerm_tangentHom`, by
`TauCeti.DomainDependentHomSection.contMDiffOn_continuousLinearMapAt_comp_tangentHom`), hence:

* `SymplecticGeometry.StableMap.Perturbation.ofInhomogeneousTerm`: from one term `ν i` on each
  component, the perturbation with parameters `e : ℝ` given by
  `η u ⟨i, x⟩ e = e • ν i (x, u ⟨i, x⟩)`;
* `SymplecticGeometry.StableMap.Perturbation.ofInhomogeneousTerms`: from a finite family
  `ν a i` of such terms, the perturbation with parameters `e : κ → ℝ` given by
  `η u ⟨i, x⟩ e = ∑ a, e a • ν a i (x, u ⟨i, x⟩)`, built by
  `SymplecticGeometry.StableMap.Perturbation.ofPointwiseLinear` from the terms
  `∑ a, e a • ν a i (x, y)`, linear in `e`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.5
-/

public section

open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

namespace SymplecticGeometry

namespace StableMap

open TauCeti
open scoped Topology

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] {J : SmoothAlmostComplexStructure I M} {n : ℕ∞}

variable (C J n) in
/-- The inhomogeneous terms on a component `C i` of the normalization: Tau Ceti's `Cⁿ` sections
over `C i × M`, antilinear for the complex structure of `C i` and for the constant family of the
almost complex structure `J` of `M`. -/
abbrev ComponentInhomogeneousTerm (i : ι) :=
  InhomogeneousTerm (I := I) (M := M) (IP := 𝓘(ℝ, ℂ)) (P := C i)
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).toContMDiff n)
    (ContMDiffAlmostComplexStructureFamily.const (J.toContMDiff n))

namespace Perturbation

variable (J) in
/-- The terms `T z y : T_z C →L[ℝ] T_y M` that a perturbation term depending on the map `u` only
through its value `u z` at the point is built from (`Perturbation.ofPointwise`): each `T z y` is
complex antilinear for the complex structure of the component of `z` and for `J y`, and for every
`z` and `y₀` its reading `y ↦ τ y ∘L T z y` in the trivialization `τ` of the tangent bundle of `M`
at `y₀` is `C¹` on the source of the chart of `M` at `y₀`. The term need not be smooth in `z`. -/
structure IsPointwiseTerm
    (T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y) : Prop where
  /-- Each term is complex antilinear. -/
  isComplexAntilinear (z : Σ i, C i) (y : M) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt y).toLinearMap (T z y).toLinearMap
  /-- At a fixed point `z`, the reading of the term in the trivialization at `y₀` is `C¹` on the
  chart source at `y₀`. -/
  contMDiffOn_continuousLinearMapAt_comp (z : Σ i, C i) (y₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] E') I 𝓘(ℝ, ℂ →L[ℝ] E') 1
      (fun y ↦ ((trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ y).comp (T z y))
      (chartAt H' y₀).source

variable (J) in
/-- The terms `T z y ys : T_z C →L[ℝ] T_y M` that a perturbation term depending on the map `u`
only through its value `u z` at the point and its values `u (q k)` at finitely many fixed points
is built from (`Perturbation.ofMultipoint`), for `z` in the normalization, `y ∈ M` and
`ys : κ → M`: each `T z y ys` is complex antilinear for the complex structure of the component of
`z` and for `J y`, and for every `z` and `y₀`, its reading `(y, ys) ↦ τ y ∘L T z y ys` in the
trivialization `τ` of the tangent bundle of `M` at `y₀` is `C¹` on the manifold `M × (κ → M)`,
at the points whose `y` lies in the source of the chart of `M` at `y₀`. The term need not be
smooth in `z`. -/
structure IsMultipointTerm {κ : Type*} [Fintype κ]
    (T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y) : Prop where
  /-- Each term is complex antilinear. -/
  isComplexAntilinear (z : Σ i, C i) (y : M) (ys : κ → M) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt y).toLinearMap (T z y ys).toLinearMap
  /-- At a fixed point `z`, the reading of the term in the trivialization at `y₀` is `C¹` in
  `(y, ys)` on the points whose `y` lies in the chart source at `y₀`. -/
  contMDiffOn_continuousLinearMapAt_comp (z : Σ i, C i) (y₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] E') (I.prod (ModelWithCorners.pi fun _ : κ ↦ I))
      𝓘(ℝ, ℂ →L[ℝ] E') 1
      (fun p : M × (κ → M) ↦
        ((trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ p.1).comp
          (T z p.1 p.2))
      ((chartAt H' y₀).source ×ˢ Set.univ)

variable {κ : Type*} [Fintype κ]

/-- The reading of the term `T z y ys` in the trivialization of the tangent bundle of `M` at
`y₀`, as a function of the chart coordinates of `y` at `y₀` and of each `ys k` at `ys₀ k`. -/
private def multipointReading
    (T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y)
    (z : Σ i, C i) (y₀ : M) (ys₀ : κ → M) (p : E' × (κ → E')) : ℂ →L[ℝ] E' :=
  ((trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ
    ((extChartAt I y₀).symm p.1)).comp
    (T z ((extChartAt I y₀).symm p.1) fun k ↦ (extChartAt I (ys₀ k)).symm (p.2 k))

omit [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [Fintype κ] in
private theorem multipointReading_def
    (T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y)
    (z : Σ i, C i) (y₀ : M) (ys₀ : κ → M) (p : E' × (κ → E')) :
    multipointReading T z y₀ ys₀ p =
      ((trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ
        ((extChartAt I y₀).symm p.1)).comp
        (T z ((extChartAt I y₀).symm p.1) fun k ↦ (extChartAt I (ys₀ k)).symm (p.2 k)) :=
  (rfl)

omit [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [Fintype κ] in
private theorem multipointReading_apply
    (T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y)
    (z : Σ i, C i) (y₀ : M) (ys₀ : κ → M) (p : E' × (κ → E')) (v : ℂ) :
    multipointReading T z y₀ ys₀ p v =
      (trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ
        ((extChartAt I y₀).symm p.1)
        (T z ((extChartAt I y₀).symm p.1) (fun k ↦ (extChartAt I (ys₀ k)).symm (p.2 k)) v) :=
  (rfl)

/-- The reading of the term `T z y ys` at `y₀` and `ys₀` is `C¹` on the product of the chart
targets: it is the reading of the intrinsic condition in the extended chart of `M × (κ → M)` at
`(y₀, ys₀)`. -/
private theorem IsMultipointTerm.contDiffOn_multipointReading
    {T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsMultipointTerm J T) (z : Σ i, C i) (y₀ : M) (ys₀ : κ → M) :
    ContDiffOn ℝ 1 (multipointReading T z y₀ ys₀)
      ((extChartAt I y₀).target ×ˢ Set.univ.pi fun k ↦ (extChartAt I (ys₀ k)).target) := by
  have hφ : extChartAt (I.prod (ModelWithCorners.pi fun _ : κ ↦ I)) (y₀, ys₀) =
      (extChartAt I y₀).prod (PartialEquiv.pi fun k ↦ extChartAt I (ys₀ k)) := by
    rw [extChartAt_prod, TauCeti.extChartAt_pi]
  have h := (hT.contMDiffOn_continuousLinearMapAt_comp z y₀).contDiffOn_comp_extChartAt_symm
    (y₀, ys₀)
  rw [hφ, PartialEquiv.prod_target, PartialEquiv.pi_target, PartialEquiv.prod_coe_symm,
    PartialEquiv.pi_symm_apply] at h
  refine (h.mono fun p hp ↦ ⟨hp, ?_, Set.mem_univ _⟩).congr fun p _ ↦ ?_
  · rw [← extChartAt_source (I := I)]
    exact (extChartAt I y₀).map_target hp.1
  · exact multipointReading_def T z y₀ ys₀ p

/-- The chart coordinates, at `u 0 z` and at the `u 0 (q k)`, of the values of a family `u` at
`z` and at the points `q k`. -/
private def multipointCoords (q : κ → Σ i, C i) (u : ℝ → (Σ i, C i) → M) (z : Σ i, C i)
    (t : ℝ) : E' × (κ → E') :=
  (extChartAt I (u 0 z) (u t z), fun k ↦ extChartAt I (u 0 (q k)) (u t (q k)))

omit [IsManifold I ∞ M] [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [Fintype κ] in
private theorem multipointCoords_def (q : κ → Σ i, C i) (u : ℝ → (Σ i, C i) → M)
    (z : Σ i, C i) (t : ℝ) :
    multipointCoords (I := I) q u z t =
      (extChartAt I (u 0 z) (u t z), fun k ↦ extChartAt I (u 0 (q k)) (u t (q k))) :=
  (rfl)

omit [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [Fintype κ] in
/-- Near `t = 0`, the chart reading at `u 0 z` of `t ↦ e t • T z (u t z) (fun k ↦ u t (q k))` is
`e t • R (c t)` for the reading `R` of `T z` at `u 0 z` and the `u 0 (q k)`, and the chart
coordinates `c t` of the values of `u t`. -/
private theorem sectionInChart_eventuallyEq_multipoint [Finite κ] (q : κ → Σ i, C i)
    (T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y)
    {u : ℝ → (Σ i, C i) → M} (e : ℝ → ℝ) (hu : IsSmoothFamily I u) (z : Σ i, C i) :
    sectionInChart (u 0 z) u (fun t w ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (T w (u t w) fun k ↦ u t (q k)) (e t)) z
      =ᶠ[𝓝 0] fun t ↦ e t • multipointReading T z (u 0 z) (fun k ↦ u 0 (q k))
        (multipointCoords (I := I) q u z t) := by
  filter_upwards [hu.eventually_mem_extChartAt_source z,
    Filter.eventually_all.mpr fun k ↦ hu.eventually_mem_extChartAt_source (q k)] with t ht hk
  have hys : (fun k ↦ (extChartAt I (u 0 (q k))).symm (extChartAt I (u 0 (q k)) (u t (q k)))) =
      fun k ↦ u t (q k) := funext fun k ↦ (extChartAt I (u 0 (q k))).left_inv (hk k)
  ext v
  refine (sectionInChart_apply _ _ _ _ _ v).trans ?_
  rw [smul_apply, multipointReading_apply, multipointCoords_def, (extChartAt I _).left_inv ht,
    hys, TangentBundle.continuousLinearMapAt_trivializationAt
      (by rwa [← extChartAt_source (I := I)])]
  exact map_smul _ (e t) _

/-- The derivative at `0` of `t ↦ e t • R (c t)`, for the reading `R` of `T z` at `u 0 z` and
the `u 0 (q k)`, and the chart coordinates `c t` of the values of `u t`: it is
`e 0 • dR (ξ z, fun k ↦ ξ (q k)) + ė • R (c 0)` for the variation `ξ` of `u`, the derivative
`dR` of `R` within the product of the chart targets, and `ė = ∂_t e t` at `t = 0`. -/
private theorem hasDerivAt_smul_multipointReading (q : κ → Σ i, C i)
    {T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsMultipointTerm J T) {u : ℝ → (Σ i, C i) → M} {e : ℝ → ℝ}
    (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e) (z : Σ i, C i) :
    HasDerivAt (fun t ↦ e t • multipointReading T z (u 0 z) (fun k ↦ u 0 (q k))
        (multipointCoords (I := I) q u z t))
      (e 0 • fderivWithin ℝ (multipointReading T z (u 0 z) fun k ↦ u 0 (q k))
          ((extChartAt I (u 0 z)).target ×ˢ
            Set.univ.pi fun k ↦ (extChartAt I (u 0 (q k))).target)
          (multipointCoords (I := I) q u z 0)
          ((variation I u z : E'), fun k ↦ (variation I u (q k) : E')) +
        deriv e 0 • multipointReading T z (u 0 z) (fun k ↦ u 0 (q k))
          (multipointCoords (I := I) q u z 0)) 0 := by
  set S := (extChartAt I (u 0 z)).target ×ˢ
    Set.univ.pi fun k ↦ (extChartAt I (u 0 (q k))).target
  have hS : multipointCoords (I := I) q u z ⁻¹' S ∈ 𝓝 0 := by
    filter_upwards [hu.eventually_mem_extChartAt_source z,
      Filter.eventually_all.mpr fun k ↦ hu.eventually_mem_extChartAt_source (q k)] with t ht hk
    rw [Set.mem_preimage, multipointCoords_def]
    exact ⟨(extChartAt I _).map_source ht, fun k _ ↦ (extChartAt I _).map_source (hk k)⟩
  have hR : DifferentiableWithinAt ℝ (multipointReading T z (u 0 z) fun k ↦ u 0 (q k)) S
      (multipointCoords (I := I) q u z 0) :=
    (hT.contDiffOn_multipointReading z (u 0 z) fun k ↦ u 0 (q k)).differentiableOn one_ne_zero _
      (Set.mem_preimage.mp (mem_of_mem_nhds hS))
  have h (w : Σ i, C i) :
      HasDerivAt (F := E') (fun t ↦ extChartAt I (u 0 w) (u t w)) (variation I u w) 0 := by
    have hγ : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t w) 0 :=
      ((hu.contMDiffAt (n := 1) w.1 (0, w.2)).comp (0 : ℝ)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    rw [variation_apply]
    exact TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)
  have hc : HasDerivAt (multipointCoords (I := I) q u z)
      ((variation I u z : E'), fun k ↦ (variation I u (q k) : E')) 0 :=
    (h z).prodMk (G := κ → E') (hasDerivAt_pi.mpr fun k ↦ h (q k))
  have hd := (hR.hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ)
    hc.hasDerivWithinAt (Set.mapsTo_preimage _ S)).hasDerivAt hS
  exact (he.differentiable (by simp) 0).hasDerivAt.smul hd

/-- The **perturbation term of multipoint terms** `T z y ys`, which depends on the map `u` only
through its value at the point and its values at the points `q k`: with parameters `e : ℝ`,
`η u z e = e • T z (u z) (fun k ↦ u (q k))`. -/
def ofMultipoint (q : κ → Σ i, C i)
    {T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsMultipointTerm J T) : Perturbation C ℝ J where
  toFun u z := (ContinuousLinearMap.id ℝ ℝ).smulRight (T z (u z) fun k ↦ u (q k))
  isComplexAntilinear u z e := by
    simpa using (hT.isComplexAntilinear z (u z) _).smul e
  differentiableAt_sectionInChart u e z hu he :=
    (hasDerivAt_smul_multipointReading q hT hu he z).differentiableAt.congr_of_eventuallyEq
      (sectionInChart_eventuallyEq_multipoint q T e hu z)
  exists_linearMap_sectionDeriv_eq u₀ e₀ z := by
    set R := multipointReading T z (u₀ z) fun k ↦ u₀ (q k)
    set p₀ : E' × (κ → E') :=
      (extChartAt I (u₀ z) (u₀ z), fun k ↦ extChartAt I (u₀ (q k)) (u₀ (q k)))
    set dR := fderivWithin ℝ R ((extChartAt I (u₀ z)).target ×ˢ
      Set.univ.pi fun k ↦ (extChartAt I (u₀ (q k))).target) p₀
    refine ⟨e₀ • (dR.toLinearMap ∘ₗ
        ((LinearMap.proj (R := ℝ) (φ := fun w ↦ TangentSpace I (u₀ w)) z).prod
          (LinearMap.pi fun k ↦ LinearMap.proj (q k))) ∘ₗ LinearMap.fst ℝ _ ℝ) +
      LinearMap.smulRight (LinearMap.snd ℝ (∀ w, TangentSpace I (u₀ w)) ℝ) (R p₀),
      fun u e hu he h0 he0 ↦ ?_⟩
    subst h0 he0
    exact (sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt).trans
      ((hasDerivAt_smul_multipointReading q hT hu he z).congr_of_eventuallyEq
        (sectionInChart_eventuallyEq_multipoint q T e hu z)).deriv

/-- The value of the perturbation term of multipoint terms `T z y ys`:
`η u z e = e • T z (u z) (fun k ↦ u (q k))`. -/
@[simp]
theorem ofMultipoint_toFun_apply (q : κ → Σ i, C i)
    {T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsMultipointTerm J T) (u : (Σ i, C i) → M) (z : Σ i, C i) (e : ℝ) :
    (ofMultipoint q hT).toFun u z e = e • T z (u z) (fun k ↦ u (q k)) :=
  (rfl)

/-- Pointwise terms `T z y` are multipoint terms that do not depend on the values `ys`. -/
theorem IsPointwiseTerm.isMultipointTerm
    {T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsPointwiseTerm J T) (κ : Type*) [Fintype κ] :
    IsMultipointTerm J fun z y (_ : κ → M) ↦ T z y where
  isComplexAntilinear z y _ := hT.isComplexAntilinear z y
  contMDiffOn_continuousLinearMapAt_comp z y₀ :=
    (hT.contMDiffOn_continuousLinearMapAt_comp z y₀).comp contMDiff_fst.contMDiffOn
      Set.mapsTo_fst_prod

/-- The **perturbation term of pointwise terms** `T z y`, which depends on the map `u` only through
its value at the point: with parameters `e : ℝ`, `η u z e = e • T z (u z)`. It is the
perturbation term of the multipoint terms that do not depend on the values `ys`, with no points
`q k`. -/
def ofPointwise
    {T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsPointwiseTerm J T) : Perturbation C ℝ J :=
  ofMultipoint (Empty.elim : Empty → Σ i, C i) (hT.isMultipointTerm Empty)

/-- The value of the perturbation term of pointwise terms `T z y`: `η u z e = e • T z (u z)`. -/
@[simp]
theorem ofPointwise_toFun_apply
    {T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsPointwiseTerm J T) (u : (Σ i, C i) → M) (z : Σ i, C i) (e : ℝ) :
    (ofPointwise hT).toFun u z e = e • T z (u z) := by
  rw [ofPointwise, ofMultipoint_toFun_apply]

namespace IsPointwiseTerm

variable {T T' : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}

variable (C J) in
/-- The zero terms are pointwise terms. -/
theorem zero : IsPointwiseTerm J fun (z : Σ i, C i) (y : M) ↦
    (0 : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y) where
  isComplexAntilinear _ _ := by
    rw [ContinuousLinearMap.toLinearMap_zero]
    exact isComplexAntilinear_zero
  contMDiffOn_continuousLinearMapAt_comp _ _ :=
    contMDiffOn_const.congr fun _ _ ↦ ContinuousLinearMap.comp_zero _

/-- The sum of two families of pointwise terms is a family of pointwise terms. -/
theorem add (hT : IsPointwiseTerm J T) (hT' : IsPointwiseTerm J T') :
    IsPointwiseTerm J fun z y ↦ T z y + T' z y where
  isComplexAntilinear z y := by
    rw [ContinuousLinearMap.toLinearMap_add]
    exact (hT.isComplexAntilinear z y).add (hT'.isComplexAntilinear z y)
  contMDiffOn_continuousLinearMapAt_comp z y₀ :=
    ((hT.contMDiffOn_continuousLinearMapAt_comp z y₀).add
      (hT'.contMDiffOn_continuousLinearMapAt_comp z y₀)).congr fun _ _ ↦
        ContinuousLinearMap.comp_add _ _ _

/-- A real multiple of a family of pointwise terms is a family of pointwise terms. -/
theorem smul (hT : IsPointwiseTerm J T) (c : ℝ) : IsPointwiseTerm J fun z y ↦ c • T z y where
  isComplexAntilinear z y := by
    rw [ContinuousLinearMap.toLinearMap_smul]
    exact (hT.isComplexAntilinear z y).smul c
  contMDiffOn_continuousLinearMapAt_comp z y₀ :=
    ((contMDiffOn_const (c := c) (I' := 𝓘(ℝ))).smul
      (hT.contMDiffOn_continuousLinearMapAt_comp z y₀)).congr fun _ _ ↦
      ContinuousLinearMap.comp_smul _ _ _

/-- A finite sum of families of pointwise terms is a family of pointwise terms. -/
theorem sum {κ : Type*} (s : Finset κ)
    {T : κ → ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : ∀ a ∈ s, IsPointwiseTerm J (T a)) :
    IsPointwiseTerm J fun z y ↦ ∑ a ∈ s, T a z y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero C J
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hT b (Finset.mem_insert_of_mem hb))

end IsPointwiseTerm

/-- The **perturbation term of multipoint terms linear in a parameter**: for terms
`T z y ys : E →ₗ[ℝ] (T_z C →L[ℝ] T_y M)` linear in a parameter `e` of a finite-dimensional space
`E`, each `e` giving multipoint terms, the perturbation term with parameters in `E` given by
`η u z e = T z (u z) (fun k ↦ u (q k)) e`. It is the sum, over the basis `Module.finBasis ℝ E`,
of the perturbation terms of the basis vectors (`Perturbation.ofMultipoint`) read on the
coordinates. -/
def ofMultipointLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : κ → Σ i, C i)
    {T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : ∀ e, IsMultipointTerm J fun z y ys ↦ T z y ys e) : Perturbation C E J :=
  ∑ j, (ofMultipoint q (hT (Module.finBasis ℝ E j))).comp
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord j))

/-- The value of the perturbation term of multipoint terms `T z y ys` linear in a parameter:
`η u z e = T z (u z) (fun k ↦ u (q k)) e`. -/
@[simp]
theorem ofMultipointLinear_toFun_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : κ → Σ i, C i)
    {T : ∀ (z : Σ i, C i) (y : M) (_ys : κ → M),
      E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : ∀ e, IsMultipointTerm J fun z y ys ↦ T z y ys e) (u : (Σ i, C i) → M)
    (z : Σ i, C i) (e : E) :
    (ofMultipointLinear q hT).toFun u z e = T z (u z) (fun k ↦ u (q k)) e := by
  set B := Module.finBasis ℝ E
  conv_rhs => rw [← B.sum_repr e, map_sum]
  simp [ofMultipointLinear, B, sum_apply]

/-- The **perturbation term of pointwise terms linear in a parameter**: for terms
`T z y : E →ₗ[ℝ] (T_z C →L[ℝ] T_y M)` linear in a parameter `e` of a finite-dimensional space `E`,
each `e` giving pointwise terms, the perturbation term with parameters in `E` given by
`η u z e = T z (u z) e`. It is the perturbation term of the multipoint terms linear in `e` that
do not depend on the values `ys`, with no points `q k` (`Perturbation.ofMultipointLinear`). -/
def ofPointwiseLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : ∀ (z : Σ i, C i) (y : M), E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : ∀ e, IsPointwiseTerm J fun z y ↦ T z y e) : Perturbation C E J :=
  ofMultipointLinear (T := fun z y (_ : Empty → M) ↦ T z y) (Empty.elim : Empty → Σ i, C i)
    fun e ↦ (hT e).isMultipointTerm Empty

/-- The value of the perturbation term of pointwise terms `T z y` linear in a parameter:
`η u z e = T z (u z) e`. -/
@[simp]
theorem ofPointwiseLinear_toFun_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {T : ∀ (z : Σ i, C i) (y : M), E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : ∀ e, IsPointwiseTerm J fun z y ↦ T z y e) (u : (Σ i, C i) → M) (z : Σ i, C i) (e : E) :
    (ofPointwiseLinear hT).toFun u z e = T z (u z) e := by
  rw [ofPointwiseLinear, ofMultipointLinear_toFun_apply]

/-- The inhomogeneous terms `ν i` on the components `C i` of the normalization, read at the
points `z = ⟨i, x⟩`, are pointwise terms: `T z y = ν i (x, y)`. -/
theorem isPointwiseTerm_tangentHom (hn : 1 ≤ n) (ν : ∀ i, ComponentInhomogeneousTerm C J n i) :
    IsPointwiseTerm J fun z y ↦ (ν z.1).val.tangentHom (z.2, y) where
  isComplexAntilinear z y := by
    have h := (ν z.1).tangentHom_isComplexAntilinear (z.2, y)
    simp only [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt,
      ContMDiffAlmostComplexStructureFamily.freeze_const] at h
    exact h
  contMDiffOn_continuousLinearMapAt_comp z y₀ :=
    ((ν z.1).val.contMDiffOn_continuousLinearMapAt_comp_tangentHom z.2 y₀).of_le
      (by exact_mod_cast hn : (1 : WithTop ℕ∞) ≤ n)

/-- The **perturbation term of inhomogeneous terms** `ν i` on the components `C i` of the
normalization: with parameters `e : ℝ`, `η u ⟨i, x⟩ e = e • ν i (x, u ⟨i, x⟩)`. It depends on the
map `u` only through its value at the point. -/
def ofInhomogeneousTerm (hn : 1 ≤ n) (ν : ∀ i, ComponentInhomogeneousTerm C J n i) :
    Perturbation C ℝ J :=
  ofPointwise (isPointwiseTerm_tangentHom hn ν)

/-- The value of the perturbation term of inhomogeneous terms `ν i`:
`η u ⟨i, x⟩ e = e • ν i (x, u ⟨i, x⟩)`. -/
@[simp]
theorem ofInhomogeneousTerm_toFun_apply (hn : 1 ≤ n) (ν : ∀ i, ComponentInhomogeneousTerm C J n i)
    (u : (Σ i, C i) → M) (z : Σ i, C i) (e : ℝ) :
    (ofInhomogeneousTerm hn ν).toFun u z e = e • (ν z.1).val.tangentHom (z.2, u z) := by
  rw [ofInhomogeneousTerm, ofPointwise_toFun_apply]

/-- The **perturbation term of a finite family of inhomogeneous terms** `ν a i` on the
components `C i` of the normalization: with parameters `e : κ → ℝ`,
`η u ⟨i, x⟩ e = ∑ a, e a • ν a i (x, u ⟨i, x⟩)`. It is the perturbation term of the pointwise
terms `∑ a, e a • ν a i (x, y)`, linear in `e` (`Perturbation.ofPointwiseLinear`). -/
def ofInhomogeneousTerms {κ : Type*} [Fintype κ] (hn : 1 ≤ n)
    (ν : κ → ∀ i, ComponentInhomogeneousTerm C J n i) : Perturbation C (κ → ℝ) J :=
  ofPointwiseLinear (T := fun z y ↦
      Fintype.linearCombination ℝ fun a ↦ (ν a z.1).val.tangentHom (z.2, y)) fun e ↦ by
    simpa only [Fintype.linearCombination_apply] using
      IsPointwiseTerm.sum Finset.univ fun a _ ↦ (isPointwiseTerm_tangentHom hn (ν a)).smul (e a)

/-- The value of the perturbation term of a finite family of inhomogeneous terms `ν a i`:
`η u ⟨i, x⟩ e = ∑ a, e a • ν a i (x, u ⟨i, x⟩)`. -/
@[simp]
theorem ofInhomogeneousTerms_toFun_apply {κ : Type*} [Fintype κ] (hn : 1 ≤ n)
    (ν : κ → ∀ i, ComponentInhomogeneousTerm C J n i) (u : (Σ i, C i) → M) (z : Σ i, C i)
    (e : κ → ℝ) :
    (ofInhomogeneousTerms hn ν).toFun u z e = ∑ a, e a • (ν a z.1).val.tangentHom (z.2, u z) := by
  rw [ofInhomogeneousTerms, ofPointwiseLinear_toFun_apply, Fintype.linearCombination_apply]

end Perturbation

end StableMap

end SymplecticGeometry

end
