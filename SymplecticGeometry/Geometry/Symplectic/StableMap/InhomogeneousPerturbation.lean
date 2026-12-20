/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# Perturbation terms from inhomogeneous terms

A perturbation term `SymplecticGeometry.StableMap.Perturbation C E J` of the Cauchy–Riemann
equation may depend on all of the map `u`. This file builds those that depend on `u` only through
its value `u z` at the point:

* `SymplecticGeometry.StableMap.Perturbation.IsPointwiseTerm`: the conditions on a family of maps
  `T z y : T_z C →L[ℝ] T_y M`, for `z` in the normalization `Σ i, C i` and `y ∈ M`: each is
  complex antilinear for the complex structure of the component of `z` and for `J y`, and at each
  fixed `z` it is `C¹` in `y`, read in the trivializations of the tangent bundle of `M`. Nothing is
  asked of its dependence on `z`;
* `SymplecticGeometry.StableMap.Perturbation.ofPointwise`: from such a family, the perturbation
  with parameters `e : ℝ` given by `η u z e = e • T z (u z)`.

Its derivative along a smooth family of maps is read in the extended chart of `M` at `u 0 z`, in
which, near `t = 0`, the term is `e t • R (u t z)` for the reading `R` of `T z` in the
trivialization of the tangent bundle of `M` at `u 0 z`; on the chart source that trivialization is
the derivative of the extended chart (`TangentBundle.continuousLinearMapAt_trivializationAt`).

Tau Ceti's inhomogeneous terms `TauCeti.InhomogeneousTerm j J` are `Cⁿ` sections `ν` over a
product `P × M` of the bundle of real-linear maps `T_p P → T_y M`, antilinear for an almost
complex structure `j` of the domain `P` and a family `J` of almost complex structures of `M`
parametrized by `P × M` (McDuff–Salamon, Appendix B). Taking for `P` each component `C i` of the
normalization, with its complex structure, and for the family the constant family of the almost
complex structure `J` of `M`, such terms read at a point give families of the first kind for
`n ≥ 1` (`SymplecticGeometry.StableMap.Perturbation.isPointwiseTerm_tangentHom`, by
`TauCeti.DomainDependentHomSection.contMDiffOn_continuousLinearMapAt_comp_tangentHom`), hence:

* `SymplecticGeometry.StableMap.Perturbation.ofInhomogeneousTerm`: from one term `ν i` on each
  component, the perturbation with parameters `e : ℝ` given by
  `η u ⟨i, x⟩ e = e • ν i (x, u ⟨i, x⟩)`;
* `SymplecticGeometry.StableMap.Perturbation.ofInhomogeneousTerms`: from a finite family
  `ν a i` of such terms, the perturbation with parameters `e : κ → ℝ` given by
  `η u ⟨i, x⟩ e = ∑ a, e a • ν a i (x, u ⟨i, x⟩)`, the sum of the terms of the first kind read on
  the coordinates of `e` (`SymplecticGeometry.StableMap.Perturbation.comp`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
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

/-- The reading of the term `T z y`, as a function of `y`, in the trivialization of the tangent
bundle of `M` at `y₀`. -/
private def chartReading
    (T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y)
    (z : Σ i, C i) (y₀ : M) : M → ℂ →L[ℝ] E' := fun y ↦
  ((trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ y).comp (T z y)

omit [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] in
private theorem chartReading_apply
    (T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y)
    (z : Σ i, C i) (y₀ y : M) (v : ℂ) :
    chartReading T z y₀ y v =
      (trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ y (T z y v) :=
  (rfl)

omit [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] in
/-- Near `t = 0`, the chart reading at `u 0 z` of `t ↦ e t • T z (u t z)` is `e t • R (u t z)`
for the reading `R` of `T z` in the trivialization at `u 0 z`. -/
private theorem sectionInChart_eventuallyEq
    (T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y)
    {u : ℝ → (Σ i, C i) → M} (e : ℝ → ℝ) (hu : IsSmoothFamily I u) (z : Σ i, C i) :
    sectionInChart (u 0 z) u (fun t w ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (T w (u t w)) (e t)) z
      =ᶠ[𝓝 0] fun t ↦ e t • chartReading T z (u 0 z) (u t z) := by
  filter_upwards [(hu.continuous z).continuousAt.preimage_mem_nhds
    ((chartAt H' (u 0 z)).open_source.mem_nhds (mem_chart_source H' (u 0 z)))] with t ht
  ext v
  refine (sectionInChart_apply _ _ _ _ _ v).trans ?_
  rw [smul_apply, chartReading_apply, TangentBundle.continuousLinearMapAt_trivializationAt ht]
  exact map_smul _ (e t) _

/-- The derivative at `0` of `t ↦ e t • R (u t z)`, for the reading `R` of `T z` in the
trivialization at `u 0 z`: it is `e 0 • dR (ξ z) + ė • R (u 0 z)` for the variation `ξ` of `u`
and `ė = ∂_t e t` at `t = 0`. -/
private theorem hasDerivAt_smul_chartReading
    {T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsPointwiseTerm J T) {u : ℝ → (Σ i, C i) → M} {e : ℝ → ℝ}
    (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e) (z : Σ i, C i) :
    HasDerivAt (fun t ↦ e t • chartReading T z (u 0 z) (u t z))
      (e 0 • mvfderiv I (chartReading T z (u 0 z)) (u 0 z) (variation I u z) +
        deriv e 0 • chartReading T z (u 0 z) (u 0 z)) 0 := by
  have hR : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] E') (chartReading T z (u 0 z)) (u 0 z) :=
    ((hT.contMDiffOn_continuousLinearMapAt_comp z (u 0 z)).contMDiffAt
      ((chartAt H' (u 0 z)).open_source.mem_nhds
        (mem_chart_source H' (u 0 z)))).mdifferentiableAt one_ne_zero
  have hγ : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0 :=
    ((hu.contMDiffAt (n := 1) z.1 (0, z.2)).comp (0 : ℝ)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hd : HasDerivAt (chartReading T z (u 0 z) ∘ fun t ↦ u t z)
      (mvfderiv I (chartReading T z (u 0 z)) (u 0 z) (variation I u z)) 0 := by
    rw [variation_apply]
    exact TauCeti.Manifold.hasDerivAt_comp_curve hR
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)
  exact (he.differentiable (by simp) 0).hasDerivAt.smul hd

/-- The **perturbation term of pointwise terms** `T z y`, which depends on the map `u` only through
its value at the point: with parameters `e : ℝ`, `η u z e = e • T z (u z)`. -/
def ofPointwise
    {T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsPointwiseTerm J T) : Perturbation C ℝ J where
  toFun u z := (ContinuousLinearMap.id ℝ ℝ).smulRight (T z (u z))
  isComplexAntilinear u z e := by
    simpa using (hT.isComplexAntilinear z (u z)).smul e
  differentiableAt_sectionInChart u e z hu he :=
    (hasDerivAt_smul_chartReading hT hu he z).differentiableAt.congr_of_eventuallyEq
      (sectionInChart_eventuallyEq T e hu z)
  exists_linearMap_sectionDeriv_eq u₀ e₀ z := by
    set R := chartReading T z (u₀ z)
    refine ⟨e₀ • ((mvfderiv I R (u₀ z)).toLinearMap ∘ₗ
        LinearMap.proj z ∘ₗ LinearMap.fst ℝ _ ℝ) +
      LinearMap.smulRight (LinearMap.snd ℝ (∀ w, TangentSpace I (u₀ w)) ℝ) (R (u₀ z)),
      fun u e hu he h0 he0 ↦ ?_⟩
    subst h0 he0
    exact (sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt).trans
      ((hasDerivAt_smul_chartReading hT hu he z).congr_of_eventuallyEq
        (sectionInChart_eventuallyEq T e hu z)).deriv

/-- The value of the perturbation term of pointwise terms `T z y`: `η u z e = e • T z (u z)`. -/
@[simp]
theorem ofPointwise_toFun_apply
    {T : ∀ (z : Σ i, C i) (y : M), TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y}
    (hT : IsPointwiseTerm J T) (u : (Σ i, C i) → M) (z : Σ i, C i) (e : ℝ) :
    (ofPointwise hT).toFun u z e = e • T z (u z) :=
  (rfl)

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
`η u ⟨i, x⟩ e = ∑ a, e a • ν a i (x, u ⟨i, x⟩)`. -/
def ofInhomogeneousTerms {κ : Type*} [Fintype κ] (hn : 1 ≤ n)
    (ν : κ → ∀ i, ComponentInhomogeneousTerm C J n i) : Perturbation C (κ → ℝ) J :=
  ∑ a, (ofInhomogeneousTerm hn (ν a)).comp (ContinuousLinearMap.proj a)

/-- The value of the perturbation term of a finite family of inhomogeneous terms `ν a i`:
`η u ⟨i, x⟩ e = ∑ a, e a • ν a i (x, u ⟨i, x⟩)`. -/
@[simp]
theorem ofInhomogeneousTerms_toFun_apply {κ : Type*} [Fintype κ] (hn : 1 ≤ n)
    (ν : κ → ∀ i, ComponentInhomogeneousTerm C J n i) (u : (Σ i, C i) → M) (z : Σ i, C i)
    (e : κ → ℝ) :
    (ofInhomogeneousTerms hn ν).toFun u z e = ∑ a, e a • (ν a z.1).val.tangentHom (z.2, u z) := by
  rw [ofInhomogeneousTerms, toFun_sum, sum_apply]
  simp

end Perturbation

end StableMap

end SymplecticGeometry

end
