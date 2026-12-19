/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Perturbation terms from inhomogeneous terms

Tau Ceti's inhomogeneous terms `TauCeti.InhomogeneousTerm j J` are `Cⁿ` sections `ν` over a
product `P × M` of the bundle of real-linear maps `T_p P → T_y M`, antilinear for an almost
complex structure `j` of the domain `P` and a family `J` of almost complex structures of `M`
parametrized by `P × M` (McDuff–Salamon, Appendix B). Taking for `P` each component `C i` of the
normalization `Σ i, C i` of a nodal curve, with its complex structure, and for the family the
constant family of the almost complex structure `J` of `M`, such terms give perturbation terms
`SymplecticGeometry.StableMap.Perturbation C E J` of the Cauchy–Riemann equation:

* `SymplecticGeometry.StableMap.Perturbation.ofInhomogeneousTerm`: from one term `ν i` on each
  component, the perturbation with parameters `e : ℝ` given by
  `η u ⟨i, x⟩ e = e • ν i (x, u ⟨i, x⟩)`;
* `SymplecticGeometry.StableMap.Perturbation.ofInhomogeneousTerms`: from a finite family
  `ν a i` of such terms, the perturbation with parameters `e : κ → ℝ` given by
  `η u ⟨i, x⟩ e = ∑ a, e a • ν a i (x, u ⟨i, x⟩)`, the sum of the terms of the first kind read on
  the coordinates of `e` (`SymplecticGeometry.StableMap.Perturbation.comp`).

These terms depend on the map `u` only through its value `u z` at the point. Their derivative
along a smooth family of maps is read in the extended chart of `M` at `u 0 z`, in which, near
`t = 0`, the term is `e t • R (u t z)` for the reading `R` of `ν i (x, ·)` in the trivialization
of the tangent bundle of `M` at `u 0 z`; on the chart source that trivialization is the derivative
of the extended chart (`TangentBundle.continuousLinearMapAt_trivializationAt`). That `R` is `Cⁿ`
on the chart source is
`TauCeti.DomainDependentHomSection.contMDiffOn_continuousLinearMapAt_comp_tangentHom`: Tau Ceti's
`TauCeti.DomainDependentHomSection.contMDiffOn_inCoordinates` at a fixed point of the domain,
with the trivialization of the domain's tangent bundle undone.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.DomainDependentHomSection

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] {n : ℕ∞}

/-- A `Cⁿ` section `A` over `P × M` of the bundle of linear maps `T_x P → T_y M`, at a fixed
point `x` of `P` and read in the trivialization of the tangent bundle of `M` at `y₀`, is `Cⁿ` on
the chart source at `y₀`. On that set the trivialization is the derivative of the extended chart
at `y₀` (`TangentBundle.continuousLinearMapAt_trivializationAt`). -/
theorem contMDiffOn_continuousLinearMapAt_comp_tangentHom
    (A : DomainDependentHomSection I M IP P n) (x : P) (y₀ : M) :
    ContMDiffOn (M' := EP →L[ℝ] E) I 𝓘(ℝ, EP →L[ℝ] E) n
      (fun y : M ↦ ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y).comp
        (A.tangentHom (x, y)))
      (chartAt H y₀).source := by
  -- The reading in the trivializations at `x` and `y₀`, followed by the trivialization at `x`
  -- on the domain, which undoes its inverse there.
  have h := ((A.contMDiffOn_inCoordinates x y₀).comp (contMDiffOn_const.prodMk contMDiffOn_id)
    fun y hy ↦ ⟨mem_chart_source HP x, hy⟩).clm_comp (F₂ := EP)
      (contMDiffOn_const (M' := EP →L[ℝ] EP)
        (c := (trivializationAt EP (TangentSpace IP) x).continuousLinearMapAt ℝ x))
  refine h.congr fun y _ ↦ ?_
  ext v
  -- Both sides are `T (A (x, y) w)`, with `w = v` on the left and `w` the image of `v` under the
  -- trivialization at `x` and its inverse on the right.
  exact (congrArg ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y)
    (tangentHom_apply A (x, y) v)).trans
    (congrArg ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y)
      (congrArg (A (x, y)) (Trivialization.symmL_continuousLinearMapAt _
        (FiberBundle.mem_baseSet_trivializationAt' x) v)).symm)

end TauCeti.DomainDependentHomSection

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

/-- The reading of the term `ν i (x, y)` at `z = ⟨i, x⟩`, as a function of `y`, in the
trivialization of the tangent bundle of `M` at `y₀`. -/
private def chartReading (ν : ∀ i, ComponentInhomogeneousTerm C J n i) (z : Σ i, C i) (y₀ : M) :
    M → ℂ →L[ℝ] E' := fun y ↦
  ((trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ y).comp
    ((ν z.1).val.tangentHom (z.2, y))

private theorem chartReading_apply (ν : ∀ i, ComponentInhomogeneousTerm C J n i)
    (z : Σ i, C i) (y₀ y : M) (v : ℂ) :
    chartReading ν z y₀ y v =
      (trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ y
        ((ν z.1).val.tangentHom (z.2, y) v) :=
  (rfl)

/-- Near `t = 0`, the chart reading at `u 0 z` of `t ↦ e t • ν i (x, u t z)`, for `z = ⟨i, x⟩`,
is `e t • R (u t z)` for the reading `R` of `ν i (x, ·)` in the trivialization at `u 0 z`. -/
private theorem sectionInChart_eventuallyEq (ν : ∀ i, ComponentInhomogeneousTerm C J n i)
    {u : ℝ → (Σ i, C i) → M} (e : ℝ → ℝ) (hu : IsSmoothFamily I u) (z : Σ i, C i) :
    sectionInChart (u 0 z) u (fun t w ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight ((ν w.1).val.tangentHom (w.2, u t w)) (e t)) z
      =ᶠ[𝓝 0] fun t ↦ e t • chartReading ν z (u 0 z) (u t z) := by
  filter_upwards [(hu.continuous z).continuousAt.preimage_mem_nhds
    ((chartAt H' (u 0 z)).open_source.mem_nhds (mem_chart_source H' (u 0 z)))] with t ht
  ext v
  refine (sectionInChart_apply _ _ _ _ _ v).trans ?_
  rw [smul_apply, chartReading_apply, TangentBundle.continuousLinearMapAt_trivializationAt ht]
  exact map_smul _ (e t) _

/-- The derivative at `0` of `t ↦ e t • R (u t z)`, for `z = ⟨i, x⟩` and the reading `R` of
`ν i (x, ·)` in the trivialization at `u 0 z`: it is `e 0 • dR (ξ z) + ė • R (u 0 z)` for the
variation `ξ` of `u` and `ė = ∂_t e t` at `t = 0`. -/
private theorem hasDerivAt_smul_chartReading (hn : 1 ≤ n)
    (ν : ∀ i, ComponentInhomogeneousTerm C J n i) {u : ℝ → (Σ i, C i) → M} {e : ℝ → ℝ}
    (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e) (z : Σ i, C i) :
    HasDerivAt (fun t ↦ e t • chartReading ν z (u 0 z) (u t z))
      (e 0 • mvfderiv I (chartReading ν z (u 0 z)) (u 0 z) (variation I u z) +
        deriv e 0 • chartReading ν z (u 0 z) (u 0 z)) 0 := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    rintro h
    have : n = 0 := by exact_mod_cast h
    simp [this] at hn
  have hR : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] E') (chartReading ν z (u 0 z)) (u 0 z) :=
    (((ν z.1).val.contMDiffOn_continuousLinearMapAt_comp_tangentHom z.2
      (u 0 z)).contMDiffAt ((chartAt H' (u 0 z)).open_source.mem_nhds
        (mem_chart_source H' (u 0 z)))).mdifferentiableAt hn0
  have hγ : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0 :=
    ((hu.contMDiffAt (n := 1) z.1 (0, z.2)).comp (0 : ℝ)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have h1 : mvfderiv 𝓘(ℝ) (chartReading ν z (u 0 z) ∘ fun t ↦ u t z) 0 (1 : ℝ) =
      mvfderiv I (chartReading ν z (u 0 z)) (u 0 z) (variation I u z) := by
    rw [variation_def]
    exact mvfderiv_comp_apply 0 hR hγ (1 : ℝ)
  have hd : HasDerivAt (chartReading ν z (u 0 z) ∘ fun t ↦ u t z)
      (mvfderiv I (chartReading ν z (u 0 z)) (u 0 z) (variation I u z)) 0 := by
    rw [← h1, mvfderiv_apply_one_eq_deriv]
    exact (mdifferentiableAt_iff_differentiableAt.1 (hR.comp (0 : ℝ) hγ)).hasDerivAt
  exact (he.differentiable (by simp) 0).hasDerivAt.smul hd

/-- The **perturbation term of inhomogeneous terms** `ν i` on the components `C i` of the
normalization: with parameters `e : ℝ`, `η u ⟨i, x⟩ e = e • ν i (x, u ⟨i, x⟩)`. It depends on the
map `u` only through its value at the point. -/
def ofInhomogeneousTerm (hn : 1 ≤ n) (ν : ∀ i, ComponentInhomogeneousTerm C J n i) :
    Perturbation C ℝ J where
  toFun u z := (ContinuousLinearMap.id ℝ ℝ).smulRight ((ν z.1).val.tangentHom (z.2, u z))
  isComplexAntilinear u z e := isComplexAntilinear_of_apply fun v ↦ by
    have h := InhomogeneousTerm.tangentHom_apply_j (ν z.1) (z.2, u z) v
    rw [SmoothAlmostComplexStructure.toContMDiff_apply,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply] at h
    simp only [ContMDiffAlmostComplexStructureFamily.const_toEndomorphism_apply,
      SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at h
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_apply, map_smul]
    exact (congrArg (e • ·) h).trans (smul_neg e _)
  differentiableAt_sectionInChart u e z hu he :=
    (hasDerivAt_smul_chartReading hn ν hu he z).differentiableAt.congr_of_eventuallyEq
      (sectionInChart_eventuallyEq ν e hu z)
  exists_linearMap_sectionDeriv_eq u₀ e₀ z := by
    set R := chartReading ν z (u₀ z)
    refine ⟨e₀ • ((mvfderiv I R (u₀ z)).toLinearMap ∘ₗ
        LinearMap.proj z ∘ₗ LinearMap.fst ℝ _ ℝ) +
      LinearMap.smulRight (LinearMap.snd ℝ (∀ w, TangentSpace I (u₀ w)) ℝ) (R (u₀ z)),
      fun u e hu he h0 he0 ↦ ?_⟩
    subst h0 he0
    exact (sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt).trans
      ((hasDerivAt_smul_chartReading hn ν hu he z).congr_of_eventuallyEq
        (sectionInChart_eventuallyEq ν e hu z)).deriv

/-- The value of the perturbation term of inhomogeneous terms `ν i`:
`η u ⟨i, x⟩ e = e • ν i (x, u ⟨i, x⟩)`. -/
@[simp]
theorem ofInhomogeneousTerm_toFun_apply (hn : 1 ≤ n) (ν : ∀ i, ComponentInhomogeneousTerm C J n i)
    (u : (Σ i, C i) → M) (z : Σ i, C i) (e : ℝ) :
    (ofInhomogeneousTerm hn ν).toFun u z e = e • (ν z.1).val.tangentHom (z.2, u z) :=
  (rfl)

/-- The value of a finite sum of perturbation terms is the sum of their values. -/
theorem toFun_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}
    (s : Finset κ) (η : κ → Perturbation C E J) (u : (Σ i, C i) → M) (z : Σ i, C i) :
    (∑ a ∈ s, η a).toFun u z = ∑ a ∈ s, (η a).toFun u z :=
  map_sum (⟨⟨fun η : Perturbation C E J ↦ η.toFun u z, rfl⟩, fun _ _ ↦ rfl⟩ :
    Perturbation C E J →+ _) η s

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
