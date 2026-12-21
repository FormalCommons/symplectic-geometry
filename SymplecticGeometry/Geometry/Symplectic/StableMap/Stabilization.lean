/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.ChartSphereDivisor
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface

/-!
# Stabilizing divisors for stable maps

This file is about the divisors that stabilize the domain of a stable map
([Pardon2016], Lemmas 9.2.7–9.2.9). For now it holds Lemma 9.2.7 and the points of
the domain where Lemma 9.2.8 can place new marks.

Let `u` be a `C¹` map from the normalization `Σ i, X i` of a marked nodal curve, with countably
many second countable components, countably many flag points and countably many marks, to a
boundaryless manifold `M` modelled on a finite-dimensional space. If the differential of `u` is
injective at `z₀`, then every neighbourhood `W` of `u z₀` contains a divisor `D` without boundary
that is transverse to `u` and that `u` meets at a point of any given neighbourhood of `z₀`
(`SymplecticGeometry.StableMap.exists_divisor_isTransverse_of_injective_mfderiv`).

The divisor is a small sphere of dimension `dim M - 2` in the chart at `u z₀`, a member of the
family `SymplecticGeometry.chartSphereFamily` (`Geometry/Manifold/ChartSphere.lean`) seen as a
divisor (`SymplecticGeometry.StableMap.Divisor.Parametrization.chartSphere`). The linear map
`A` of the family is chosen so that the sphere through `u z₀` has, there, a tangent space
complementary to the range of the differential of `u`
(`SymplecticGeometry.exists_chartSphereFamily_eq_sup_range_mfderiv_eq_top`). By parametric
transversality
(`SymplecticGeometry.dense_setOf_transverse_chartSphereFamily`) generic translates of that
sphere are transverse to `u` and miss the images of the flag points and marks, and by the
persistence of transverse intersections
(`SymplecticGeometry.eventually_exists_eq_chartSphereFamily`) the translates close to it still
meet `u` near `z₀`.

[Pardon2016] proves the lemma for maps between any two manifolds, with a regular fibre of a
local projection as the submanifold; here the source is the normalization of a curve, the
transversality is that of divisors (`SymplecticGeometry.StableMap.IsTransverse`), which also asks
the divisor to miss the flag points and marks, the map only has to be `C¹`, and the divisor is a
sphere, compact and without boundary.

Lemma 9.2.8 adds marks on the components of the domain of a stable map that fail the stability
condition `2 gᵢ - 2 + nᵢ > 0`, at points where the differential of the map is injective, so that
Lemma 9.2.7 applies there. Such points exist and are all but finitely many points of the
component. The stable map is not constant on such a component
(`SymplecticGeometry.StableMap.exists_apply_ne_of_not_two_mul_surfaceGenus_sub_two_add_ncard_pos`),
since a map with finite isotropy that is constant on a component satisfies the condition there
(`TauCeti.NodalGluing.AuxiliaryAut.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_isotropy`).
A pseudoholomorphic map that is not constant on a compact connected component has finitely many
critical points there, and its differential is injective at every other point
(`SymplecticGeometry.StableMap.finite_setOf_not_injective_mfderiv`).

## Main results

* `SymplecticGeometry.StableMap.exists_divisor_isTransverse_of_injective_mfderiv`: near a point
  where the differential of `u` is injective there is a small divisor transverse to `u` that `u`
  meets near that point.
* `SymplecticGeometry.StableMap.exists_apply_ne_of_not_two_mul_surfaceGenus_sub_two_add_ncard_pos`:
  a stable map is not constant on a component that fails the stability condition.
* `SymplecticGeometry.StableMap.finite_setOf_not_injective_mfderiv` and, in the same namespace,
  `finite_setOf_not_injective_mfderiv_of_not_two_mul_surfaceGenus_sub_two_add_ncard_pos`:
  on a component where it is not constant, in particular on one that fails the stability
  condition, the differential of a stable map is injective off a finite set.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemmas 9.2.7 and 9.2.8.
-/

public section

noncomputable section

open Set Filter Metric Module TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableMap

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι Flag L : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}

/-- **A small divisor transverse to a map where its differential is injective.** Let `M` be a
smooth manifold without boundary, with a finite-dimensional model space, and `u` a `C¹` map to `M`
from the normalization of a nodal curve with countably many second countable components,
countably many flag points and countably many marks. If the differential of `u` at `z₀` is
injective, then every neighbourhood `W` of `u z₀` contains a divisor `D` with empty boundary
such that `u ⋔ D` and `u` sends a point of any given neighbourhood `V` of `z₀` into `D`.

This is the case of [Pardon2016], Lemma 9.2.7, where the source is a curve: that lemma is stated
for smooth maps between any manifolds and gives a submanifold with boundary transverse in the
usual sense. Here `u` is only `C¹`, `D` has no boundary, and it also misses the images of the
flag points and marks. -/
theorem exists_divisor_isTransverse_of_injective_mfderiv [Countable ι]
    [∀ i, SecondCountableTopology (X i)] [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (X i)] [Countable Flag]
    [Countable L] (m : Marking d L) {u : (Σ i, X i) → M} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    {z₀ : Σ i, X i} (hz₀ : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u z₀)) {W : Set M}
    (hW : W ∈ 𝓝 (u z₀)) {V : Set (Σ i, X i)} (hV : V ∈ 𝓝 z₀) :
    ∃ D : Divisor I M, IsTransverse m u D ∧ D.carrier ⊆ W ∧ D.boundary = ∅ ∧
      ∃ z ∈ V, u z ∈ D.carrier := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  set T : Submodule ℝ E := LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I u z₀ : ℂ →L[ℝ] E).toLinearMap
  have hT : finrank ℝ T = 2 :=
    (LinearMap.finrank_range_of_inj hz₀).trans Complex.finrank_real_complex
  obtain ⟨k, hE⟩ : ∃ k, finrank ℝ E = k + 2 := ⟨finrank ℝ E - 2, by
    have := T.finrank_le
    omega⟩
  -- A sphere of the family in the chart at `u z₀` through `u z₀`, transverse to `u` there.
  obtain ⟨A, hA, r, hr, U, hU, hUW, y₀, s₀, hy₀, htr⟩ :=
    exists_chartSphereFamily_eq_sup_range_mfderiv_eq_top (I := I) (n := k) (u z₀) (T := T)
      (Submodule.one_le_finrank_iff.1 (by omega)) (by omega) hW
  -- Translates of that sphere close to `s₀` still meet `u` in `V`, and generic ones are
  -- transverse to `u` and miss the images of the flag points and marks.
  have hev := eventually_exists_eq_chartSphereFamily hu.contMDiffAt
    BoundarylessManifold.isInteriorPoint hA hr (fun y ↦ hU y s₀ s₀.property) hy₀ htr
    (by rw [Complex.finrank_real_complex, hE]; ring)
  have hP : (u '' (flagPointSet d ∪ range m.point)).Countable :=
    (((countable_range _).mono (flagPointSet_eq_range d).subset).union
      (countable_range _)).image u
  have hdense := dense_setOf_transverse_chartSphereFamily hU hu
    (by rw [Complex.finrank_real_complex, hE]; simp) (by omega) hP
  obtain ⟨s, ⟨z, hzV, y, hzy⟩, hgood, hmiss⟩ :=
    ((hev V hV).and_frequently (mem_closure_iff_frequently.1 (hdense s₀))).exists
  -- That generic sphere, as a divisor.
  set p := Divisor.Parametrization.chartSphere hE (u z₀) hA hr U s fun y ↦ hU y s s.property
  have hι : ⇑p.ι = fun y ↦ chartSphereFamily I (u z₀) A r U (y, s) :=
    funext Divisor.Parametrization.chartSphere_ι_apply
  refine ⟨p.toDivisor,
    (isTransverse_iff_of_range_eq p.carrier_toDivisor.symm).2 ⟨fun _ ↦ ?_, ?_, ?_⟩,
    Divisor.Parametrization.carrier_toDivisor_chartSphere_subset (hUW · s),
    Divisor.Parametrization.boundary_toDivisor_chartSphere, z, hzV, ?_⟩
  · rw [Divisor.Parametrization.boundary_toDivisor_chartSphere]
    exact notMem_empty _
  · intro z' hz' hz'P
    rw [Divisor.Parametrization.carrier_toDivisor_chartSphere] at hz'
    obtain ⟨y', hy'⟩ := hz'
    exact hmiss y' ⟨z', hz'P, hy'.symm⟩
  · intro z' y' hy'
    rw [hι]
    exact hgood y' z' (by rw [← hy', hι])
  · rw [Divisor.Parametrization.carrier_toDivisor_chartSphere]
    exact ⟨y, hzy.symm⟩

/-! ### Unstable components of a stable map -/

section UnstableComponent

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {g n : ℕ}
  {β : secondHomology M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **A stable map is not constant on an unstable component.** If a component `X i` of the
domain of a stable map fails the stability condition `2 gᵢ - 2 + nᵢ > 0`, for its genus `gᵢ` and
its number `nᵢ` of special points, the map takes two different values on it. -/
theorem exists_apply_ne_of_not_two_mul_surfaceGenus_sub_two_add_ncard_pos
    (x : StableMap Jfam g n β) {i : x.curve.ι}
    (hi : ¬ 0 < 2 * (surfaceGenus (x.curve.X i) : ℤ) - 2 +
      (x.curve.marking.specialPoints i).ncard) :
    ∃ z w : x.curve.X i, x.u ⟨i, z⟩ ≠ x.u ⟨i, w⟩ := by
  have := x.finite_isotropy
  by_contra! h
  exact hi (AuxiliaryAut.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_isotropy h)

/-- **The differential of a stable map is injective off a finite set of a nonconstant
component.** If a stable map is not constant on the component `X i` of its domain, its real
differential at `⟨i, z⟩` is injective for all but finitely many `z : X i`: being
pseudoholomorphic, the map has finitely many critical points on the compact connected
component (`TauCeti.finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic`), and a nonzero
differential is complex linear, hence injective
(`TauCeti.IsPseudoholomorphicAt.injective_mfderiv_iff_ne_zero`). -/
theorem finite_setOf_not_injective_mfderiv (x : StableMap Jfam g n β) {i : x.curve.ι}
    (hne : ∃ z w : x.curve.X i, x.u ⟨i, z⟩ ≠ x.u ⟨i, w⟩) :
    {z : x.curve.X i | ¬ Function.Injective (mfderiv 𝓘(ℝ, ℂ) I x.u ⟨i, z⟩)}.Finite := by
  refine (finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic ((x.contMDiff i).of_le (by simp))
    (x.isPseudoholomorphic i) hne).subset fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq] at hz ⊢
  rw [mfderiv_sigma, Function.comp_def] at hz
  exact not_not.1
    (mt ((x.isPseudoholomorphic i).isPseudoholomorphicAt z).injective_mfderiv_iff_ne_zero.2 hz)

/-- **The differential of a stable map is injective off a finite set of an unstable
component.** If a component `X i` of the domain of a stable map fails the stability condition
`2 gᵢ - 2 + nᵢ > 0`, the real differential of the map at `⟨i, z⟩` is injective for all but
finitely many `z : X i`. -/
theorem finite_setOf_not_injective_mfderiv_of_not_two_mul_surfaceGenus_sub_two_add_ncard_pos
    (x : StableMap Jfam g n β) {i : x.curve.ι}
    (hi : ¬ 0 < 2 * (surfaceGenus (x.curve.X i) : ℤ) - 2 +
      (x.curve.marking.specialPoints i).ncard) :
    {z : x.curve.X i | ¬ Function.Injective (mfderiv 𝓘(ℝ, ℂ) I x.u ⟨i, z⟩)}.Finite :=
  x.finite_setOf_not_injective_mfderiv
    (x.exists_apply_ne_of_not_two_mul_surfaceGenus_sub_two_add_ncard_pos hi)

end UnstableComponent

end StableMap

end SymplecticGeometry

end
