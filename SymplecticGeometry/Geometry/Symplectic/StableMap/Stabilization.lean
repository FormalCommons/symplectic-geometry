/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.ChartSphereDivisor

/-!
# Stabilizing divisors for stable maps

This file is about the divisors that stabilize the domain of a stable map
([Pardon2016], Lemmas 9.2.7–9.2.9). For now it holds the first step.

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

## Main results

* `SymplecticGeometry.StableMap.exists_divisor_isTransverse_of_injective_mfderiv`: near a point
  where the differential of `u` is injective there is a small divisor transverse to `u` that `u`
  meets near that point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.7.
-/

public section

noncomputable section

open Set Filter Metric Module TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff Topology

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

end StableMap

end SymplecticGeometry

end
