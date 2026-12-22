/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.ChartSphereDivisor
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.RiemannSurface

/-!
# Stabilizing divisors for stable maps

This file is about the divisors that stabilize the domain of a stable map
([Pardon2016], Lemmas 9.2.7–9.2.9). For now it holds Lemmas 9.2.7 and 9.2.8.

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
A pseudoholomorphic map that is not constant on a compact connected component has injective
differential at all but finitely many points of it
(`TauCeti.finite_setOf_not_injective_mfderiv_of_isPseudoholomorphic`), and the differential of
the stable map at a point of `X i` is that of its restriction to `X i`
(`SymplecticGeometry.StableMap.finite_setOf_not_injective_mfderiv`).

The divisor of Lemma 9.2.8 (`SymplecticGeometry.StableMap.exists_divisor_stabilizes`) is built
one small divisor at a time. Given a divisor `D` without boundary transverse to the map and an
unstable component, take a point of that component where the differential is injective and that
the map does not send into `D`; Lemma 9.2.7 gives a divisor in the complement of `D` that the
map meets on that component, and its union with `D` (`SymplecticGeometry.StableMap.Divisor.union`)
is again transverse. Three rounds over the unstable components give each of them at least three
points sent into the divisor. Those points, numbered, are added as auxiliary marks
(`TauCeti.NodalGluing.Marking.sumElim`); a component that was stable stays so, since its special
points only grow, and an unstable one, of genus at most one, now has at least three special
points.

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
* `SymplecticGeometry.StableMap.exists_divisor_stabilizes`: a stable map has a divisor without
  boundary transverse to it whose preimage, made into auxiliary marks, makes the domain a stable
  curve.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemmas 9.2.7 and 9.2.8.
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
differential at `⟨i, z⟩` is injective for all but finitely many `z : X i`. -/
theorem finite_setOf_not_injective_mfderiv (x : StableMap Jfam g n β) {i : x.curve.ι}
    (hne : ∃ z w : x.curve.X i, x.u ⟨i, z⟩ ≠ x.u ⟨i, w⟩) :
    {z : x.curve.X i | ¬ Function.Injective (mfderiv 𝓘(ℝ, ℂ) I x.u ⟨i, z⟩)}.Finite := by
  refine (finite_setOf_not_injective_mfderiv_of_isPseudoholomorphic
    ((x.contMDiff i).of_le (by simp)) (x.isPseudoholomorphic i) hne).subset fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq, mfderiv_sigma, Function.comp_def] at hz
  -- The two sides differ only in the tangent spaces at `⟨i, z⟩` and at `z`, both `ℂ`.
  exact hz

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

/-! ### A divisor that stabilizes the domain of a stable map -/

section Stabilizes

variable [T2Space M] {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {g n : ℕ}
  {β : secondHomology M}

/-- **One more point in the divisor.** If a stable map is not constant on the component `X i`,
every divisor `D` without boundary transverse to it lies in a larger one, also without boundary
and transverse to the map, that the map meets at a point of `X i` which it does not send into
`D`. -/
private theorem exists_divisor_superset (x : StableMap Jfam g n β) {i : x.curve.ι}
    (hne : ∃ z w : x.curve.X i, x.u ⟨i, z⟩ ≠ x.u ⟨i, w⟩) {D : Divisor I M}
    (hD : IsTransverse x.curve.marking x.u D) (hb : D.boundary = ∅) :
    ∃ D' : Divisor I M, IsTransverse x.curve.marking x.u D' ∧ D'.boundary = ∅ ∧
      D.carrier ⊆ D'.carrier ∧
        ∃ z : x.curve.X i, x.u ⟨i, z⟩ ∈ D'.carrier ∧ x.u ⟨i, z⟩ ∉ D.carrier := by
  have : Nontrivial (x.curve.X i) := by
    obtain ⟨z, w, h⟩ := hne
    exact ⟨z, w, fun hzw ↦ h (hzw ▸ rfl)⟩
  have : ∀ j, IsManifold 𝓘(ℝ, ℂ) 1 (x.curve.X j) := fun j ↦
    IsManifold.restrictScalars_of_ne_zero 1 (m := ∞) (by simp) inferInstance
  have : ∀ j, SecondCountableTopology (x.curve.X j) := fun j ↦
    ChartedSpace.secondCountable_of_sigmaCompact ℂ (x.curve.X j)
  have hu : ContMDiff 𝓘(ℝ, ℂ) I 1 x.u :=
    contMDiff_sigma_iff.2 fun j ↦ (x.contMDiff j).of_le (by simp)
  -- A point of `X i` where the differential is injective and that is not sent into `D`.
  obtain ⟨z₀, -, hz₀⟩ := (dense_univ.sdiff_finite ((x.finite_setOf_not_injective_mfderiv hne).union
    ((finite_transversePoints hD x.continuous_u).preimage sigma_mk_injective.injOn))).nonempty
  simp only [mem_union, mem_ofPred_eq, mem_preimage, mem_transversePoints, not_or, not_not] at hz₀
  obtain ⟨D₁, hD₁, hW, hb₁, z, hz, hzD₁⟩ := exists_divisor_isTransverse_of_injective_mfderiv
    x.curve.marking hu hz₀.1 (D.isCompact_carrier.isClosed.compl_mem_nhds hz₀.2)
    ((isOpen_sigma_fst_preimage {i}).mem_nhds rfl)
  have hd : Disjoint D.carrier D₁.carrier := disjoint_compl_right.mono_right hW
  obtain ⟨j, z⟩ := z
  obtain rfl : j = i := hz
  exact ⟨D.union D₁ hb hb₁ hd, hD.union hD₁, Divisor.boundary_union,
    by rw [Divisor.carrier_union]; exact subset_union_left, z,
    by rw [Divisor.carrier_union]; exact Or.inr hzD₁, fun h ↦ hd.notMem_of_mem_left h hzD₁⟩

/-- Every component of the domain of a stable map that fails the stability condition can be
given, for any `k`, at least `k` points sent into a common divisor without boundary transverse to
the map. -/
private theorem exists_divisor_le_ncard (x : StableMap Jfam g n β) (k : ℕ) :
    ∃ D : Divisor I M, IsTransverse x.curve.marking x.u D ∧ D.boundary = ∅ ∧
      ∀ i, ¬ 0 < 2 * (surfaceGenus (x.curve.X i) : ℤ) - 2 +
        (x.curve.marking.specialPoints i).ncard →
          k ≤ (Sigma.mk i ⁻¹' transversePoints x.u D).ncard := by
  induction k with
  | zero => exact ⟨∅, isTransverse_empty, Divisor.boundary_empty, fun _ _ ↦ Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨D, hD, hb, hk⟩ := ih
    -- Enlarge `D` once on each unstable component, one component after another.
    have key (s : Finset x.curve.ι) : ∃ D' : Divisor I M, IsTransverse x.curve.marking x.u D' ∧
        D'.boundary = ∅ ∧ D.carrier ⊆ D'.carrier ∧ ∀ i ∈ s,
          ¬ 0 < 2 * (surfaceGenus (x.curve.X i) : ℤ) - 2 +
            (x.curve.marking.specialPoints i).ncard →
              ∃ z : x.curve.X i, x.u ⟨i, z⟩ ∈ D'.carrier ∧ x.u ⟨i, z⟩ ∉ D.carrier := by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨D, hD, hb, subset_rfl, by simp⟩
      | insert a s _ ih =>
        obtain ⟨D', hD', hb', hsub, hs⟩ := ih
        by_cases ha : 0 < 2 * (surfaceGenus (x.curve.X a) : ℤ) - 2 +
            (x.curve.marking.specialPoints a).ncard
        · refine ⟨D', hD', hb', hsub, fun i hi hi' ↦ ?_⟩
          obtain rfl | hi := Finset.mem_insert.1 hi
          · exact (hi' ha).elim
          · exact hs i hi hi'
        obtain ⟨D'', hD'', hb'', hsub', z, hz, hzD'⟩ := x.exists_divisor_superset
          (x.exists_apply_ne_of_not_two_mul_surfaceGenus_sub_two_add_ncard_pos ha) hD' hb'
        refine ⟨D'', hD'', hb'', hsub.trans hsub', fun i hi hi' ↦ ?_⟩
        obtain rfl | hi := Finset.mem_insert.1 hi
        · exact ⟨z, hz, fun h ↦ hzD' (hsub h)⟩
        · obtain ⟨w, hw, hwD⟩ := hs i hi hi'
          exact ⟨w, hsub' hw, hwD⟩
    obtain ⟨D', hD', hb', hsub, hs⟩ := key Finset.univ
    refine ⟨D', hD', hb', fun i hi ↦ (hk i hi).trans_lt ?_⟩
    obtain ⟨z, hz, hzD⟩ := hs i (Finset.mem_univ i) hi
    exact ncard_lt_ncard ⟨fun w hw ↦ mem_transversePoints.2 (hsub (mem_transversePoints.1 hw)),
      fun h ↦ hzD (mem_transversePoints.1 (h (mem_transversePoints.2 hz)))⟩
      ((finite_transversePoints hD' x.continuous_u).preimage sigma_mk_injective.injOn)

/-- **A divisor that stabilizes the domain of a stable map.** For a stable map `x` to a Hausdorff
manifold without boundary with a finite-dimensional model, there are a divisor `D` without
boundary with `x.u ⋔ D`, a number `r`, and a marking `m'` of the domain of `x` by `n` ordered and
`r` auxiliary labels, whose ordered marks are those of `x` and whose auxiliary marks are exactly
the points that `x.u` sends into `D`, such that the domain marked by `m'` is a stable domain
curve of genus `g`.

This is [Pardon2016], Lemma 9.2.8, with the preimage of the divisor made into marks as the
thickened maps of `SymplecticGeometry.StableMap.ThickenedMap` take them; here the divisor also
has no boundary. -/
theorem exists_divisor_stabilizes (x : StableMap Jfam g n β) :
    ∃ D : Divisor I M, IsTransverse x.curve.marking x.u D ∧ D.boundary = ∅ ∧
      ∃ (r : ℕ) (m' : Marking x.curve.data (Fin n ⊕ Fin r)),
        (∀ a, m'.point (.inl a) = x.curve.marking.point (.inl a)) ∧
        range (fun k ↦ m'.point (.inr k)) = transversePoints x.u D ∧
        IsStableDomainCurve g { x.curve with marking := m' } := by
  obtain ⟨D, hD, hb, h3⟩ := x.exists_divisor_le_ncard 3
  have hfin := finite_transversePoints hD x.continuous_u
  have := hfin.fintype
  -- The points sent into `D`, numbered, become the auxiliary marks.
  set e := Fintype.equivFin (transversePoints x.u D)
  set y : Fin (Fintype.card (transversePoints x.u D)) → Σ i, x.curve.X i :=
    fun k ↦ (e.symm k).val
  have hy : range y = transversePoints x.u D :=
    (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have hs (k) : y k ∉ flagPointSet x.curve.data ∧
      ∀ a, y k ≠ (x.curve.marking.reindex .inl).point a := by
    have h := hD.notMem_flagPointSet_union_range (y k) (mem_transversePoints.1 (e.symm k).property)
    simp only [mem_union, mem_range, not_or, not_exists] at h
    exact ⟨h.1, fun a ha ↦ h.2 (.inl a)
      (by rw [ha, Marking.point_reindex, Function.Embedding.inl_apply])⟩
  set m' := (x.curve.marking.reindex .inl).sumElim y
    (Subtype.val_injective.comp e.symm.injective) hs
  have hsp (i : x.curve.ι) : m'.specialPoints i =
      x.curve.marking.specialPoints i ∪ Sigma.mk i ⁻¹' transversePoints x.u D := by
    rw [Marking.specialPoints_sumElim, hy, Marking.specialPoints_reindex_of_forall_notMem_range]
    rintro (a | a) ha
    exacts [(ha ⟨a, rfl⟩).elim, a.elim]
  refine ⟨D, hD, hb, _, m', fun a ↦ by simp [m'], by simpa [m'] using hy, ?_⟩
  refine isStableDomainCurve_iff.2 ⟨.mk ?_, fun i ↦ ?_⟩
  · -- Forgetting the auxiliary marks gives back the marking of `x`.
    have hm : m'.reindex ((Function.Embedding.refl (Fin n)).sumMap Function.Embedding.ofIsEmpty) =
        x.curve.marking := Marking.ext fun
      | .inl a => by simp [m']
      | .inr a => a.elim
    -- `change`: the curve built with `m'` has the components of `x.curve` and the marks `m'`
    change (dualGraph (fun i ↦ surfaceGenus (x.curve.X i)) m').arithmeticGenus = g
    rw [← DualGraph.arithmeticGenus_reindex (e := (Function.Embedding.refl (Fin n)).sumMap
      (Function.Embedding.ofIsEmpty (α := Empty))), ← dualGraph_reindex, hm, x.genus_eq]
  · -- `change`: as above, the curve built with `m'` has the components of `x.curve`
    change 0 < 2 * (surfaceGenus (x.curve.X i) : ℤ) - 2 + (m'.specialPoints i).ncard
    have hf : (m'.specialPoints i).Finite := Marking.finite_specialPoints _ _
    by_cases hi : 0 < 2 * (surfaceGenus (x.curve.X i) : ℤ) - 2 +
        (x.curve.marking.specialPoints i).ncard
    · have := ncard_le_ncard (hsp i ▸ subset_union_left) hf
      omega
    · have := (h3 i hi).trans (ncard_le_ncard (hsp i ▸ subset_union_right) hf)
      omega

end Stabilizes

end StableMap

end SymplecticGeometry

end
