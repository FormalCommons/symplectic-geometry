/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.ChartSphereDivisor
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Sobolev.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Extension
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Unfoldable
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.RiemannSurface
import SymplecticGeometry.Geometry.Symplectic.StableMap.Sobolev.Regularity
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.OfStableMap
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.FrozenTerm

/-!
# Stabilizing divisors for stable maps

This file is about the divisors that stabilize the domain of a stable map
([Pardon2016], Lemmas 9.2.7–9.2.9), and proves the last of them, the covering axiom of the
Gromov–Witten atlas.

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
(`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_and_range_eq`); a component that was stable
stays so, since its special points only grow, and an unstable one, of genus at most one, now has
at least three special points.

In the proof of Lemma 9.2.9, finitely many smooth `(0,1)`-forms supported away from the flag
points and the marks span a cokernel of the linearized operator
(`SymplecticGeometry.StableMap.LinearizationSplitting.exists_finite_span_cokernel`), and
each of them must be reached by the perturbation term of a thickened map. A family `σ` of such
forms, `σ i` with values in `(u|_{X i})^*(TM, J)`, is read in `TM` through `fiberEquiv`; that
reading is smooth as a map `TX_i → TM`
(`TauCeti.SmoothAlmostComplexStructure.contMDiff_hom_pullback_fiberEquiv_comp_iff`) and
vanishes near the flag points and the marks, so it is the pullback of a perturbation form of a
chart with unfoldings (`SymplecticGeometry.CurveChart.exists_mem_perturbationForms_pullback_eq`).
The reading is complex antilinear, by the lemma
`isZeroOneForm_iff_isComplexAntilinear_pullback_fiberEquiv_comp` of
`TauCeti.SmoothAlmostComplexStructure`, hence
its own antilinear part
(`TauCeti.SmoothAlmostComplexStructure.complexAntilinearPart_eq_self_of_fiberEquiv`), which is the
form in which perturbation terms of data take the pullback
(`SymplecticGeometry.StableMap.Datum.pullbackPerturbation_toFun_apply`).

The extension of each family of a finite set of cokernel forms is chosen once
(`SymplecticGeometry.CurveChart.zeroOneFormExtension`). A finite family `η` of perturbation forms
of a chart spans a thickening datum (`SymplecticGeometry.StableMap.Datum.ofPerturbationForms`):
its obstruction space is `ℝ^κ ⊗ ℝ[Γ]`, the functions `c.Γ → κ → ℝ` with the representation
`(Representation.trivial ℝ c.Γ (κ → ℝ)).funLeft c.Γ`, and its perturbation is the equivariant
extension over the group of the chart (`SymplecticGeometry.CurveChart.equivariantExtension`) of the
linear map that sends the `k`-th basis vector to `η k`, which it gives back on the vector
supported at the identity of the group. For a thickened map over a set of data that contains
this one, the frozen perturbation term at that vector is the form that `η k` extends
(`SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation_toFun_single_ofPerturbationForms`).
This is the form that the regularity of the thickened map of a stable map asks of its obstruction
space: each cokernel form is reached by the perturbation term at some vector.

The map of a stable map is pseudoholomorphic, and at that map the perturbation term of the
regular locus of its thickened map (`SymplecticGeometry.StableMap.ThickenedMap.ofStableMap`) is
the frozen term. If the data of the thickened map contain the datum spanned by extensions of a
finite set of forms that spans a cokernel for the zero perturbation, then its map and its vectors
are a regular point of that term
(`SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_regPerturbation_ofStableMap`), by
`SymplecticGeometry.StableMap.LinearizationSplitting.isRegularAt_of_codisjoint`. The range of the
Sobolev realization for the zero perturbation does not depend on the parameter space, so the
spanning set is chosen before the datum is built.

The covering axiom (`SymplecticGeometry.StableMap.exists_datum_mem_footprint`) puts these
together. For a stable map `x`, Lemma 9.2.8 gives a divisor and a marking that stabilizes the
domain; a cover of the stable curves by charts with unfoldings gives a chart through the marked
domain (`SymplecticGeometry.StableMap.IsUnfoldingCover.exists_auxiliaryIso`); and the datum is
the one spanned by extensions to that chart of finitely many forms that span a cokernel for the
zero perturbation. The thickened map of `x` over that one datum, with vanishing vectors, has
trivial automorphism group and is regular, so its class lies in the regular locus
(`SymplecticGeometry.StableMap.mk_mem_regLocus_iff`), in the zero set, and has the class of `x`
as footprint.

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
* `SymplecticGeometry.CurveChart.exists_mem_perturbationForms_pullback_eq_fiberEquiv`: a family
  of smooth `(0,1)`-forms with values in `u^*(TM, J)`, with closed supports away from the flag
  points and the marks, read in `TM`, is the pullback of a perturbation form of a chart with
  unfoldings.
* `SymplecticGeometry.CurveChart.complexAntilinearPart_pullback_eq_fiberEquiv`: such a pullback
  is its own antilinear part.
* `SymplecticGeometry.StableMap.Datum.ofPerturbationForms`: the thickening datum spanned by a
  finite family of perturbation forms of a chart, with obstruction space `ℝ^κ ⊗ ℝ[Γ]`.
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation_toFun_single_ofPerturbationForms`:
  the frozen perturbation term of a thickened map over that datum reaches each of the forms.
* `SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_regPerturbation_ofStableMap`: the
  thickened map of a stable map over data that contain such a datum, built from forms that span a
  cokernel, is a regular point of the perturbation term of the regular locus.
* `SymplecticGeometry.StableMap.exists_datum_mem_footprint`: the covering axiom; every point of
  the moduli set of stable maps is the footprint of a regular point of the zero set of a single
  datum whose chart lies in a cover by charts with unfoldings.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemmas 9.2.7–9.2.9.
-/

public section

noncomputable section

open Set Filter Metric Module TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff Topology ENNReal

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
  have hu : ContMDiff 𝓘(ℝ, ℂ) I 1 x.u := x.contMDiff_u.of_le (by simp)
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
    exact ncard_lt_ncard ⟨preimage_mono (transversePoints_mono hsub),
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
  -- The points sent into `D` become the auxiliary marks.
  obtain ⟨r, m', hm', hr, hsp⟩ := (x.curve.marking.reindex .inl).exists_reindex_inl_eq_and_range_eq
    (finite_transversePoints hD x.continuous_u) fun z hz ↦ by
      have h := hD.notMem_flagPointSet_union_range z (mem_transversePoints.1 hz)
      simp only [mem_union, mem_range, not_or, not_exists] at h
      exact ⟨h.1, fun a ha ↦ h.2 (.inl a)
        (by rw [ha, Marking.point_reindex, Function.Embedding.inl_apply])⟩
  have hsp' (i : x.curve.ι) : m'.specialPoints i =
      x.curve.marking.specialPoints i ∪ Sigma.mk i ⁻¹' transversePoints x.u D := by
    rw [hsp, Marking.specialPoints_reindex_of_forall_notMem_range]
    rintro (a | a) ha
    exacts [(ha ⟨a, rfl⟩).elim, a.elim]
  refine ⟨D, hD, hb, r, m', fun a ↦ ?_, hr,
    isStableDomainCurve_iff.2 ⟨x.isPrestableDomain.replace_marking m', fun i ↦ ?_⟩⟩
  · simpa only [Marking.point_reindex, Function.Embedding.inl_apply] using
      congrArg (Marking.point · a) hm'
  -- `change`: the curve built with `m'` has the components of `x.curve`
  change 0 < 2 * (surfaceGenus (x.curve.X i) : ℤ) - 2 + (m'.specialPoints i).ncard
  have hf : (m'.specialPoints i).Finite := Marking.finite_specialPoints _ _
  by_cases hi : 0 < 2 * (surfaceGenus (x.curve.X i) : ℤ) - 2 +
      (x.curve.marking.specialPoints i).ncard
  · have := ncard_le_ncard (hsp' i ▸ subset_union_left) hf
    omega
  · have := (h3 i hi).trans (ncard_le_ncard (hsp' i ▸ subset_union_right) hf)
    omega

end Stabilizes

end StableMap

/-! ### Forms of the cokernel as perturbation forms of a chart -/

namespace CurveChart

section CokernelForms

open StableMap (componentMap)
open scoped VectorBundle.ComplexToReal TauCeti.ComplexManifold

variable {g n r : ℕ} (c : CurveChart g n r) {b : c.B}
  {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] {d : FlagPairData ι Flag X}
  {m : Marking d (Fin n ⊕ Fin r)} {u : (Σ i, X i) → M}
  (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : X i ↦ u ⟨i, y⟩) (J : SmoothAlmostComplexStructure I M)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- **Forms of `u^*(TM, J)` extend to perturbation forms of a chart.** Let the chart have
unfoldings, `φ` be an isomorphism onto the fibre over `b` from a nodal curve, and `u` a map from
the curve to `M`, smooth on each component. Let `σ i` be a smooth `(0,1)`-form on the component
`X i` with values in the pulled back bundle `(u|_{X i})^*(TM, J)`, whose closed support misses the
flag points and the marks on `X i`. Then there is a perturbation form `η` of the chart whose
pullback along `φ` is the family `σ`, read in `TM` through `fiberEquiv`. -/
theorem exists_mem_perturbationForms_pullback_eq_fiberEquiv [FiniteDimensional ℝ F] [T2Space M]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] (hc : c.HasUnfoldings)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (σ : ∀ i, smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu i)).Fiber)
    (hσ : ∀ i, Disjoint (σ i).val.tsupport (Sigma.mk i ⁻¹' (flagPointSet d ∪ range m.point))) :
    ∃ η ∈ c.perturbationForms I M, ∀ i y v,
      c.pullback η φ u ⟨i, y⟩ v =
        (J.pullbackComplexStructure (componentMap hu i)).fiberEquiv y ((σ i).val y v) := by
  -- The family `σ`, read in `TM` through `fiberEquiv`.
  set s : ∀ z : Σ i, X i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u z) := fun z ↦
    J.fiberEquivComp (componentMap hu z.1) ((σ z.1).val z.2)
  have hs (i : ι) : ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (X i) ↦
        (⟨u ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M) := by
    refine ((J.contMDiff_hom_pullback_fiberEquiv_comp_iff G (componentMap hu i).contMDiff
      (σ i).val).1 (σ i).val.contMDiff).congr fun v ↦ ?_
    -- `s` types `fiberEquivComp` into `TangentSpace I (u ⟨i, y⟩)`, the lemma into
    -- `TangentSpace I (componentMap hu i y)`; after the rewrite of the base point, the closing
    -- `rfl` of `rw` unfolds `componentMap` to match them.
    rw [StableMap.componentMap_apply]
  -- `s` vanishes near the flag points and the marks, which miss the closed supports of the `σ i`.
  have hZ : ∀ᶠ z in 𝓝ˢ (flagPointSet d ∪ range m.point), s z = 0 := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨i, y⟩ hz
    have hy : y ∉ (σ i).val.tsupport := fun h ↦ (hσ i).notMem_of_mem_left h hz
    rw [← Topology.IsOpenEmbedding.sigmaMk.map_nhds_eq, Filter.eventually_map]
    filter_upwards [(σ i).val.isClosed_tsupport.isOpen_compl.mem_nhds hy] with y' (hy' : y' ∉ _)
    exact (congrArg _ ((σ i).val.eq_zero_of_notMem_tsupport hy')).trans
      (J.fiberEquivComp_zero _)
  obtain ⟨η, hη, hηs⟩ := c.exists_mem_perturbationForms_pullback_eq hc φ hu s hs hZ
  exact ⟨η, hη, fun i y v ↦ (LinearMap.congr_fun (hηs ⟨i, y⟩) v).trans
    (J.fiberEquivComp_apply _ _ _)⟩

/-- **The antilinear part of a pullback that reads a `(0,1)`-form.** Let `σ i` be a smooth
`(0,1)`-form on the component `X i` with values in `(u|_{X i})^*(TM, J)`, and let `η` be a
relative form of the chart whose pullback along `φ` at `⟨i, y⟩` is `σ i y`, read in `TM` through
`fiberEquiv`, as `CurveChart.exists_mem_perturbationForms_pullback_eq_fiberEquiv` provides. Then
the complex antilinear part of that pullback at `⟨i, y⟩`, for the complex structure of `X i` and
for `J` at `u ⟨i, y⟩`, is the same reading of `σ i y`. This is
`TauCeti.SmoothAlmostComplexStructure.complexAntilinearPart_eq_self_of_fiberEquiv`. -/
theorem complexAntilinearPart_pullback_eq_fiberEquiv [FiniteDimensional ℝ F]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] (η : c.family.RelativeForms I M)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (σ : ∀ i, smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu i)).Fiber)
    {i : ι} {y : X i} (hη : ∀ v, c.pullback η φ u ⟨i, y⟩ v =
      (J.pullbackComplexStructure (componentMap hu i)).fiberEquiv y ((σ i).val y v))
    (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)).almostComplexStructureAt
          y).toLinearMap
        (J.almostComplexStructureAt (u ⟨i, y⟩)).toLinearMap (c.pullback η φ u ⟨i, y⟩) v =
      (J.pullbackComplexStructure (componentMap hu i)).fiberEquiv y ((σ i).val y v) := by
  -- The pullback is `σ i y`, read in `TM` by `fiberEquivComp`.
  have hs : c.pullback η φ u ⟨i, y⟩ =
      (J.fiberEquivComp (componentMap hu i) ((σ i).val y)).toLinearMap :=
    LinearMap.ext fun v ↦ (hη v).trans (J.fiberEquivComp_apply _ _ _).symm
  have ha := J.complexAntilinearPart_eq_self_of_fiberEquiv
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)) (componentMap hu i)
    (mem_smoothZeroOneSections_iff.1 (σ i).property y)
  rw [StableMap.componentMap_apply] at ha
  rw [hs, ha, ← hs]
  exact hη v

/-- **A chosen extension of a family of `(0,1)`-forms to the chart.** For a family `σ` of smooth
`(0,1)`-forms on the components with values in `(u|_{X i})^*(TM, J)`, whose closed supports miss
the flag points and the marks, a perturbation form of the chart whose pullback along `φ` is `σ`,
read in `TM` through `fiberEquiv` (`CurveChart.pullback_zeroOneFormExtension`), chosen by
`CurveChart.exists_mem_perturbationForms_pullback_eq_fiberEquiv`. -/
def zeroOneFormExtension [FiniteDimensional ℝ F] [T2Space M]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] (hc : c.HasUnfoldings)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (σ : ∀ i, smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu i)).Fiber)
    (hσ : ∀ i, Disjoint (σ i).val.tsupport (Sigma.mk i ⁻¹' (flagPointSet d ∪ range m.point))) :
    c.perturbationForms I M :=
  ⟨(c.exists_mem_perturbationForms_pullback_eq_fiberEquiv hu J hc φ σ hσ).choose,
    (c.exists_mem_perturbationForms_pullback_eq_fiberEquiv hu J hc φ σ hσ).choose_spec.1⟩

/-- The pullback along `φ` of the chosen extension of a family `σ` of `(0,1)`-forms is `σ`, read
in `TM` through `fiberEquiv`. -/
theorem pullback_zeroOneFormExtension [FiniteDimensional ℝ F] [T2Space M]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] (hc : c.HasUnfoldings)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (σ : ∀ i, smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu i)).Fiber)
    (hσ : ∀ i, Disjoint (σ i).val.tsupport (Sigma.mk i ⁻¹' (flagPointSet d ∪ range m.point)))
    (i : ι) (y : X i) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    c.pullback (c.zeroOneFormExtension hu J hc φ σ hσ).val φ u ⟨i, y⟩ v =
      (J.pullbackComplexStructure (componentMap hu i)).fiberEquiv y ((σ i).val y v) :=
  (c.exists_mem_perturbationForms_pullback_eq_fiberEquiv hu J hc φ σ hσ).choose_spec.2 i y v

end CokernelForms

end CurveChart

/-! ### The thickening datum whose obstruction space reaches given perturbation forms -/

namespace StableMap

section CokernelDatum

open scoped VectorBundle.ComplexToReal TauCeti.ComplexManifold

variable {g n r : ℕ} {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Datum

variable (D : Divisor I M) (h : 2 < 2 * g + n + r) (c : CurveChart g n r) {κ : Type}
  [Fintype κ] (η : κ → c.perturbationForms I M)

/-- **The thickening datum spanned by finitely many perturbation forms.** For a divisor `D`, a
chart `c` of curves with `r` auxiliary marks, `2 < 2g + n + r`, and a finite family `η` of
perturbation forms of `c` indexed by `κ`: the datum with obstruction space `ℝ^κ ⊗ ℝ[Γ]`, as
`c.Γ → κ → ℝ` with the representation `(Representation.trivial ℝ c.Γ (κ → ℝ)).funLeft c.Γ`, and
with perturbation the equivariant extension (`CurveChart.equivariantExtension`) of the linear map
`ℝ^κ → c.perturbationForms I M` that sends the `k`-th basis vector to `η k`. The norm on
`c.Γ → κ → ℝ` is the sup norm. -/
-- Reducible, so that the obstruction space, the number of marks and the chart of the datum are
-- `c.Γ → κ → ℝ`, `r` and `c` in the types of statements about it, also for `rw` and `simp`.
abbrev ofPerturbationForms : Datum I M g n :=
  letI := Fintype.ofFinite c.Γ
  { divisor := D
    r := r
    two_mul_add_lt := h
    chart := c
    E := c.Γ → κ → ℝ
    ρ := (Representation.trivial ℝ c.Γ (κ → ℝ)).funLeft c.Γ
    perturbation := c.equivariantExtension (Fintype.linearCombination ℝ η)
    isIntertwiningMap_perturbation :=
      c.isIntertwiningMap_equivariantExtension (Fintype.linearCombination ℝ η) }

@[simp]
theorem ofPerturbationForms_divisor : (ofPerturbationForms D h c η).divisor = D :=
  (rfl)

@[simp]
theorem ofPerturbationForms_r : (ofPerturbationForms D h c η).r = r :=
  (rfl)

theorem ofPerturbationForms_chart : (ofPerturbationForms D h c η).chart = c :=
  (rfl)

theorem ofPerturbationForms_E : (ofPerturbationForms D h c η).E = (c.Γ → κ → ℝ) :=
  (rfl)

/-- The perturbation of the datum spanned by `η` is the equivariant extension of the linear map
that sends the `k`-th basis vector of `ℝ^κ` to `η k`. -/
theorem ofPerturbationForms_perturbation :
    (ofPerturbationForms D h c η).perturbation =
      c.equivariantExtension (Fintype.linearCombination ℝ η) :=
  (rfl)

/-- **The datum spanned by `η` reaches each `η k`**: the perturbation of the vector supported at
the identity of the group, with value the `k`-th basis vector of `ℝ^κ`, is `η k`. -/
theorem ofPerturbationForms_perturbation_single [DecidableEq c.Γ] [DecidableEq κ] (k : κ) :
    (ofPerturbationForms D h c η).perturbation (Pi.single 1 (Pi.single k 1) : c.Γ → κ → ℝ) =
      η k := by
  rw [ofPerturbationForms_perturbation, CurveChart.equivariantExtension_single_one,
    Fintype.linearCombination_apply_single, one_smul]

end Datum

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G]

/-- **The frozen perturbation term reaches the forms of the datum.** Let `x` be a thickened map
over a set `A` of data that contains the datum spanned by a finite family `η` of perturbation
forms of a chart `c` (`StableMap.Datum.ofPerturbationForms`), and let `σ k` be a family of smooth
`(0,1)`-forms on the components with values in `(x.u|_{X i})^*(TM, J_p)` whose reading in `TM`
through `fiberEquiv` is the pullback of `η k` along the isomorphism `x.φ` of that datum. Then at
the vector of parameters that is the `k`-th basis vector at the identity of the group of that
datum, and zero at the other data, the frozen perturbation term of `x` at `x.u` is that reading
of `σ k`. -/
theorem frozenPerturbation_toFun_single_ofPerturbationForms [FiniteDimensional ℝ F]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] [DecidableEq A] (x : ThickenedMap Jfam β A)
    (D : Divisor I M) (h : 2 < 2 * g + n + r) (c : CurveChart g n r) [DecidableEq c.Γ] {κ : Type}
    [Fintype κ] [DecidableEq κ] (η : κ → c.perturbationForms I M)
    (hα : Datum.ofPerturbationForms D h c η ∈ A)
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : x.curve.X i ↦ x.u ⟨i, y⟩)
    (σ : κ → ∀ i,
      smoothZeroOneSections G ((Jfam x.p).pullbackComplexStructure (componentMap hu i)).Fiber)
    (hη : ∀ k i y v, c.pullback (η k).val (x.φ ⟨_, hα⟩) x.u ⟨i, y⟩ v =
      ((Jfam x.p).pullbackComplexStructure (componentMap hu i)).fiberEquiv y ((σ k i).val y v))
    (k : κ) (i : x.curve.ι) (y : x.curve.X i) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    x.frozenPerturbation.toFun x.u ⟨i, y⟩
        (Pi.single (M := fun a : A ↦ a.val.E) ⟨_, hα⟩ (Pi.single 1 (Pi.single k 1))) v =
      ((Jfam x.p).pullbackComplexStructure (componentMap hu i)).fiberEquiv y
        ((σ k i).val y v) := by
  rw [frozenPerturbation_toFun_single, Datum.ofPerturbationForms_perturbation_single,
    LinearMap.coe_toContinuousLinearMap']
  exact c.complexAntilinearPart_pullback_eq_fiberEquiv hu (Jfam x.p) (η k).val
    (x.φ ⟨_, hα⟩) (σ k) (hη k i y) v

/-- **Regularity of the thickened map of a stable map over a datum whose forms span a
cokernel.** On a σ-compact Hausdorff boundaryless manifold `M` modelled on a finite-dimensional
space, let `x` be a stable map and `2 < p`. Let `s` be a finite set of families of smooth
`(0,1)`-forms on the components, with values in `(x.u|_{X i})^*(TM, J_p)`, whose Sobolev forms
span, together with the range of the Sobolev realization `W^{1,p} → L^p` of the splitting
`ofDelbarEqZero` at `x.u` of the zero perturbation over some finite-dimensional parameter space
`E₀`, all Sobolev `(0,1)`-forms of order `0`, as
`SymplecticGeometry.StableMap.LinearizationSplitting.exists_finite_span_cokernel` provides. Let
the finite set `A` of data contain the datum spanned by a family `η` of perturbation forms of a
chart indexed by `s` (`StableMap.Datum.ofPerturbationForms`), and let the pullback of `η σ` along
the isomorphism `φ` of that datum be the reading of `σ` in `TM` through `fiberEquiv`, as
`CurveChart.pullback_zeroOneFormExtension` provides. Then for every family `w` of unfoldings at
the points `b α`, the map and the vanishing vectors of the thickened map of `x` over `A`
(`ThickenedMap.ofStableMap`) are a regular point of its perturbation term of the regular locus
(`ThickenedMap.regPerturbation`).

At the map of `x` that perturbation term is the frozen term, which reaches each form of `s` at a
basis vector of the datum
(`ThickenedMap.frozenPerturbation_toFun_single_ofPerturbationForms`); the rest is
`SymplecticGeometry.StableMap.LinearizationSplitting.isRegularAt_of_codisjoint`. This is the
surjectivity of the linearization in Pardon's proof of Lemma 9.2.9, which works with `W^{1,p}`,
`p > 2`, the case of order `0` here. -/
theorem isRegularAt_regPerturbation_ofStableMap [FiniteDimensional ℝ F] [T2Space M]
    [I.Boundaryless] [SigmaCompactSpace M] [Fact (finrank ℝ F = 2 * finrank ℂ G)]
    (x : StableMap Jfam g n β)
    (Atl : ∀ i, FiniteBundleAtlas ℂ (x.curve.X i) G
      ((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (s : Finset (∀ i, smoothZeroOneSections G
      ((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).Fiber))
    (hs : Codisjoint ((LinearizationSplitting.ofDelbarEqZero G (d := x.curve.data)
        x.isPrestableMap.delbar_eq_zero fun i ↦
          Perturbation.contMDiff_zero_toFun_comp (J := Jfam x.p) (E := E₀)
            (x.contMDiff i)).sobolevL Atl p 0 (by simpa using hp)).range
      (Submodule.span ℝ ((fun σ i ↦ smoothZeroOneSectionsToSobolev (Atl i) p (σ i)) ''
        (s : Set (∀ i, smoothZeroOneSections G
          ((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).Fiber)))))
    (D : Divisor I M) (h : 2 < 2 * g + n + r) (c : CurveChart g n r)
    (η : s → c.perturbationForms I M) (hT : ∀ α : A, IsTransverse x.curve.marking x.u α.val.divisor)
    (m' : ∀ α : A, Marking x.curve.data (Fin n ⊕ Fin α.val.r))
    (hm₁ : ∀ α i, (m' α).point (.inl i) = x.curve.marking.point (.inl i))
    (hm₂ : ∀ α, Set.range (fun k ↦ (m' α).point (.inr k)) = transversePoints x.u α.val.divisor)
    (b : ∀ α : A, α.val.chart.B)
    (φ : ∀ α : A, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking)
    (hα : Datum.ofPerturbationForms D h c η ∈ A)
    (hη : ∀ σ : s, ∀ i y v, c.pullback (η σ).val (φ ⟨_, hα⟩) x.u ⟨i, y⟩ v =
      ((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).fiberEquiv y
        ((σ.val i).val y v))
    (w : ∀ α : A, α.val.chart.Unfolding (b α)) :
    IsRegularAt (ofStableMap x A hT m' hm₁ hm₂ b φ).curve.data
      ((ofStableMap x A hT m' hm₁ hm₂ b φ).regPerturbation w)
      (ofStableMap x A hT m' hm₁ hm₂ b φ).u (ofStableMap x A hT m' hm₁ hm₂ b φ).e := by
  classical
  set x' := ofStableMap x A hT m' hm₁ hm₂ b φ
  -- `x'.u` is `x.u` by definition.
  have hu : (x'.regPerturbation w).toFun x.u = x'.frozenPerturbation.toFun x.u :=
    x'.regPerturbation_toFun_u w
  -- At `x.u` the perturbation term is the frozen term, smooth on each component.
  have hreg (i : x.curve.ι) (e : (α : A) → α.val.E) :
      ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) ↦
        (⟨x.u ⟨i, v.proj⟩, (x'.regPerturbation w).toFun x.u ⟨i, v.proj⟩ e v.snd⟩ :
          TangentBundle I M) := by
    rw [hu]
    exact x'.contMDiff_frozenPerturbation_toFun_comp w (x.contMDiff i) e
  have hx : x'.e = 0 := funext (ofStableMap_e x A hT m' hm₁ hm₂ b φ)
  rw [hx]
  refine LinearizationSplitting.isRegularAt_of_codisjoint (d := x.curve.data) Atl p
    x.isPrestableMap.delbar_eq_zero hreg x.apply_fstPoint hp s hs fun σ hσ ↦ ?_
  -- The form `σ` is reached at the `σ`-th basis vector at the identity of the group of the datum.
  refine ⟨Pi.single (M := fun a : A ↦ a.val.E) ⟨_, hα⟩ (Pi.single 1 (Pi.single ⟨σ, hσ⟩ 1)),
    fun i y v ↦ ?_⟩
  exact (x'.frozenPerturbation_toFun_single_ofPerturbationForms D h c η hα x.contMDiff
    (fun σ ↦ σ.val) hη ⟨σ, hσ⟩ i y v).symm.trans
    (DFunLike.congr_fun
      (DFunLike.congr_fun (congrFun (x'.regPerturbation_toFun_u w) ⟨i, y⟩) _) v).symm

end ThickenedMap

end CokernelDatum

/-! ### The covering axiom -/

section Covering

open CategoryTheory
open scoped UnfoldableDatum

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]
  {P : Type} [TopologicalSpace P] {Jfam : P → SmoothAlmostComplexStructure I M} {g n m : ℕ}
  {β : secondHomology M}

/-- **The covering axiom.** On a σ-compact Hausdorff boundaryless manifold `M` of dimension `2m`,
let `𝒰` be a family of charts of stable curves that covers them by charts with unfoldings
(`StableMap.IsUnfoldingCover`). Then every point `y` of the moduli set of stable maps is the
footprint of a point of the thickened space of a single datum `α` of the index type
`UnfoldableDatum I M 𝒰`: a point `z` of the zero set of `{α}` that lies in the regular locus of
`{α}`, whose image under the footprint map to the thickened space of no data is `y`, read in the
moduli set by `thickenedEmptyEquiv`. This is the form of the field
`TauCeti.ImplicitAtlas.Core.exists_footprintMap_eq` for the witness `{α}`.

The datum is built from a stable map `x` of class `y`: the divisor and the marking of
`StableMap.exists_divisor_stabilizes`, a chart of `𝒰` through the curve so marked
(`StableMap.IsUnfoldingCover.exists_auxiliaryIso`), and the obstruction space spanned by
extensions to the chart (`CurveChart.zeroOneFormExtension`) of finitely many `(0,1)`-forms that
span a cokernel of the linearization at `x`
(`SymplecticGeometry.StableMap.LinearizationSplitting.exists_finite_span_cokernel`), as in
`StableMap.Datum.ofPerturbationForms`. The point is the class of the thickened map of `x` with
vanishing vectors (`ThickenedMap.ofStableMap`): its automorphism group is trivial
(`ThickenedMap.subsingleton_aut`) and its map and vectors are a regular point
(`ThickenedMap.isRegularAt_regPerturbation_ofStableMap`).

This is [Pardon2016], Lemma 9.2.9, which also gives a single datum. The regularity here is that
of `regLocus`, tested on smooth variations, and the forms span a cokernel of the Sobolev
realization `W^{1,3} → L^3`. -/
theorem exists_datum_mem_footprint (hF : finrank ℝ F = 2 * m)
    {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : IsUnfoldingCover 𝒰) (y : moduli Jfam g n β) :
    ∃ (α : UnfoldableDatum I M 𝒰) (z : 𝒵[Jfam, β] ∅ {α}),
      z.val ∈ regLocus Jfam β (({α} : Finset _).map (Function.Embedding.subtype _)) ∧
      thickenedEmptyEquiv Jfam g n β (unfoldableFootprintMap (Finset.empty_subset _) z) = y := by
  classical
  induction y using Groupoid.IsoClasses.ind with | h x => ?_
  -- A divisor that stabilizes the domain, and a chart through the stabilized curve.
  obtain ⟨D, hT, -, r, m', hm₁, hm₂, hC⟩ := x.exists_divisor_stabilizes
  obtain ⟨c, hc, b, ⟨φ⟩⟩ := h𝒰.exists_auxiliaryIso hC
  have hcu : c.HasUnfoldings := (mem_unfoldableCharts_iff.1 hc).2
  -- Finitely many forms supported away from the flag points and the marks span a cokernel of the
  -- Sobolev realization for the zero perturbation, in the complex model `Fin m → ℂ`.
  have : Fact (finrank ℝ F = 2 * finrank ℂ (Fin m → ℂ)) := ⟨by simp [hF]⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have Atl (i : x.curve.ι) : FiniteBundleAtlas ℂ (x.curve.X i) (Fin m → ℂ)
      ((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).Fiber :=
    Classical.choice FiniteBundleAtlas.nonempty
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨s, hsZ, hs⟩ := (LinearizationSplitting.ofDelbarEqZero (Fin m → ℂ) (d := x.curve.data)
    x.isPrestableMap.delbar_eq_zero fun i ↦ Perturbation.contMDiff_zero_toFun_comp
      (J := Jfam x.p) (E := ℝ) (x.contMDiff i)).exists_finite_span_cokernel Atl 3 hp (by simp)
    (flagPointSet x.curve.data ∪ range m'.point)
    ((flagPointSet_finite x.curve.data).union (finite_range _))
  -- The datum spanned by extensions of these forms to the chart.
  set η : s → c.perturbationForms I M := fun σ ↦
    c.zeroOneFormExtension x.contMDiff (Jfam x.p) hcu φ σ.val (hsZ σ σ.property)
  set α₀ := Datum.ofPerturbationForms D hC.two_lt_two_mul_add_add c η
  set α : UnfoldableDatum I M 𝒰 := ⟨α₀, hc⟩
  set A := ({α} : Finset _).map (Function.Embedding.subtype _)
  have hα : α₀ ∈ A := Finset.mem_map_of_mem _ (Finset.mem_singleton_self α)
  have hA (a : A) : a = ⟨α₀, hα⟩ := Subtype.ext (by simpa [A] using a.property)
  -- The marking, point and isomorphism above, at the only datum of `A`.
  let m'' (a : A) : Marking x.curve.data (Fin n ⊕ Fin a.val.r) := by
    rw [hA a]; exact m'
  let b' (a : A) : a.val.chart.B := by
    rw [hA a]; exact b
  let φ' (a : A) : AuxiliaryIso 𝓘(ℂ) ∞ (m'' a) (a.val.chart.fibre (b' a)).marking := by
    obtain rfl := hA a; exact φ
  have hT' (a : A) : IsTransverse x.curve.marking x.u a.val.divisor := by
    obtain rfl := hA a; exact hT
  have hm₁' (a : A) (i : Fin n) : (m'' a).point (.inl i) = x.curve.marking.point (.inl i) := by
    obtain rfl := hA a; exact hm₁ i
  have hm₂' (a : A) :
      Set.range (fun k ↦ (m'' a).point (.inr k)) = transversePoints x.u a.val.divisor := by
    obtain rfl := hA a; exact hm₂
  have hu (a : A) : a.val.chart.HasUnfoldings := by
    obtain rfl := hA a; exact hcu
  set x' := ThickenedMap.ofStableMap x A hT' m'' hm₁' hm₂' b' φ'
  have hfin := ThickenedMap.finite_aut_ofStableMap x A hT' m'' hm₁' hm₂' b' φ'
  refine ⟨α, ⟨ObjectProperty.IsoClasses.mk x' hfin, ?_⟩, ?_, ?_⟩
  · rw [kuranishiZeroSet_relabelKuranishi_liftKuranishi]
    exact ThickenedMap.ofStableMap_mem_kuranishiZeroSet x A hT' m'' hm₁' hm₂' b' φ' _
  · refine (mk_mem_regLocus_iff x' hfin).2 ⟨x'.subsingleton_aut ⟨α₀, hα⟩,
      fun a ↦ (hu a).unfolding _, ?_⟩
    -- At `⟨α₀, hα⟩` the transports `m''`, `b'` and `φ'` along `hA` are `m'`, `b` and `φ`, so the
    -- pullbacks of the extensions along `φ' ⟨α₀, hα⟩` are those along `φ`.
    exact ThickenedMap.isRegularAt_regPerturbation_ofStableMap x Atl hp s hs D
      hC.two_lt_two_mul_add_add c η hT' m'' hm₁' hm₂' b' φ' hα
      (fun σ ↦ c.pullback_zeroOneFormExtension x.contMDiff (Jfam x.p) hcu φ σ.val
        (hsZ σ σ.property)) _
  · rw [unfoldableFootprintMap_apply]
    exact ThickenedMap.thickenedEmptyEquiv_footprintMap_ofStableMap x A hT' m'' hm₁' hm₂' b' φ'

end Covering

end StableMap

end SymplecticGeometry

end
