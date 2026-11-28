/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.Volume
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import Mathlib.Topology.VectorBundle.Riemannian
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.TransverseZeroCount
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Dominant
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Geometry.Symplectic.Orientation

/-!
# Zeros of sections with dominant complex-linear part

Let `M` be a compact manifold of real dimension `2 (r + 1)` with a boundaryless model `I`, a
smooth almost complex structure `J` and a smooth two-form `σ` taming `J`, and let `L → M` be a
complex vector bundle of complex rank `r + 1` with normed fibres. Let `s` be a `C¹` section of `L`
such that at every zero `z` the complex-linear part `∂` of the linearization
`TauCeti.sectionLinearization` of `s` at `z`, for `J z` on `T_z M` and multiplication by `i` on
`L z`, has a right inverse `g` with `‖∂̄‖ * ‖g‖ < 1`, where `∂̄` is the complex-antilinear part.
The norms on the tangent spaces are those of any Riemannian metric on `M`. At a zero, the
linearization is the covariant derivative of `s` for every covariant derivative on `L`
(`CovariantDerivative.apply_eq_sectionLinearization`), so the hypothesis may be checked on one.
Then:

* every zero is positive: the linearization is an isomorphism `T_z M ≃ L z` that carries the
  symplectic orientation of `σ` to the complex orientation of `L z`
  (`TauCeti.SmoothTwoForm.Tames.exists_orientation_map_eq_complex`);
* the zero set of `s` is finite (`TauCeti.SmoothTwoForm.Tames.finite_setOf_eq_zero`);
* the Euler number of `L`, the Euler class `TauCeti.complexEulerClass` evaluated on the
  fundamental class of the symplectic orientation, is the number of zeros of `s`
  (`TauCeti.SmoothTwoForm.Tames.evalFundamentalClass_complexEulerClass_eq_ncard`).

For finiteness, the file shows that a zero at which the linearization is invertible is
isolated, on any manifold with a boundaryless model
(`TauCeti.eventually_ne_zero_of_coe_eq_sectionLinearization`), so that a section with only such
zeros has finitely many on a compact manifold
(`TauCeti.finite_setOf_eq_zero_of_coe_eq_sectionLinearization`). Tau Ceti's
`TauCeti.finite_sectionZero_of_contMDiff` proves finiteness for manifolds charted on
`𝓘(𝕜, X)`.

## Proof

At a zero, `TauCeti.AlmostComplexStructure.exists_orientation_map_eq_of_comp_eq_id` (from
`LinearAlgebra/ComplexStructure/Dominant.lean`) makes the linearization an isomorphism carrying
the complex orientation of `J z` to that of multiplication by `i` on `L z`. The first is the
symplectic orientation of `σ` at `z` (`TauCeti.AlmostComplexStructure.orientation_eq_of_tames`
and `TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_volumeOrientation`), and the second is
the complex orientation of the fibre (`TauCeti.AlmostComplexStructure.orientation_ofComplexModule`
and `TauCeti.VectorBundleOrientation.complex_apply`). The count is then
`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign_of_boundaryless`
(`Geometry/Manifold/VectorBundle/Section/TransverseZeroCount.lean`), every term being `1`.

An isolated zero is found in the extended chart at `z`, where the fibre coordinate of `s` has
the linearization read in the trivialization as derivative
(`TauCeti.hasFDerivAt_comp_extChartAt_symm_sectionLinearization`); an invertible derivative
keeps a function away from its value near the point (Mathlib's `HasFDerivAt.eventually_ne`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §11.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

open Bundle Filter Module Set Topology
open scoped Manifold ContDiff VectorBundle.ComplexToReal

namespace TauCeti

section Isolated

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] {s : ∀ x, V x}

/-- **Zeros with invertible linearization are isolated.** On a manifold with a boundaryless
model `I`, let `z` be a zero of a section `s` that is differentiable at `z`, with linearization at
`z` equal to a linear isomorphism `D : T_z M ≃ V_z`. Then `s` has no other zero near `z`. -/
theorem eventually_ne_zero_of_coe_eq_sectionLinearization {z : M} (hz : s z = 0)
    (hsd : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (D : TangentSpace I z ≃L[ℝ] V z)
    (hD : (D : TangentSpace I z →L[ℝ] V z) = sectionLinearization (F := F) I id s z) :
    ∀ᶠ y in 𝓝[≠] z, s y ≠ 0 := by
  set e := trivializationAt F V z
  have hze : z ∈ e.baseSet := mem_baseSet_trivializationAt F V z
  have hg : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (e ⟨y, s y⟩).2) z :=
    ((mdifferentiableAt_totalSpace I (fun x ↦ TotalSpace.mk' F x (s x))).1 hsd).2
  -- In the extended chart at `z`, the fibre coordinate of `s` has the invertible derivative
  -- `Λ = e_z ∘ D`, so it does not vanish near `extChartAt I z z` except there.
  let Λ : E ≃L[ℝ] F := D.trans (e.continuousLinearEquivAt ℝ z hze)
  have hA := (hasFDerivAt_comp_extChartAt_symm_sectionLinearization (I := I) (b := id)
    continuousAt_id hze hg hz).congr_fderiv (g' := (Λ : E →L[ℝ] F))
    (ContinuousLinearMap.ext fun v ↦ by
      rw [← hD]
      exact (congrFun (e.coe_continuousLinearEquivAt_eq hze) (D v)).symm)
  have h1 := hA.eventually_ne (c := 0) ⟨_, Λ.antilipschitzWith⟩
  -- The extended chart maps a punctured neighbourhood of `z` into one of its image.
  have htend : Tendsto (extChartAt I z) (𝓝[≠] z) (𝓝[≠] (extChartAt I z z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_extChartAt z).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) z),
      self_mem_nhdsWithin] with y hy hyz
    exact fun h ↦ hyz ((extChartAt I z).injOn hy (mem_extChartAt_source z) h)
  filter_upwards [htend.eventually h1,
    nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) z),
    nhdsWithin_le_nhds ((e.open_baseSet.mem_nhds hze))] with y hy hys hye hsy
  refine hy ?_
  -- The point is the base of a dependent pair; stating it lets `rw` move both occurrences.
  change (e ⟨(extChartAt I z).symm (extChartAt I z y), s _⟩).2 = 0
  rw [(extChartAt I z).left_inv hys]
  by_contra h
  exact (e.snd_apply_ne_zero_iff ℝ hye).1 h hsy

/-- **A section whose zeros have invertible linearization has finitely many zeros**, on a
compact manifold with a boundaryless model `I`: let `s` be a continuous section that is
differentiable at each of its zeros, where its linearization is a linear isomorphism. Then the
zero set of `s` is finite. -/
theorem finite_setOf_eq_zero_of_coe_eq_sectionLinearization [CompactSpace M]
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hsd : ∀ z, s z = 0 →
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (hD : ∀ z, s z = 0 → ∃ D : TangentSpace I z ≃L[ℝ] V z,
      (D : TangentSpace I z →L[ℝ] V z) = sectionLinearization (F := F) I id s z) :
    {x | s x = 0}.Finite := by
  have : IsDiscrete {x | s x = 0} := by
    refine isDiscrete_iff_nhdsNE.2 fun z hz ↦ ?_
    obtain ⟨D, hD⟩ := hD z hz
    exact inf_principal_eq_bot.2
      (eventually_ne_zero_of_coe_eq_sectionLinearization hz (hsd z hz) D hD)
  exact (VectorBundle.isClosed_setOfPred_eq_zero ℝ (b := id) hs).isCompact.finite this

end Isolated

namespace SmoothTwoForm

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {r : ℕ}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℂ G] {L : M → Type} [TopologicalSpace (TotalSpace G L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, NormedSpace ℝ (L x)] [∀ x, NormedSpace ℂ (L x)]
  [∀ x, IsScalarTower ℝ ℂ (L x)] [FiberBundle G L] [VectorBundle ℂ G L] {s : ∀ x, L x}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- **A dominant complex-linear part makes the linearization orientation-preserving.** Let `σ`
tame a smooth almost complex structure `J` on a manifold of dimension `2 (r + 1)`, and let `L` be
a complex vector bundle of complex rank `r + 1` with normed fibres. If at a point `z` the
complex-linear part of the linearization of a section `s`, for `J z` and multiplication by `i`,
has a right inverse `g` with `‖∂̄‖ * ‖g‖ < 1`, `∂̄` being the complex-antilinear part, then the
linearization is an isomorphism `T_z M ≃ L z` that carries the symplectic orientation of `σ` at
`z` to the complex orientation of `L z`. -/
theorem Tames.exists_orientation_map_eq_complex (hJ : σ.Tames J) (hE : finrank ℝ E = 2 * (r + 1))
    (hG : finrank ℂ G = r + 1) {z : M} {g : L z →L[ℝ] TangentSpace I z}
    (hg : complexLinearPartContinuousLinearMap (J.toEndomorphism z)
        (Complex.smulIEquiv (L z) : L z →L[ℝ] L z) (sectionLinearization (F := G) I id s z) ∘L g =
      .id ℝ _)
    (hgn : ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism z)
        (Complex.smulIEquiv (L z) : L z →L[ℝ] L z) (sectionLinearization (F := G) I id s z)‖ *
      ‖g‖ < 1) :
    ∃ D : TangentSpace I z ≃L[ℝ] L z,
      (D : TangentSpace I z →L[ℝ] L z) = sectionLinearization (F := G) I id s z ∧
        ((hJ.isNondegenerate.volumeOrientation hE).orientationAt z).map _ D.toLinearEquiv =
          VectorBundleOrientation.reindex (finCongr (by rw [hG]))
            (VectorBundleOrientation.complex G L) z := by
  have := VectorBundle.finiteDimensional ℂ G L z
  have := FiniteDimensional.trans ℝ ℂ (L z)
  have hk' : finrank ℝ (L z) = 2 * (r + 1) := by
    rw [finrank_real_eq_two_mul_finrank_complex, VectorBundle.finrank_eq ℂ G L z, hG]
  have hJz : LinearMap.toContinuousLinearMap (J.almostComplexStructureAt z).toLinearMap =
      J.toEndomorphism z := J.toContinuousLinearMap_almostComplexStructureAt z
  have hi : LinearMap.toContinuousLinearMap
      (AlmostComplexStructure.ofComplexModule (L z)).toLinearMap =
      (Complex.smulIEquiv (L z) : L z →L[ℝ] L z) := by
    ext v
    simp [AlmostComplexStructure.ofComplexModule_apply]
  obtain ⟨D, hD, ho⟩ := AlmostComplexStructure.exists_orientation_map_eq_of_comp_eq_id
    (J := J.almostComplexStructureAt z) (J' := AlmostComplexStructure.ofComplexModule (L z))
    (by rwa [hJz, hi]) (by rwa [hJz, hi]) hE hk'
  refine ⟨D, hD, ?_⟩
  rw [hJ.isNondegenerate.orientationAt_volumeOrientation hE,
    ← AlmostComplexStructure.orientation_eq_of_tames (hJ.isNondegenerate.tames_iff.1 hJ z) hE, ho,
    AlmostComplexStructure.orientation_ofComplexModule, VectorBundleOrientation.reindex_apply,
    VectorBundleOrientation.complex_apply, ← Orientation.reindex_trans]
  exact congrArg (Orientation.reindex ℝ (L z) · _) (Equiv.ext fun _ ↦ by simp)

variable [CompactSpace M]

/-- **Sections with dominant complex-linear part have finitely many zeros.** Let `σ` tame a
smooth almost complex structure `J` on a compact manifold of dimension `2 (r + 1)` with a
boundaryless model, and let `L` be a complex vector bundle of complex rank `r + 1` with normed
fibres. Let `s` be a `C¹` section of `L` such that at every zero the complex-linear part of its
linearization, for `J` and multiplication by `i`, has a right inverse `g` with
`‖∂̄‖ * ‖g‖ < 1`, `∂̄` being the complex-antilinear part. Then `s` has finitely many zeros. -/
theorem Tames.finite_setOf_eq_zero (hJ : σ.Tames J) (hE : finrank ℝ E = 2 * (r + 1))
    (hG : finrank ℂ G = r + 1)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, G)) 1 fun x ↦ TotalSpace.mk' G x (s x))
    (hdom : ∀ z, s z = 0 → ∃ g : L z →L[ℝ] TangentSpace I z,
      complexLinearPartContinuousLinearMap (J.toEndomorphism z)
          (Complex.smulIEquiv (L z) : L z →L[ℝ] L z) (sectionLinearization (F := G) I id s z) ∘L
        g = .id ℝ _ ∧
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism z)
          (Complex.smulIEquiv (L z) : L z →L[ℝ] L z) (sectionLinearization (F := G) I id s z)‖ *
        ‖g‖ < 1) :
    {x | s x = 0}.Finite :=
  finite_setOf_eq_zero_of_coe_eq_sectionLinearization hs.continuous
    (fun z _ ↦ (hs z).mdifferentiableAt one_ne_zero) fun z hz ↦ by
      obtain ⟨g, hg, hgn⟩ := hdom z hz
      obtain ⟨D, hD, -⟩ := hJ.exists_orientation_map_eq_complex hE hG hg hgn
      exact ⟨D, hD⟩

/-- **The Euler number counts the zeros of a section with dominant complex-linear part.** Let `σ`
tame a smooth almost complex structure `J` on a compact manifold `M` of dimension `2 (r + 1)`
with a boundaryless model, and let `L` be a complex vector bundle of complex rank `r + 1` with
normed fibres. Let `s` be a `C¹` section of `L` such that at every zero the complex-linear part
of its linearization, for `J` and multiplication by `i`, has a right inverse `g` with
`‖∂̄‖ * ‖g‖ < 1`, `∂̄` being the complex-antilinear part. Then the Euler class of `L` evaluated
on the fundamental class of the symplectic orientation of `M` is the number of zeros of `s`. -/
theorem Tames.evalFundamentalClass_complexEulerClass_eq_ncard [T2Space M] (hJ : σ.Tames J)
    (hE : finrank ℝ E = 2 * (r + 1)) (hG : finrank ℂ G = r + 1)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, G)) 1 fun x ↦ TotalSpace.mk' G x (s x))
    (hdom : ∀ z, s z = 0 → ∃ g : L z →L[ℝ] TangentSpace I z,
      complexLinearPartContinuousLinearMap (J.toEndomorphism z)
          (Complex.smulIEquiv (L z) : L z →L[ℝ] L z) (sectionLinearization (F := G) I id s z) ∘L
        g = .id ℝ _ ∧
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism z)
          (Complex.smulIEquiv (L z) : L z →L[ℝ] L z) (sectionLinearization (F := G) I id s z)‖ *
        ‖g‖ < 1) :
    (((hJ.isNondegenerate.volumeOrientation hE).toHomologicalOrientation hE).evalFundamentalClass
        hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass G L hG)).down = {x | s x = 0}.ncard := by
  have hZ := hJ.finite_setOf_eq_zero hE hG hs hdom
  rw [complexEulerClass_def,
    VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign_of_boundaryless hE _ _ _
      hs.continuous (fun z _ ↦ (hs z).mdifferentiableAt one_ne_zero) ?_ hZ,
    Set.ncard_eq_toFinset_card _ hZ, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  · refine Finset.sum_congr rfl fun z hz ↦ ite_eq_left ?_
    obtain ⟨g, hg, hgn⟩ := hdom z (hZ.mem_toFinset.1 hz)
    exact hJ.exists_orientation_map_eq_complex hE hG hg hgn
  · intro z hz
    obtain ⟨g, hg, hgn⟩ := hdom z hz
    obtain ⟨D, hD, -⟩ := hJ.exists_orientation_map_eq_complex hE hG hg hgn
    rw [← hD]
    exact D.surjective

end SmoothTwoForm

end TauCeti
