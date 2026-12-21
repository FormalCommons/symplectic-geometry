/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular
import SymplecticGeometry.Geometry.Symplectic.StableMap.PerturbationDeriv

/-!
# The derivative of the mark term along a smooth family

The mark term `SymplecticGeometry.StableMap.ThickenedMap.markPerturbation x w` of a thickened map
`x` depends on a map `u` through `u z` and through the motion of the extra marks
(`ThickenedMap.markDirection`), which vanishes at the values of `x.u` at the marks
(`ThickenedMap.markDirection_u`). This file computes its derivative along a smooth family
`t ↦ (u t, e t)` through `x.u`, with `e` only continuous at `0`:

* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_markTerm`: for one datum `α`, the
  derivative at `t = 0` of the mark terms of `α` (`ThickenedMap.markTerm`) at `u t z` and the
  values of `u t` at the extra marks, applied to `e t`, is the antilinear part, for `Jfam x.p` at
  `u 0 z`, of the derivative in the marks of the pullback (`Datum.pullbackIsoDeriv`) of the
  perturbation of `e 0`, in the direction `D` of the derivative at `0` of the motion of the marks,
  composed with the differential of `x.φ α`. The direction `D` is the derivative of the followed
  marks carried to the fibre (`ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks`).
* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_markPerturbation`: the same for the mark
  term, as the sum over the data.
* `SymplecticGeometry.StableMap.ThickenedMap.hasDerivAt_sectionInChart_markTerm`: the first, read
  in the chart at `u 0 z`, as a derivative that exists; this is what adds over the data.

For a fixed vector `f`, the mark term is `G (ys t) (u t z)`, with `ys t` the values of `u t` at
the extra marks and `G` smooth in both (`ThickenedMap.isMultipointTerm_markTerm`), so its
derivative splits into two partial derivatives
(`SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_mfderiv`). The one in `u t z`
vanishes, since `G (ys 0) q = 0` for every `q` (`ThickenedMap.markTerm_u`); the one in `ys` is the
chain rule through the linear dependence of the mark term on the direction of the marks. A family
`e t` is a combination of the vectors of a basis with coefficients continuous at `0`, and each
such coefficient multiplies a reading that vanishes at `t = 0`, so only its value at `0` enters
the derivative (Tau Ceti's `HasFDerivWithinAt.clm_apply_of_eq_zero`). This is the motion of the
extra marks to first order in Pardon's definition of the regular locus ([Pardon2016], §9.1 and
Definition 9.2.5).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1 and Definition 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x : ThickenedMap Jfam β A}
  {w : ∀ α : A, α.val.chart.Unfolding (x.b α)} {α : A} [FiniteDimensional ℝ F] [T2Space M]
  {u : ℝ → (Σ i, x.curve.X i) → M}

/-- The derivative of the mark terms of `α` along a smooth family through `x.u`, for a fixed
vector `f` of the obstruction space: `ThickenedMap.sectionDeriv_markTerm` for a constant family
of vectors. -/
private theorem sectionDeriv_markTerm_const (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) (f : α.val.E)
    (z : Σ i, x.curve.X i) :
    sectionDeriv u
        (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) f) z =
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
          (α.val.pullbackIsoDeriv f (w α) (x.φ α z) (u 0 z)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
              (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
                (x.φ α).perm.symm) 0 1)) : ℂ →ₗ[ℝ] F)) := by
  set q₀ := u 0 z
  set ys : ℝ → Fin α.val.r → M := fun t k ↦ u t ((x.marking α).point (.inr k))
  set G : (Fin α.val.r → M) → ∀ q : M, ℂ →L[ℝ] TangentSpace I q :=
    fun p q ↦ x.markTerm w α z q p f
  have hys0 : ys 0 = fun k ↦ x.u ((x.marking α).point (.inr k)) := by
    simp only [ys, h0]
  have hG : MDifferentiableAt ((ModelWithCorners.pi fun _ : Fin α.val.r ↦ I).prod I)
      𝓘(ℝ, ℂ →L[ℝ] F)
      (fun p : (Fin α.val.r → M) × M ↦
        (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2 ∘L G p.1 p.2)
      (ys 0, q₀) := by
    have h := ((x.isMultipointTerm_markTerm w α f).contMDiffOn_continuousLinearMapAt_comp z
      q₀).contMDiffAt (prod_mem_nhds ((chartAt H q₀).open_source.mem_nhds
        (mem_chart_source H q₀)) (Filter.univ_mem (f := 𝓝 (ys 0))))
    exact (h.comp (ys 0, q₀) (contMDiffAt_snd.prodMk contMDiffAt_fst)).mdifferentiableAt
      one_ne_zero
  have hy : MDifferentiableAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) ys 0 :=
    (contMDiffAt_pi_iff.2 fun k ↦ (hu.contMDiff_apply_left _).contMDiffAt).mdifferentiableAt
      (by simp)
  have hu' : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0 :=
    (hu.contMDiff_apply_left z).mdifferentiableAt (by simp)
  rw [sectionDeriv_eq_sectionDeriv_add_mfderiv (s₀ := fun _ _ ↦ 0) G hG hy hu'
    (.of_forall fun t ↦ rfl) (.of_forall fun t ↦ ?_)]
  swap
  · simp only [G, hys0, markTerm_u, LinearMap.zero_apply]
  rw [sectionDeriv_zero (hu.continuous z).continuousAt]
  -- The linear map that sends a direction of the marks to the mark term at `q₀` in it.
  set Λ : (Fin α.val.r → ℂ) →L[ℝ] ℂ →L[ℝ] F :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt q₀).toLinearMap ∘ₗ
        (ContinuousLinearMap.coeLM ℝ : (ℂ →L[ℝ] F) →ₗ[ℝ] ℂ →ₗ[ℝ] F) ∘ₗ
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)).toLinearMap) ∘ₗ
        (α.val.pullbackIsoDeriv f (w α) (x.φ α z) q₀).toLinearMap)
  set md : (Fin α.val.r → M) → Fin α.val.r → ℂ := fun p ↦ x.markDirection α p ∘ (x.φ α).perm.symm
  have hmd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I)
      𝓘(ℝ, Fin α.val.r → ℂ) md (ys 0) :=
    (x.contMDiff_markDirection_comp α (x.φ α).perm.symm).mdifferentiableAt (by simp)
  have hGΛ : (fun p ↦ G p q₀) = fun p ↦ Λ (md p) := by
    funext p
    simp only [G, markTerm_apply]
    rfl
  have h1 : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) 𝓘(ℝ, ℂ →L[ℝ] F)
      (fun p ↦ Λ (md p)) (ys 0) (Λ ∘L mfderiv (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I)
        𝓘(ℝ, Fin α.val.r → ℂ) md (ys 0)) :=
    Λ.hasMFDerivAt.comp (ys 0) hmd.hasMFDerivAt
  have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ) (md ∘ ys) 0 =
      mfderiv (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) 𝓘(ℝ, Fin α.val.r → ℂ) md (ys 0) ∘L
        mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) ys 0 :=
    (hmd.hasMFDerivAt.comp 0 hy.hasMFDerivAt).mfderiv
  rw [hGΛ, h1.mfderiv]
  have h3 := congrArg (fun L ↦ Λ (L 1)) h2
  exact (zero_add _).trans h3.symm
/-- Along a smooth family, the reading in the chart at `u 0 z` of the mark terms of `α` at a
fixed vector `f` of the obstruction space is differentiable at `t = 0`. -/
private theorem differentiableAt_sectionInChart_markTerm (hu : IsSmoothFamily I u)
    (f : α.val.E) (z : Σ i, x.curve.X i) :
    DifferentiableAt ℝ (sectionInChart (u 0 z) u
      (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) f) z) 0 := by
  set q₀ := u 0 z
  set Φ : M × (Fin α.val.r → M) → ℂ →L[ℝ] F := fun p ↦
    (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.1 ∘L
      x.markTerm w α z p.1 p.2 f
  have hΦ : MDifferentiableAt (I.prod (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I))
      𝓘(ℝ, ℂ →L[ℝ] F) Φ (q₀, fun k ↦ u 0 ((x.marking α).point (.inr k))) :=
    (((x.isMultipointTerm_markTerm w α f).contMDiffOn_continuousLinearMapAt_comp z
      q₀).contMDiffAt (prod_mem_nhds ((chartAt H q₀).open_source.mem_nhds
        (mem_chart_source H q₀)) Filter.univ_mem)).mdifferentiableAt one_ne_zero
  have hc : MDifferentiableAt 𝓘(ℝ) (I.prod (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I))
      (fun t ↦ (u t z, fun k ↦ u t ((x.marking α).point (.inr k)))) 0 :=
    ((hu.contMDiff_apply_left z).contMDiffAt.prodMk
      (contMDiffAt_pi_iff.2 fun k ↦ (hu.contMDiff_apply_left _).contMDiffAt)).mdifferentiableAt
        (by simp)
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), u t z ∈ (chartAt H q₀).source :=
    (hu.continuous z).continuousAt.preimage_mem_nhds ((chartAt H q₀).open_source.mem_nhds
      (mem_chart_source H q₀))
  refine (mdifferentiableAt_iff_differentiableAt.1 (hΦ.comp 0 hc)).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with t ht
  rw [sectionInChart_def, ← TangentBundle.continuousLinearMapAt_trivializationAt ht]
  -- `Φ` is this composite by definition.
  rfl

/-- **The mark terms of a datum along a smooth family, read in a chart, have a derivative.** Let
`u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`, and `e` a family of vectors of the obstruction space of `α`, continuous at `0`. At
every point `z`, the reading in the extended chart of `M` at `u 0 z` of the mark terms of `α` at
`u t z` and the values of `u t` at the extra marks, applied to `e t`, has a derivative at `t = 0`:
the antilinear part, for the complex structure of the curve at `z` and for `Jfam x.p` at `u 0 z`,
of the derivative in the marks of the pullback of the perturbation of `e 0`
(`Datum.pullbackIsoDeriv`), at `x.φ α z` and for the constant map with value `u 0 z`, in the
direction of the derivative at `0` of the motion of the marks
`t ↦ x.markDirection α (fun k ↦ u t x_k) ∘ (x.φ α).perm.symm`, composed with the differential of
`x.φ α` at `z`. -/
theorem hasDerivAt_sectionInChart_markTerm (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {e : ℝ → α.val.E} (he : ContinuousAt e 0) (z : Σ i, x.curve.X i) :
    HasDerivAt (sectionInChart (u 0 z) u
        (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) (e t))
        z)
      (LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
          (α.val.pullbackIsoDeriv (e 0) (w α) (x.φ α z) (u 0 z)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
              (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
                (x.φ α).perm.symm) 0 1)) : ℂ →ₗ[ℝ] F))) 0 := by
  set b := Module.finBasis ℝ α.val.E
  set ys : ℝ → Fin α.val.r → M := fun t k ↦ u t ((x.marking α).point (.inr k))
  set R : Fin (Module.finrank ℝ α.val.E) → ℝ → ℂ →L[ℝ] F := fun j ↦
    sectionInChart (u 0 z) u (fun t z ↦ x.markTerm w α z (u t z) (ys t) (b j)) z
  have hread : sectionInChart (u 0 z) u (fun t z ↦ x.markTerm w α z (u t z) (ys t) (e t)) z =
      fun t ↦ ∑ j, b.repr (e t) j • R j t := by
    funext t
    ext v
    refine (sectionInChart_apply _ _ _ _ _ v).trans ?_
    conv_lhs => rw [← b.sum_repr (e t)]
    simp only [R, map_sum, map_smul, sum_apply, smul_apply]
    erw [sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    erw [smul_apply, map_smul]
    exact congrArg _ (sectionInChart_apply (u 0 z) u
      (fun t z ↦ x.markTerm w α z (u t z) (ys t) (b j)) z t v).symm
  have hR0 (j) : R j 0 = 0 := by
    have : ys 0 = fun k ↦ x.u ((x.marking α).point (.inr k)) := by simp only [ys, h0]
    simp only [R, sectionInChart_def, this, markTerm_u, LinearMap.zero_apply,
      ContinuousLinearMap.comp_zero]
    rfl
  set S : Fin (Module.finrank ℝ α.val.E) → ℂ →L[ℝ] F := fun j ↦
    sectionDeriv u (fun t z ↦ x.markTerm w α z (u t z) (ys t) (b j)) z with hS
  have hRd (j) : HasDerivAt (R j) (S j) 0 := by
    have h := (differentiableAt_sectionInChart_markTerm (w := w) hu (b j) z).hasDerivAt
    rw [← sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt] at h
    exact h
  have hc (j) : ContinuousAt (fun t ↦ b.repr (e t) j) 0 :=
    ((LinearMap.continuous_of_finiteDimensional ((b.coord j))).continuousAt).comp he
  have hsum : HasDerivAt (fun t ↦ ∑ j, b.repr (e t) j • R j t) (∑ j, b.repr (e 0) j • S j) 0 := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have h := (hRd j).hasFDerivAt.hasFDerivWithinAt (s := Set.univ).clm_apply_of_eq_zero
      (c := fun t ↦ b.repr (e t) j • ContinuousLinearMap.id ℝ (ℂ →L[ℝ] F))
      ((hc j).smul continuousAt_const).continuousWithinAt (hR0 j)
    simpa using (h.hasFDerivAt Filter.univ_mem).hasDerivAt
  -- The right side is linear in the vector `e 0`.
  set D : Fin α.val.r → ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
    (fun t ↦ x.markDirection α (ys t) ∘ (x.φ α).perm.symm) 0 1
  set Λ : α.val.E →ₗ[ℝ] ℂ →L[ℝ] F :=
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap ∘ₗ
        (ContinuousLinearMap.coeLM ℝ : (ℂ →L[ℝ] F) →ₗ[ℝ] ℂ →ₗ[ℝ] F) ∘ₗ
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)).toLinearMap ∘ₗ
        (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] F) D).toLinearMap) ∘ₗ
      α.val.pullbackIsoDerivₗ (w α) (x.φ α z) (u 0 z)
  have hSΛ (j) : S j = Λ (b j) := by
    rw [hS]
    refine (sectionDeriv_markTerm_const (w := w) hu h0 (b j) z).trans ?_
    simp only [Λ, LinearMap.coe_comp, Function.comp_apply, Datum.pullbackIsoDerivₗ_apply]
    rfl
  rw [hread]
  refine hsum.congr_deriv ?_
  refine (Finset.sum_congr rfl fun j _ ↦ congrArg (b.repr (e 0) j • ·) (hSΛ j)).trans ?_
  refine (Finset.sum_congr rfl fun j _ ↦ (map_smul Λ (b.repr (e 0) j) (b j)).symm).trans ?_
  rw [← map_sum, b.sum_repr]
  simp only [Λ, LinearMap.coe_comp, Function.comp_apply, Datum.pullbackIsoDerivₗ_apply]
  rfl

/-- **The derivative of the mark terms of a datum along a smooth family.** Let `u` be a smooth
family of maps from the normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u`, and `e` a
family of vectors of the obstruction space of `α`, continuous at `0`. Then at every point `z`, the
derivative at `t = 0` of the mark terms of `α` at `u t z` and the values of `u t` at the extra
marks, applied to `e t`, is the antilinear part, for the complex structure of the curve at `z` and
for `Jfam x.p` at `u 0 z`, of the derivative in the marks of the pullback of the perturbation of
`e 0` (`Datum.pullbackIsoDeriv`), at `x.φ α z` and for the constant map with value `u 0 z`, in the
direction `D`, composed with the differential of `x.φ α` at `z`. Here `D` is the derivative at
`0` of the motion of the marks `t ↦ x.markDirection α (fun k ↦ u t x_k) ∘ (x.φ α).perm.symm`,
which is also the derivative of the followed marks carried to the fibre
(`ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks`). -/
theorem sectionDeriv_markTerm (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) {e : ℝ → α.val.E}
    (he : ContinuousAt e 0) (z : Σ i, x.curve.X i) :
    sectionDeriv u
        (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) (e t))
        z =
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
          (α.val.pullbackIsoDeriv (e 0) (w α) (x.φ α z) (u 0 z)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
              (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
                (x.φ α).perm.symm) 0 1)) : ℂ →ₗ[ℝ] F)) := by
  rw [sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt]
  exact (hasDerivAt_sectionInChart_markTerm hu h0 he z).deriv

/-- **The derivative of the mark term along a smooth family.** Let `u` be a smooth family of maps
from the normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u`, and `e` a family of
parameters continuous at `0`. Then at every point `z`, the derivative at `t = 0` of the mark term
`ThickenedMap.markPerturbation x w` at `u t` and `e t` is the sum over the data `α` of the
derivatives of their mark terms (`ThickenedMap.sectionDeriv_markTerm`): the antilinear parts, for
`Jfam x.p` at `u 0 z`, of the derivatives in the marks of the pullbacks of the perturbations of
`e 0 α` at `x.φ α z`, in the directions of the derivatives at `0` of the motions of the marks,
composed with the differentials of `x.φ α` at `z`. -/
theorem sectionDeriv_markPerturbation (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {e : ℝ → (α : A) → α.val.E} (he : ContinuousAt e 0) (z : Σ i, x.curve.X i) :
    sectionDeriv u (fun t z ↦ (x.markPerturbation w).toFun (u t) z (e t)) z =
      ∑ α : A, LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
          (α.val.pullbackIsoDeriv (e 0 α) (w α) (x.φ α z) (u 0 z)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
              (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
                (x.φ α).perm.symm) 0 1)) : ℂ →ₗ[ℝ] F)) := by
  have hread : sectionInChart (u 0 z) u
      (fun t z ↦ (x.markPerturbation w).toFun (u t) z (e t)) z = fun t ↦ ∑ α : A,
        sectionInChart (u 0 z) u (fun t z ↦ x.markTerm w α z (u t z)
          (fun k ↦ u t ((x.marking α).point (.inr k))) (e t α)) z t := by
    funext t
    ext v
    refine (sectionInChart_apply _ _ _ _ _ v).trans ?_
    simp only [markPerturbation_toFun_apply]
    erw [sum_apply, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun α _ ↦ (sectionInChart_apply (u 0 z) u
      (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) (e t α))
      z t v).symm
  rw [sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt, hread]
  exact (HasDerivAt.fun_sum fun α _ ↦ hasDerivAt_sectionInChart_markTerm hu h0
    ((continuous_apply α).continuousAt.comp he) z).deriv

end ThickenedMap

end StableMap

end SymplecticGeometry

end
