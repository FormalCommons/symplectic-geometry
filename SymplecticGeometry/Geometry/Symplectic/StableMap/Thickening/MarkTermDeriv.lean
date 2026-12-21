/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular
import SymplecticGeometry.Analysis.Calculus.FDeriv.ContinuousLinearMap
import SymplecticGeometry.Geometry.Symplectic.StableMap.PerturbationDeriv

/-!
# The derivative of the mark term along a smooth family

The mark term `SymplecticGeometry.StableMap.ThickenedMap.markPerturbation x w` of a thickened map
`x` depends on a map `u` through `u z` and through the motion of the extra marks
(`ThickenedMap.markDirection`), which vanishes at the values of `x.u` at the marks
(`ThickenedMap.markDirection_u`). This file computes its derivative along a smooth family
`t ↦ (u t, e t)` through `x.u`, with `e` only continuous at `0`. The derivatives are stated with

* `SymplecticGeometry.StableMap.ThickenedMap.markTermIn x w α z y d e`: the mark terms of `α` in
  an arbitrary direction `d` of the auxiliary marks, bilinear in `d` and `e`: the antilinear part,
  for `Jfam x.p` at `y`, of the derivative in the marks of the pullback
  (`Datum.pullbackIsoDeriv`) of the perturbation of `e`, in the direction `d`, composed with the
  differential of `x.φ α`. The mark terms themselves are these in the direction of the motion of
  the marks (`ThickenedMap.markTerm_eq_markTermIn`).

The derivatives:

* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_markTerm`: for one datum `α`, the
  derivative at `t = 0` of the mark terms of `α` (`ThickenedMap.markTerm`) at `u t z` and the
  values of `u t` at the extra marks, applied to `e t`, is `ThickenedMap.markTermIn` of `e 0` at
  `u 0 z`, in the direction `D` of the derivative at `0` of the motion of the marks. The direction
  `D` is the derivative of the followed marks carried to the fibre
  (`ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks`).
* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_markPerturbation`: the same for the mark
  term, as the sum over the data (`SymplecticGeometry.StableMap.sectionDeriv_sum`).
* `SymplecticGeometry.StableMap.ThickenedMap.hasDerivAt_sectionInChart_markTerm`: the first, read
  in the chart at `u 0 z`, as a derivative that exists; this is what shows that the readings of
  the mark terms of the data are differentiable, as the sum needs.

For a fixed vector `f`, the mark term is `G (ys t) (u t z)`, with `ys t` the values of `u t` at
the extra marks and `G` smooth in both (`ThickenedMap.isMultipointTerm_markTerm`), so its
derivative splits into two partial derivatives
(`SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_mfderiv`). The one in `u t z`
vanishes, since `G (ys 0) q = 0` for every `q` (`ThickenedMap.markTerm_u`); the one in `ys` is the
chain rule through the linear dependence of the mark term on the direction of the marks. The
reading in a chart is linear in the vector and vanishes at `t = 0`, so for a family `e t` that is
only continuous at `0`, only `e 0` enters the derivative
(`SymplecticGeometry.hasDerivAt_linearMap_apply_of_eq_zero`). This is the motion of the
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
  {w : ∀ α : A, α.val.chart.Unfolding (x.b α)} {α : A}

section MarkTermIn

variable (w α)

/-- **The mark terms of a datum in a given direction** of the auxiliary marks: for a point `z`, a
target point `y`, a tuple `d` of tangent vectors at the auxiliary marks of the curve over `x.b α`
and a vector `e` of the obstruction space, the antilinear part, for the complex structure of the
curve at `z` and for `Jfam x.p` at `y`, of the derivative in the marks of the pullback of the
perturbation of `e` (`Datum.pullbackIsoDeriv`), at `x.φ α z` and for the constant map with value
`y`, in the direction `d`, composed with the differential of `x.φ α` at `z`. It is real bilinear
in `d` and `e`. The mark terms `ThickenedMap.markTerm` are these in the direction of the motion
of the extra marks (`ThickenedMap.markTerm_eq_markTermIn`). -/
def markTermIn (z : Σ i, x.curve.X i) (y : M) :
    (Fin α.val.r → ℂ) →ₗ[ℝ] α.val.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  (((ContinuousLinearMap.coeLM ℝ).comp (α.val.pullbackIsoDerivₗ (w α) (x.φ α z) y)).flip).compr₂
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt y).toLinearMap ∘ₗ
      (ContinuousLinearMap.coeLM ℝ : (ℂ →L[ℝ] F) →ₗ[ℝ] ℂ →ₗ[ℝ] F) ∘ₗ
      ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)).toLinearMap)

/-- The value of the mark terms of a datum in a given direction, unbundled. -/
theorem markTermIn_apply (z : Σ i, x.curve.X i) (y : M) (d : Fin α.val.r → ℂ) (e : α.val.E) :
    x.markTermIn w α z y d e = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt y).toLinearMap
      ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
        (α.val.pullbackIsoDeriv e (w α) (x.φ α z) y d) : ℂ →ₗ[ℝ] F)) := by
  simp only [markTermIn, LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coeLM_apply, Datum.pullbackIsoDerivₗ_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe]
  -- `LinearMap.comp_apply` does not fire on the last composition, whose middle space is
  -- `ℂ →ₗ[ℝ] F` on one side and the tangent spaces on the other.
  rfl

variable [FiniteDimensional ℝ F] in
/-- The mark terms of a datum are its mark terms in the direction of the motion of the extra
marks, reindexed as the auxiliary marks of the fibre. -/
theorem markTerm_eq_markTermIn (z : Σ i, x.curve.X i) (y : M) (ys : Fin α.val.r → M) :
    x.markTerm w α z y ys = x.markTermIn w α z y (x.markDirection α ys ∘ (x.φ α).perm.symm) := by
  ext e : 1
  rw [markTerm_apply, markTermIn_apply]

end MarkTermIn

variable [FiniteDimensional ℝ F] [T2Space M] {u : ℝ → (Σ i, x.curve.X i) → M}

/-- The derivative of the mark terms of `α` along a smooth family through `x.u`, for a fixed
vector `f` of the obstruction space: `ThickenedMap.sectionDeriv_markTerm` for a constant family
of vectors. -/
private theorem sectionDeriv_markTerm_const (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) (f : α.val.E)
    (z : Σ i, x.curve.X i) :
    sectionDeriv u
        (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) f) z =
      x.markTermIn w α z (u 0 z) (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
        (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
          (x.φ α).perm.symm) 0 1) f := by
  set q₀ := u 0 z
  -- The linear map that sends a direction of the marks to the mark term at `q₀` in it.
  set Λ : (Fin α.val.r → ℂ) →L[ℝ] ℂ →L[ℝ] F :=
    LinearMap.toContinuousLinearMap ((x.markTermIn w α z q₀).flip f)
  -- `Λ` takes values in `ℂ →L[ℝ] F`, and `ThickenedMap.markTermIn` in maps of tangent spaces,
  -- which are the same type but not syntactically, so the lemmas about `Λ` do not rewrite.
  have hΛ (d : Fin α.val.r → ℂ) : Λ d = x.markTermIn w α z q₀ d f := rfl
  refine Eq.trans ?_ (hΛ _)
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
  set md : (Fin α.val.r → M) → Fin α.val.r → ℂ := fun p ↦ x.markDirection α p ∘ (x.φ α).perm.symm
  have hmd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I)
      𝓘(ℝ, Fin α.val.r → ℂ) md (ys 0) :=
    (x.contMDiff_markDirection_comp α (x.φ α).perm.symm).mdifferentiableAt (by simp)
  have hGΛ : (fun p ↦ G p q₀) = fun p ↦ Λ (md p) := by
    funext p
    simp only [G, markTerm_eq_markTermIn]
    exact (hΛ _).symm
  have h1 : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) 𝓘(ℝ, ℂ →L[ℝ] F)
      (fun p ↦ Λ (md p)) (ys 0) (Λ ∘L mfderiv (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I)
        𝓘(ℝ, Fin α.val.r → ℂ) md (ys 0)) :=
    Λ.hasMFDerivAt.comp (ys 0) hmd.hasMFDerivAt
  have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ) (md ∘ ys) 0 =
      mfderiv (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) 𝓘(ℝ, Fin α.val.r → ℂ) md (ys 0) ∘L
        mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) ys 0 :=
    (hmd.hasMFDerivAt.comp 0 hy.hasMFDerivAt).mfderiv
  rw [hGΛ, h1.mfderiv]
  refine (zero_add _).trans (congrArg Λ ?_)
  exact (congrArg (fun L ↦ L 1) h2).symm

/-- Along a smooth family, the reading in the chart at `u 0 z` of the mark terms of `α` at a
fixed vector `f` of the obstruction space is differentiable at `t = 0`. -/
private theorem differentiableAt_sectionInChart_markTerm (hu : IsSmoothFamily I u)
    (f : α.val.E) (z : Σ i, x.curve.X i) :
    DifferentiableAt ℝ (sectionInChart (u 0 z) u
      (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) f) z) 0 := by
  simpa using (Perturbation.ofMultipointLinear (fun k ↦ (x.marking α).point (.inr k))
    (x.isMultipointTerm_markTerm w α)).differentiableAt_sectionInChart u (fun _ ↦ f) z hu
    contDiff_const

/-- **The mark terms of a datum along a smooth family, read in a chart, have a derivative.** Let
`u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`, and `e` a family of vectors of the obstruction space of `α`, continuous at `0`. At
every point `z`, the reading in the extended chart of `M` at `u 0 z` of the mark terms of `α` at
`u t z` and the values of `u t` at the extra marks, applied to `e t`, has a derivative at `t = 0`:
the mark term of `e 0` at `z` and `u 0 z` (`ThickenedMap.markTermIn`) in the direction of the
derivative at `0` of the motion of the marks
`t ↦ x.markDirection α (fun k ↦ u t x_k) ∘ (x.φ α).perm.symm`. -/
theorem hasDerivAt_sectionInChart_markTerm (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {e : ℝ → α.val.E} (he : ContinuousAt e 0) (z : Σ i, x.curve.X i) :
    HasDerivAt (sectionInChart (u 0 z) u
        (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) (e t))
        z)
      (x.markTermIn w α z (u 0 z) (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
        (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
          (x.φ α).perm.symm) 0 1) (e 0)) 0 := by
  set ys : ℝ → Fin α.val.r → M := fun t k ↦ u t ((x.marking α).point (.inr k))
  -- The chart readings at time `t`, as a linear map of the vector of the obstruction space.
  set L : ℝ → α.val.E →ₗ[ℝ] ℂ →L[ℝ] F := fun t ↦
    { toFun := fun f ↦ sectionInChart (u 0 z) u (fun t z ↦ x.markTerm w α z (u t z) (ys t) f) z t
      map_add' := fun f f' ↦ by
        simp only [map_add]
        exact congrFun (sectionInChart_add _ u _ _ z) t
      map_smul' := fun c f ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact congrFun (sectionInChart_smul _ u _ c z) t }
  have hLapp (t : ℝ) (f : α.val.E) : L t f =
      sectionInChart (u 0 z) u (fun t z ↦ x.markTerm w α z (u t z) (ys t) f) z t := rfl
  -- The right side, as a linear map of the vector of the obstruction space.
  set Λ : α.val.E →ₗ[ℝ] ℂ →L[ℝ] F := x.markTermIn w α z (u 0 z) (mfderiv 𝓘(ℝ)
    𝓘(ℝ, Fin α.val.r → ℂ) (fun t ↦ x.markDirection α (ys t) ∘ (x.φ α).perm.symm) 0 1)
  have hL (f : α.val.E) : HasDerivAt (fun t ↦ L t f) (Λ f) 0 := by
    have h := (differentiableAt_sectionInChart_markTerm (w := w) hu f z).hasDerivAt
    rwa [← sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt,
      sectionDeriv_markTerm_const hu h0 f z] at h
  have hL0 : L 0 = 0 := by
    have : ys 0 = fun k ↦ x.u ((x.marking α).point (.inr k)) := by simp only [ys, h0]
    ext f : 1
    simp only [hLapp, sectionInChart_def, this, markTerm_u,
      LinearMap.zero_apply, ContinuousLinearMap.comp_zero]
    -- The zero maps into `TangentSpace I (u 0 z)` and into `F` are the same map.
    rfl
  have hread : sectionInChart (u 0 z) u
      (fun t z ↦ x.markTerm w α z (u t z) (ys t) (e t)) z = fun t ↦ L t (e t) := by
    funext t
    rw [hLapp, sectionInChart_def, sectionInChart_def]
  rw [hread]
  exact hasDerivAt_linearMap_apply_of_eq_zero hL hL0 he

/-- **The derivative of the mark terms of a datum along a smooth family.** Let `u` be a smooth
family of maps from the normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u`, and `e` a
family of vectors of the obstruction space of `α`, continuous at `0`. Then at every point `z`, the
derivative at `t = 0` of the mark terms of `α` at `u t z` and the values of `u t` at the extra
marks, applied to `e t`, is the mark term of `e 0` at `z` and `u 0 z` (`ThickenedMap.markTermIn`)
in the direction `D`. Here `D` is the derivative at `0` of the motion of the marks
`t ↦ x.markDirection α (fun k ↦ u t x_k) ∘ (x.φ α).perm.symm`, which is also the derivative of
the followed marks carried to the fibre
(`ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks`). -/
theorem sectionDeriv_markTerm (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) {e : ℝ → α.val.E}
    (he : ContinuousAt e 0) (z : Σ i, x.curve.X i) :
    sectionDeriv u
        (fun t z ↦ x.markTerm w α z (u t z) (fun k ↦ u t ((x.marking α).point (.inr k))) (e t))
        z =
      x.markTermIn w α z (u 0 z) (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
        (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
          (x.φ α).perm.symm) 0 1) (e 0) := by
  rw [sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt]
  exact (hasDerivAt_sectionInChart_markTerm hu h0 he z).deriv

/-- **The derivative of the mark term along a smooth family.** Let `u` be a smooth family of maps
from the normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u`, and `e` a family of
parameters continuous at `0`. Then at every point `z`, the derivative at `t = 0` of the mark term
`ThickenedMap.markPerturbation x w` at `u t` and `e t` is the sum over the data `α` of the
derivatives of their mark terms (`ThickenedMap.sectionDeriv_markTerm`): the mark terms of
`e 0 α` at `z` and `u 0 z` (`ThickenedMap.markTermIn`), in the directions of the derivatives at
`0` of the motions of the marks. -/
theorem sectionDeriv_markPerturbation (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {e : ℝ → (α : A) → α.val.E} (he : ContinuousAt e 0) (z : Σ i, x.curve.X i) :
    sectionDeriv u (fun t z ↦ (x.markPerturbation w).toFun (u t) z (e t)) z =
      ∑ α : A, x.markTermIn w α z (u 0 z) (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
        (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
          (x.φ α).perm.symm) 0 1) (e 0 α) := by
  have he' (α : A) : ContinuousAt (fun t ↦ e t α) 0 := (continuous_apply α).continuousAt.comp he
  simp only [markPerturbation_toFun_apply]
  rw [sectionDeriv_sum _ (hu.continuous z).continuousAt fun α _ ↦
    (hasDerivAt_sectionInChart_markTerm hu h0 (he' α) z).differentiableAt]
  exact Finset.sum_congr rfl fun α _ ↦ sectionDeriv_markTerm hu h0 (he' α) z

end ThickenedMap

end StableMap

end SymplecticGeometry

end
