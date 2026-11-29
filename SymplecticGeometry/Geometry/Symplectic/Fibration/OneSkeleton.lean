/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTransgression
public import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.HomologyLift
import SymplecticGeometry.Geometry.Manifold.DeRham.PeriodicLoop
import SymplecticGeometry.Geometry.Symplectic.Fibration.BoundsSmoothDisc
import SymplecticGeometry.Topology.Homotopy.Path
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy

/-!
# Symplectic trivializations over an open set of the base

Let `proj : M → B` carry a smooth atlas `A` with model fibre `F`, and let `σ` be a two-form on
`F`. A *symplectic trivialization over an open set* `U ⊆ B` is a trivialization
`Φ : Bundle.Trivialization F proj` with base set `U` that is smooth with a smooth inverse and
whose coordinate changes with the charts of `A`, at each point of `U` and of their base sets,
preserve `σ`. The library has no separate name for this: it is
`Φ.IsContMDiffCoordChangeMem IM IB A (TauCeti.SmoothForm.diffeomorphStabilizer σ)`
(`Bundle.Trivialization.IsContMDiffCoordChangeMem`), with `U = Φ.baseSet`.

Such a trivialization is always an assumption here: nothing in this file shows that one exists
over a given open set.

Restricting `Φ` to a smooth `1`-periodic loop `γ` inside `U` gives the map
`(t, v) ↦ Φ⁻¹ (γ t, v)`, a symplectic trivialization along `γ` in the sense of
`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong`. So the loops in `U` can all be
trivialized compatibly, through one trivialization of the fibration over `U`.

The transgression along these trivializations is additive under the loop concatenation
`SymplecticGeometry.loopConcat`. On `[0, 1/2]` the concatenation of `γ₁` and `γ₂` is `γ₁`
reparametrized by `β (6 t - 1)`, and on `[1/2, 1]` it is `γ₂` reparametrized by `β (6 t - 4)`,
where `β = Real.smoothTransition`; each reparametrization runs once from `0` to `1`. The
integrand of the transgression form at time `t` depends on `t` only through the trivialization
and its time derivative there, so it scales by the derivative of the reparametrization, and a
change of variables in each half of the time interval gives the transgression forms along `γ₁`
and along `γ₂`.

The loop transgression along these trivializations is invariant under homotopy of loops in an open
set `U` contained in the base set: a loop that bounds a smooth disc in `U` has none, every
null-homotopic smooth loop in `U` bounds one
(`SymplecticGeometry.boundsSmoothDisc_of_homotopic_refl`, applied to the manifold `U`), and the
loop transgression is additive. So it is a homomorphism on
the fundamental group of `U`, and over a path-connected `U` Tau Ceti's
`TauCeti.HurewiczOne.homologyLift` makes it a homomorphism `H₁(U; ℤ) → H¹_dR(F)`, the
homomorphism of [McDuffSalamon2017], Theorem 6.5.3, given by the pull-back of a class on `M`
along `Φ`.

## Main definitions

* `Bundle.Trivialization.transgressionLoopHom`: for a class `a ∈ H²_dR(M)`, the loop
  transgression of `a` along the trivializations of smooth loops in `U` given by `Φ`, as a
  homomorphism on the fundamental group of `U`.
* `Bundle.Trivialization.transgressionHom`: its lift to `H₁(U; ℤ)`, with
  `Bundle.Trivialization.transgressionHom_loopClass`, its value on the class of a smooth loop.

## Main results

* `TauCeti.MapFiber.Atlas.loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc`: if
  `γ` bounds a smooth disc inside an open subset of the base set of `Φ`, the loop
  transgression of the trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)` along `γ` is zero.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.transgressionForm_loopConcat`: for a
  map `Θ : B × F → M` that restricts to symplectic trivializations `(t, v) ↦ Θ (γ t, v)` along
  `γ₁`, `γ₂` and `loopConcat γ₁ γ₂`, the transgression form along the concatenation is the sum
  of the two others. With `Θ (b, v) = Φ⁻¹ (b, v)` this is the additivity for loops in the base
  set of `Φ`, since their concatenation lies there (`SymplecticGeometry.range_loopConcat_subset`).
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.loopTransgression_loopConcat`: the
  same for the loop transgressions `H²(M) → H¹(F)`.
* `TauCeti.MapFiber.Atlas.loopTransgression_trivialization_eq_of_homotopic`: loops in `U` that
  are homotopic in `U` as based loops have the same loop transgression along `Φ`.

## Implementation notes

The restriction of `Φ` to a loop is
`TauCeti.MapFiber.Atlas.isSymplecticTrivializationAlong_of_trivialization`, in
`Fibration/LoopTrivialization.lean`, next to its special case for a chart of the atlas,
`TauCeti.MapFiber.Atlas.HasStructureGroup.isSymplecticTrivializationAlong_trivAt`, which it
proves.
For a loop `γ : ℝ → U` in an open set `U` contained in the base set, the restriction of `Φ`
along `Subtype.val ∘ γ` is
`TauCeti.MapFiber.Atlas.isSymplecticTrivializationAlong_of_trivialization_subtypeVal`, which the
statements about `U` use.

For `loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc`, a class of degree one on `F`
is zero once its periods on smooth loops vanish
(`TauCeti.deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero`). The period of
the loop transgression of `[τ]` on a smooth loop `c` is minus the integral of `τ` over the torus
`(s, t) ↦ Φ⁻¹ (γ t, c s)` (`homologyPeriod_loopTransgression`). A smooth disc `D` bounding `γ`
(`SymplecticGeometry.BoundsSmoothDisc.exists_isSmoothDisc`) deforms it through the tori
`(s, t) ↦ Φ⁻¹ (D (r, t), c s)` to one that depends on `s` alone, whose integral vanishes. Along
the deformation, Tau Ceti's Stokes formula for a homotopy of maps of a rectangle
(`TauCeti.rectangleIntegral_sub_rectangleIntegral_eq_sides`) leaves the integral of the closed
form `τ` unchanged, since the faces swept out by opposite edges of the square agree: `c` closes
up on `[0, 1]`, and `D` is `1`-periodic in `t`.

The proof of `transgressionForm_loopConcat` adapts that of Tau Ceti's
`TauCeti.rectangleIntegral_loopwiseTrans`, for the integrals of two-forms over rectangles along
`TauCeti.loopwiseTrans`, to the time integral in the transgression form: split the time interval
at `1/2`, identify each half with a reparametrization of one of the two loops, change variables
in each half, and evaluate the smooth transition function at the endpoints. The change of
variables is `TauCeti.IsSmoothForm.intervalIntegral_apply_mfderiv_prod_comp_prodMap`.

The proofs of `loopTransgression_trivialization_eq_of_homotopic` and of
`Bundle.Trivialization.transgressionHom` follow those of
`TauCeti.IsEhresmannConnection.holonomyFlux_eq_of_homotopic`,
`TauCeti.IsEhresmannConnection.holonomyFluxLoopHom` and
`TauCeti.IsEhresmannConnection.holonomyFluxHom` (`Fibration/FluxHomomorphism.lean`), with the
loop transgression in place of the holonomy flux and loops in `U` in place of loops in `B`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5, Theorem 6.5.3.
-/

public section

open Set Function SymplecticGeometry
open scoped Manifold ContDiff Topology

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {proj : M → B}

section Concat

variable [IsManifold IM ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF ∞ F] {A : Atlas F proj} {σ : SmoothTwoForm IF F}

/-- **The transgression form is additive under loop concatenation.** Let `Θ : B × F → M` and
let `γ₁`, `γ₂` be loops of the base such that `(t, v) ↦ Θ (γ t, v)` is a symplectic
trivialization along `γ`, for `γ` each of `γ₁`, `γ₂` and their loop concatenation
`SymplecticGeometry.loopConcat γ₁ γ₂`. Then the transgression form along the concatenation is the
sum of those along `γ₁` and along `γ₂`. This applies to the trivializations
`(t, v) ↦ Φ⁻¹ (γ t, v)` that a symplectic trivialization `Φ` over an open set gives along the
loops in its base set (`isSymplecticTrivializationAlong_of_trivialization`), since the loop
concatenation of two of them lies in the base set (`SymplecticGeometry.range_loopConcat_subset`). -/
theorem IsSymplecticTrivializationAlong.transgressionForm_loopConcat {Θ : B × F → M}
    {γ₁ γ₂ : ℝ → B}
    (hc : A.IsSymplecticTrivializationAlong IM σ (loopConcat γ₁ γ₂)
      fun p ↦ Θ (loopConcat γ₁ γ₂ p.1, p.2))
    (h₁ : A.IsSymplecticTrivializationAlong IM σ γ₁ fun p ↦ Θ (γ₁ p.1, p.2))
    (h₂ : A.IsSymplecticTrivializationAlong IM σ γ₂ fun p ↦ Θ (γ₂ p.1, p.2))
    (τ : SmoothForm IM M ℝ 2) :
    hc.transgressionForm τ = h₁.transgressionForm τ + h₂.transgressionForm τ := by
  refine Subtype.ext (funext fun v ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  rw [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    hc.transgressionForm_apply, h₁.transgressionForm_apply, h₂.transgressionForm_apply]
  -- On `[0, 1/2]` the concatenation runs through `γ₁` reparametrized by `β (6 t - 1)`, and on
  -- `[1/2, 1]` through `γ₂` reparametrized by `β (6 t - 4)`, where `β = Real.smoothTransition`.
  have hd (c : ℝ) : ContDiff ℝ 1 fun t ↦ Real.smoothTransition (6 * t - c) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hτ := τ.isSmoothForm.of_le (m := 0) (by simp)
  have hcc := (hτ.continuous_apply_mfderiv_prod (hc.contMDiff.of_le (by simp)) v
    (w 0)).intervalIntegrable (μ := MeasureTheory.volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hcc _ _) (hcc _ _),
    hτ.intervalIntegral_apply_mfderiv_prod_comp_prodMap (h₁.contMDiff.of_le (by simp))
      (Ψ' := fun p ↦ Θ (loopConcat γ₁ γ₂ p.1, p.2)) (hd 1) v (w 0) (by norm_num) fun t ht ↦ ?_,
    hτ.intervalIntegral_apply_mfderiv_prod_comp_prodMap (h₂.contMDiff.of_le (by simp))
      (Ψ' := fun p ↦ Θ (loopConcat γ₁ γ₂ p.1, p.2)) (hd 4) v (w 0) (by norm_num) fun t ht ↦ ?_]
  · norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]
  · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (mk_mem_prod ht (mem_univ v))]
      with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [loopConcat_def, loopwiseTrans_of_lt _ _ hp.1.1 hp.1.2]
    rfl
  · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (mk_mem_prod ht (mem_univ v))]
      with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [loopConcat_def, loopwiseTrans_of_le _ _ hp.1.1.le hp.1.2.le]
    rfl

/-- **The loop transgression is additive under loop concatenation.** With the trivializations of
`IsSymplecticTrivializationAlong.transgressionForm_loopConcat`, the loop transgression
`H²(M) → H¹(F)` along the loop concatenation `SymplecticGeometry.loopConcat γ₁ γ₂` is the sum of
those along `γ₁` and along `γ₂`. -/
theorem IsSymplecticTrivializationAlong.loopTransgression_loopConcat {Θ : B × F → M}
    {γ₁ γ₂ : ℝ → B}
    (hc : A.IsSymplecticTrivializationAlong IM σ (loopConcat γ₁ γ₂)
      fun p ↦ Θ (loopConcat γ₁ γ₂ p.1, p.2))
    (h₁ : A.IsSymplecticTrivializationAlong IM σ γ₁ fun p ↦ Θ (γ₁ p.1, p.2))
    (h₂ : A.IsSymplecticTrivializationAlong IM σ γ₂ fun p ↦ Θ (γ₂ p.1, p.2)) :
    hc.loopTransgression = h₁.loopTransgression + h₂.loopTransgression := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨τ, rfl⟩ := deRhamCohomology.mk_surjective IM (M := M) 2 x
  rw [LinearMap.add_apply, loopTransgression_mk, loopTransgression_mk, loopTransgression_mk,
    ← map_add]
  exact congrArg _ (Subtype.ext (hc.transgressionForm_loopConcat h₁ h₂ τ))

/-- **Additivity of the loop transgression for loops in an open set.** For loops `γ₁`, `γ₂` in an
open set `U` of the base, and symplectic trivializations `(t, v) ↦ Φ⁻¹ (γ t, v)` along `γ₁`, `γ₂`
and their loop concatenation in `U`, the loop transgression along the concatenation is the sum of
those along `γ₁` and along `γ₂`. -/
theorem IsSymplecticTrivializationAlong.loopTransgression_loopConcat_subtypeVal
    {Φ : Bundle.Trivialization F proj} {U : TopologicalSpace.Opens B} {γ₁ γ₂ : ℝ → U}
    (hc : A.IsSymplecticTrivializationAlong IM σ (Subtype.val ∘ loopConcat γ₁ γ₂)
      fun p ↦ Φ.toOpenPartialHomeomorph.symm ((Subtype.val ∘ loopConcat γ₁ γ₂) p.1, p.2))
    (h₁ : A.IsSymplecticTrivializationAlong IM σ (Subtype.val ∘ γ₁)
      fun p ↦ Φ.toOpenPartialHomeomorph.symm ((Subtype.val ∘ γ₁) p.1, p.2))
    (h₂ : A.IsSymplecticTrivializationAlong IM σ (Subtype.val ∘ γ₂)
      fun p ↦ Φ.toOpenPartialHomeomorph.symm ((Subtype.val ∘ γ₂) p.1, p.2)) :
    hc.loopTransgression = h₁.loopTransgression + h₂.loopTransgression := by
  have heq : Subtype.val ∘ loopConcat γ₁ γ₂ = loopConcat (Subtype.val ∘ γ₁) (Subtype.val ∘ γ₂) :=
    funext fun t ↦ apply_loopConcat Subtype.val γ₁ γ₂ t
  revert hc
  rw [heq]
  exact fun hc ↦ hc.loopTransgression_loopConcat (Θ := Φ.toOpenPartialHomeomorph.symm) h₁ h₂

omit [IsManifold IM ∞ M] in
/-- **Loops in an open set inside the base set of a symplectic trivialization.** Let `Φ` be a
symplectic trivialization over its base set and `U` an open set contained in the base set. Then
every smooth `1`-periodic loop `γ` in `U` has the symplectic trivialization
`(t, v) ↦ Φ⁻¹ (γ t, v)` along it, as a loop of the base. -/
theorem isSymplecticTrivializationAlong_of_trivialization_subtypeVal
    {Φ : Bundle.Trivialization F proj}
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ Φ.baseSet) {γ : ℝ → U}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) :
    A.IsSymplecticTrivializationAlong IM σ (Subtype.val ∘ γ)
      fun p ↦ Φ.toOpenPartialHomeomorph.symm ((Subtype.val ∘ γ) p.1, p.2) :=
  isSymplecticTrivializationAlong_of_trivialization hΦ (contMDiff_subtypeVal.comp hγ)
    (hγp.comp _) (range_subset_iff.2 fun t ↦ hU (γ t).property)

end Concat

section Disc

variable [IsManifold IM ∞ M] [FiniteDimensional ℝ EF] {F : Type} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [BoundarylessManifold IF F] [T2Space F]
  {A : Atlas F proj} {σ : SmoothTwoForm IF F} {Φ : Bundle.Trivialization F proj}

/-- **Loops bounding a disc in the base set have no loop transgression.** Let `Φ` be a symplectic
trivialization over its base set, and `γ` a loop in an open set `U` contained in the base set that
bounds a smooth disc in `U`. Then the loop transgression `H²_dR(M) → H¹_dR(F)` of the symplectic
trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)` along `γ`
(`isSymplecticTrivializationAlong_of_trivialization`) vanishes. -/
theorem loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ Φ.baseSet) {γ : ℝ → U}
    (hγ : SymplecticGeometry.BoundsSmoothDisc IB γ) (a : deRhamCohomology IM M 2) :
    (isSymplecticTrivializationAlong_of_trivialization hΦ
        (contMDiff_subtypeVal.comp hγ.contMDiff) (hγ.periodic.comp _)
        (range_subset_iff.2 fun t ↦ hU (γ t).property)).loopTransgression a = 0 := by
  obtain ⟨τ, rfl⟩ := deRhamCohomology.mk_surjective IM 2 a
  refine deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero
    fun c hc _ x q hq ↦ ?_
  have hc₀ : c 0 = x := by simpa using (hq 0).symm
  have hc₁ : c 1 = x := by simpa using (hq 1).symm
  rw [IsSymplecticTrivializationAlong.homologyPeriod_loopTransgression _ τ (hc.of_le (by simp)) hq,
    neg_eq_zero]
  obtain ⟨D, hD⟩ := hγ.exists_isSmoothDisc
  -- The tori `(s, t) ↦ Φ⁻¹ (D (r, t), c s)`, which the disc shrinks to a curve as `r` goes from
  -- `1` to `0`.
  set K : (ℝ × ℝ) × ℝ → M := fun z ↦
    Φ.toOpenPartialHomeomorph.symm ((D (z.2, z.1.2) : B), c z.1.1)
  have hK : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) IM 2 K :=
    ((Φ.contMDiff_symm_comp_prodMap hΦ.isContMDiff.contMDiffOn_symm
      (contMDiff_subtypeVal.comp hD.contMDiff) (range_subset_iff.2 fun z ↦ hU (D z).property)).comp
      (((contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contMDiff).prodMk
        (hc.comp (contDiff_fst.comp contDiff_fst).contMDiff))).of_le (by simp)
  have key := rectangleIntegral_sub_rectangleIntegral_eq_sides
    (τ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms IM _).mp τ.property) hK (0, 0) (1, 1)
  -- The faces swept by the edges `s = 0` and `s = 1` agree, since `c` is a loop on `[0, 1]`, and
  -- so do those swept by `t = 0` and `t = 1`, since the disc is periodic in `t`.
  have hs : (fun p : ℝ × ℝ ↦ K ((0, p.1), p.2)) = fun p ↦ K ((1, p.1), p.2) := by
    funext p
    simp only [K, hc₀, hc₁]
  have ht : (fun p : ℝ × ℝ ↦ K ((p.1, 0), p.2)) = fun p ↦ K ((p.1, 1), p.2) := by
    funext p
    simp only [K]
    rw [← zero_add (1 : ℝ), hD.apply_add_one (p.2, 0)]
  rw [hs, ht, sub_self, sub_self, sub_zero, sub_eq_zero] at key
  -- At `r = 0` the torus only depends on `s`, so its integral vanishes.
  have h₀ : (fun z ↦ K (z, 0)) =
      (fun s ↦ Φ.toOpenPartialHomeomorph.symm (((γ 0 : U) : B), c s)) ∘ Prod.fst := by
    funext z
    simp only [K, comp_apply, hD.apply_zero_eq]
  rw [h₀, rectangleIntegral_comp_fst] at key
  -- At `r = 1` it is the torus of the period.
  refine Eq.trans (rectangleIntegral_congr fun p hp ↦ ?_) key
  rw [uIcc_of_le zero_le_one] at hp
  have hD₁ := hD.apply_one ⟨p.2, hp.2⟩
  rw [SymplecticGeometry.BoundsSmoothDisc.path_apply] at hD₁
  simp only [K, hD₁, comp_apply]

end Disc

section Base

variable [IsManifold IM ∞ M] [FiniteDimensional ℝ EB] [IB.Boundaryless] [IsManifold IB ∞ B]
  [T2Space B] [FiniteDimensional ℝ EF] {F : Type} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF ∞ F] [BoundarylessManifold IF F] [T2Space F]
  {A : Atlas F proj} {σ : SmoothTwoForm IF F} {Φ : Bundle.Trivialization F proj}
  {U : TopologicalSpace.Opens B}

/-- **The loop transgression is invariant under homotopy in an open set.** Let `Φ` be a symplectic
trivialization over its base set, and `U` an open set contained in the base set. Let `γ₁` and `γ₂`
be smooth `1`-periodic loops in `U` whose restrictions `p₁` and `p₂` to `[0, 1]` are loops at `b₀`
that are homotopic in `U` relative to their endpoints. Then the loop transgressions of the
symplectic trivializations `(t, v) ↦ Φ⁻¹ (γ t, v)` along `γ₁` and along `γ₂` agree. -/
theorem loopTransgression_trivialization_eq_of_homotopic
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (hU : (U : Set B) ⊆ Φ.baseSet) {b₀ : U} {γ₁ γ₂ : ℝ → U}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂)
    (hγ₁p : Periodic γ₁ 1) (hγ₂p : Periodic γ₂ 1) {p₁ p₂ : Path b₀ b₀}
    (hp₁ : ∀ t : unitInterval, p₁ t = γ₁ t) (hp₂ : ∀ t : unitInterval, p₂ t = γ₂ t)
    (h : p₁.Homotopic p₂)
    (h₁ : A.IsSymplecticTrivializationAlong IM σ (Subtype.val ∘ γ₁)
      fun p ↦ Φ.toOpenPartialHomeomorph.symm ((Subtype.val ∘ γ₁) p.1, p.2))
    (h₂ : A.IsSymplecticTrivializationAlong IM σ (Subtype.val ∘ γ₂)
      fun p ↦ Φ.toOpenPartialHomeomorph.symm ((Subtype.val ∘ γ₂) p.1, p.2)) :
    h₁.loopTransgression = h₂.loopTransgression := by
  have hT {γ : ℝ → U} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) :=
    isSymplecticTrivializationAlong_of_trivialization_subtypeVal (A := A) hΦ hU hγ hγp
  have hstart {γ : ℝ → U} {p : Path b₀ b₀} (hp : ∀ t : unitInterval, p t = γ t) : γ 0 = b₀ := by
    simpa using (hp 0).symm
  -- `γ₂` run backwards, whose restriction to `[0, 1]` is `p₂.symm`.
  set γ₃ : ℝ → U := fun t ↦ γ₂ (-t)
  have hγ₃ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₃ := hγ₂.comp contDiff_neg.contMDiff
  have hγ₃p : Periodic γ₃ 1 := fun t ↦ by
    simp only [γ₃, neg_add, ← sub_eq_add_neg, hγ₂p.sub_eq]
  have hp₃ (t : unitInterval) : p₂.symm t = γ₃ t := by
    rw [Path.symm_apply, Function.comp_apply, hp₂, unitInterval.coe_symm_eq]
    simp only [γ₃]
    rw [← hγ₂p (-(t : ℝ)), neg_add_eq_sub]
  have h₃ : γ₃ 0 = b₀ := hstart hp₃
  -- A loop homotopic to `p₂`, followed by `γ₃`, bounds a disc in `U`, so its transgression
  -- vanishes.
  have key {γ : ℝ → U} {p : Path b₀ b₀} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1)
      (hp : ∀ t : unitInterval, p t = γ t) (hh : p.Homotopic p₂) :
      (hT hγ hγp).loopTransgression + (hT hγ₃ hγ₃p).loopTransgression = 0 := by
    have h₀ := hstart hp
    have hc := hγ.loopConcat hγ₃ (by rw [hγp.eq, h₀, h₃]) (by rw [hγ₃p.eq, h₀, h₃])
    rw [← IsSymplecticTrivializationAlong.loopTransgression_loopConcat_subtypeVal
      (hT hc (loopConcat_periodic _ _))]
    refine LinearMap.ext fun a ↦ ?_
    have hq (t : unitInterval) : p.collaredTrans p₂.symm t = loopConcat γ γ₃ t :=
      (loopConcat_apply_eq_collaredTrans hp hp₃ t).symm
    have hh' : (p.collaredTrans p₂.symm).Homotopic (Path.refl b₀) :=
      (Path.Homotopic.collaredTrans _ _).trans
          ((hh.hcomp (Path.Homotopic.refl _)).trans
            (Path.Homotopic.trans_symm p₂))
    have hc₀ : loopConcat γ γ₃ 0 = b₀ := by rw [loopConcat_zero, h₀]
    -- `boundsSmoothDisc_of_homotopic_refl` takes loops at `γ 0`, so replace `b₀` by
    -- `loopConcat γ γ₃ 0`; this needs `γ₃` to be a variable rather than a local definition.
    clear_value γ₃
    subst hc₀
    exact loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc hΦ hU
      (boundsSmoothDisc_of_homotopic_refl hc (loopConcat_periodic _ _) _ hq hh') a
  exact add_right_cancel ((key hγ₁ hγ₁p hp₁ h).trans
    (key hγ₂ hγ₂p hp₂ (Path.Homotopic.refl _)).symm)

end Base

end TauCeti.MapFiber.Atlas

/-! ### The transgression homomorphism on first homology -/

namespace Bundle.Trivialization

open TauCeti TauCeti.MapFiber TauCeti.MapFiber.Atlas
open FundamentalGroup (exists_contMDiff_periodic_rep)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [BoundarylessManifold IF F] [T2Space F]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {Φ : Trivialization F proj}
  {U : TopologicalSpace.Opens B}

/-- The loop transgression along the smooth representative chosen by
`FundamentalGroup.exists_contMDiff_periodic_rep` for the class of a loop `q` in `U` is that along
any smooth `1`-periodic curve in `U` that agrees with `q` on `[0, 1]`. -/
private theorem loopTransgression_choose_eq
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (hU : (U : Set B) ⊆ Φ.baseSet) {b₀ : U} {g : FundamentalGroup U b₀} {γ : ℝ → U}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {q : Path b₀ b₀}
    (hq : ∀ t : unitInterval, q t = γ t)
    (hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = g) :
    (isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU
        (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec.1
        (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec.2.1).loopTransgression =
      (isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU hγ
        hγp).loopTransgression := by
  obtain ⟨hγ', hγp', q', hq', hg'⟩ := (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec
  exact loopTransgression_trivialization_eq_of_homotopic hΦ hU hγ' hγ hγp' hγp hq' hq
    (Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (hg'.trans hg.symm))) _ _

variable (Φ) in
/-- For a symplectic trivialization `Φ` over its base set, an open set `U` contained in the base
set and a class `a ∈ H²_dR(M)`, the homomorphism on the fundamental group of `U` at `b₀` that sends
the class of a loop agreeing on `[0, 1]` with a smooth `1`-periodic curve `γ` in `U` to the loop
transgression of `a` along the symplectic trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)`
(`transgressionLoopHom_apply`). -/
noncomputable def transgressionLoopHom
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (hU : (U : Set B) ⊆ Φ.baseSet) (a : deRhamCohomology IM M 2) (b₀ : U) :
    FundamentalGroup U b₀ →* Multiplicative (deRhamCohomology IF F 1) :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd
    ((isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU
        (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec.1
        (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec.2.1).loopTransgression a))
    fun g h ↦ by
    obtain ⟨γ₁, hγ₁, hγ₁p, q₁, hq₁, rfl⟩ := exists_contMDiff_periodic_rep (J := IB) ⊤ g
    obtain ⟨γ₂, hγ₂, hγ₂p, q₂, hq₂, rfl⟩ := exists_contMDiff_periodic_rep (J := IB) ⊤ h
    have h₁ : γ₁ 0 = b₀ := by simpa using (hq₁ 0).symm
    have h₂ : γ₂ 0 = b₀ := by simpa using (hq₂ 0).symm
    have hc := hγ₂.loopConcat hγ₁ (by rw [hγ₂p.eq, h₁, h₂]) (by rw [hγ₁p.eq, h₁, h₂])
    -- The product is the class of `q₂.trans q₁`, hence of `q₂.collaredTrans q₁`.
    have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q₁) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q₂) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q₂.collaredTrans q₁)) := by
      simp [FundamentalGroup.mul_def]
    rw [hmul, loopTransgression_choose_eq hΦ hU hc (loopConcat_periodic _ _)
        (fun t ↦ (loopConcat_apply_eq_collaredTrans hq₂ hq₁ t).symm) rfl,
      loopTransgression_choose_eq hΦ hU hγ₁ hγ₁p hq₁ rfl,
      loopTransgression_choose_eq hΦ hU hγ₂ hγ₂p hq₂ rfl,
      IsSymplecticTrivializationAlong.loopTransgression_loopConcat_subtypeVal, LinearMap.add_apply,
      ofAdd_add, mul_comm]

/-- On the class of a loop `q` at `b₀` in `U` that agrees on `[0, 1]` with a smooth `1`-periodic
curve `γ` in `U`, the homomorphism `transgressionLoopHom` is the loop transgression of `a` along
the symplectic trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)`. -/
theorem transgressionLoopHom_apply
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (hU : (U : Set B) ⊆ Φ.baseSet) (a : deRhamCohomology IM M 2) {b₀ : U} {γ : ℝ → U}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {q : Path b₀ b₀}
    (hq : ∀ t : unitInterval, q t = γ t) :
    Φ.transgressionLoopHom hΦ hU a b₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      Multiplicative.ofAdd
        ((isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU hγ
          hγp).loopTransgression a) := by
  rw [transgressionLoopHom, MonoidHom.mk'_apply, loopTransgression_choose_eq hΦ hU hγ hγp hq rfl]

variable [PathConnectedSpace U]

variable (Φ) in
/-- **The transgression homomorphism of a symplectic trivialization over an open set.** For a
symplectic trivialization `Φ` over its base set, a path-connected open set `U` contained in the
base set, a class `a ∈ H²_dR(M)` and a point `b₀ ∈ U`, the homomorphism
`H₁(U; ℤ) → H¹_dR(F)` that `HurewiczOne.homologyLift` makes of `transgressionLoopHom`: on the
class of a loop at `b₀` that agrees on `[0, 1]` with a smooth `1`-periodic curve `γ` in `U`, it is
the loop transgression of `a` along the symplectic trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)`
(`transgressionHom_loopClass`). -/
noncomputable def transgressionHom
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (hU : (U : Set B) ⊆ Φ.baseSet) (a : deRhamCohomology IM M 2) (b₀ : U) :
    ((singularChains ℤ).obj (TopCat.of U)).homology 1 →+ deRhamCohomology IF F 1 :=
  HurewiczOne.homologyLift b₀ (Φ.transgressionLoopHom hΦ hU a b₀)

theorem transgressionHom_def
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (hU : (U : Set B) ⊆ Φ.baseSet) (a : deRhamCohomology IM M 2) (b₀ : U) :
    Φ.transgressionHom hΦ hU a b₀ =
      HurewiczOne.homologyLift b₀ (Φ.transgressionLoopHom hΦ hU a b₀) :=
  (rfl)

/-- On the class in `H₁(U; ℤ)` of a loop `q` at `b₀` that agrees on `[0, 1]` with a smooth
`1`-periodic curve `γ` in `U`, the transgression homomorphism is the loop transgression of `a`
along the symplectic trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)`. -/
theorem transgressionHom_loopClass
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (hU : (U : Set B) ⊆ Φ.baseSet) (a : deRhamCohomology IM M 2) {b₀ : U} {γ : ℝ → U}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {q : Path b₀ b₀}
    (hq : ∀ t : unitInterval, q t = γ t) :
    Φ.transgressionHom hΦ hU a b₀
        (HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of U) (HurewiczOne.loopClass ℤ q)) =
      (isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU hγ
        hγp).loopTransgression a := by
  rw [transgressionHom_def, HurewiczOne.homologyLift_H₁AddEquivHomology_loopClass,
    transgressionLoopHom_apply hΦ hU a hγ hγp hq, toAdd_ofAdd]

end Bundle.Trivialization

end
