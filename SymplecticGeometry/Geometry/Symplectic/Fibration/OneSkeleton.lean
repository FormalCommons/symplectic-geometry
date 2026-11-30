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
public import SymplecticGeometry.Geometry.Symplectic.Fibration.FluxHomomorphism
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import Mathlib.Tactic.TFAE
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Characterization
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import SymplecticGeometry.Geometry.Symplectic.Fibration.ClosedExtension
import SymplecticGeometry.Geometry.Manifold.DeRham.PeriodicLoop
import SymplecticGeometry.Geometry.Manifold.ContMDiff.BoundsSmoothDisc
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import SymplecticGeometry.Topology.Path
import SymplecticGeometry.Geometry.Symplectic.Fibration.SkeletonTrivialization

/-!
# Symplectic trivializations over an open set of the base

Let `proj : M → B` carry a smooth atlas `A` with model fibre `F`, and let `σ` be a two-form on
`F`. A *symplectic trivialization over an open set* `U ⊆ B` is a trivialization
`Φ : Bundle.Trivialization F proj` with base set `U` that is smooth with a smooth inverse and
whose coordinate changes with the charts of `A`, at each point of `U` and of their base sets,
preserve `σ`. The library has no separate name for this: it is
`Φ.IsContMDiffCoordChangeMem IM IB A (TauCeti.SmoothForm.diffeomorphStabilizer σ)`
(`Bundle.Trivialization.IsContMDiffCoordChangeMem`), with `U = Φ.baseSet`.

Nothing in this file constructs such a trivialization. Over a neighbourhood of the `1`-skeleton of
a triangulation, one exists by `TauCeti.MapFiber.Atlas.exists_trivialization_skeleton_one`
(`Fibration/SkeletonTrivialization.lean`), which the last theorem of the file uses.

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

For a closed form `τ` restricting to `σ`, this homomorphism sends a class of `H₁(U; ℤ)` into
`Γ_σ = TauCeti.fluxGroup σ` exactly when the flux homomorphism of the connection of `τ` vanishes
on its image in `H₁(B; ℤ)`. Given a triangulation `f : Realization K ≃ₜ B` with `U` containing
the image `B₁` of the `1`-skeleton, every class of `H₁(B; ℤ)` comes from `B₁`, so the condition
of statement 4 of `TauCeti.MapFiber.Atlas.isHamiltonianFibration_tfae` can be read on
`H₁(B₁; ℤ)` through `Φ`: this is the form of the characterization of Hamiltonian fibrations in
[McDuffSalamon2017], Theorem 6.5.3, with the trivialization over the `1`-skeleton read as one
over an open neighbourhood of it. The triangulation need not be smooth.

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
* `TauCeti.IsEhresmannConnection.transgressionHom_mem_fluxGroup_iff`: for a closed `τ`
  restricting to `σ`, the transgression homomorphism of `[τ]` sends a class of `H₁(U; ℤ)` into
  `Γ_σ` exactly when the flux homomorphism vanishes on its image in `H₁(B; ℤ)`.
* `TauCeti.MapFiber.Atlas.forall_loopTransgression_mem_fluxGroup_iff_transgressionHom_skeleton`:
  for `U` containing the image `B₁` of the `1`-skeleton of a triangulation, the condition on
  loop transgressions along loops with torsion class is equivalent to the transgression
  homomorphism sending into `Γ_σ` the image of every class of `H₁(B₁; ℤ)`
  whose image in `H₁(B; ℤ)` is torsion.
* `TauCeti.MapFiber.Atlas.isHamiltonianFibration_tfae_oneSkeleton`: the characterization of
  Hamiltonian fibrations with that form of the fourth statement, for the given `Φ` and for every
  such trivialization.
* `TauCeti.MapFiber.Atlas.isHamiltonianFibration_tfae_triangulation`: the same characterization
  for a triangulation alone, with the fourth statement for some and for every such `Φ`, `U` and
  base point; such `Φ` and `U` exist by `exists_trivialization_skeleton_one`.

## Implementation notes

The restriction of `Φ` to a loop is
`TauCeti.MapFiber.Atlas.isSymplecticTrivializationAlong_of_trivialization`, in
`Fibration/LoopTrivialization.lean`, next to its special case for a chart of the atlas,
`TauCeti.MapFiber.Atlas.HasStructureGroup.isSymplecticTrivializationAlong_trivAt`, which it
proves.
For a loop `γ : ℝ → U` in an open set `U` contained in the base set, the restriction of `Φ`
along `Subtype.val ∘ γ` is
`TauCeti.MapFiber.Atlas.isSymplecticTrivializationAlong_of_trivialization_subtypeVal`, in the same
file, which the statements about `U` use.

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

`loopTransgression_trivialization_eq_of_homotopic` and `Bundle.Trivialization.transgressionLoopHom`
apply `SymplecticGeometry.smoothLoop_eq_of_homotopic` and `SymplecticGeometry.smoothLoopHom`
(`Geometry/Manifold/ContMDiff/BoundsSmoothDisc.lean`) on the manifold `U`, to the loop
transgression along `Φ`, which is additive (`loopTransgression_loopConcat_subtypeVal`) and
vanishes on loops that bound a smooth disc in `U`
(`loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc`). The holonomy flux homomorphism
`TauCeti.IsEhresmannConnection.holonomyFluxLoopHom` (`Fibration/FluxHomomorphism.lean`) is built
the same way.

`transgressionHom_mem_fluxGroup_iff` writes a class of `H₁(U; ℤ)` as the Hurewicz class of a
smooth loop in `U` (`TauCeti.HurewiczOne.exists_contMDiff_periodic_loopClass_eq` on the manifold
`U`), and then applies
`TauCeti.IsEhresmannConnection.loopTransgression_mk_mem_fluxGroup_iff_mem_ker` to that loop.
`forall_loopTransgression_mem_fluxGroup_iff_transgressionHom_skeleton` takes a closed `τ` in the
class `a` (`TauCeti.MapFiber.Atlas.exists_isClosed_restricts_of_map_eq`); both sides then say
that the flux homomorphism of its connection vanishes on torsion, the left side by
`TauCeti.IsEhresmannConnection.forall_loopTransgression_mem_fluxGroup_iff_torsion_le_ker` and the
right side since `H₁(B₁; ℤ) → H₁(B; ℤ)` is surjective
(`AbstractSimplicialComplex.surjective_singularHomologyMap_image_range_realizationMap_skeleton`).
The transgression homomorphism is defined on a path-connected `U`. Over a path-connected base
this costs nothing: `B₁` is then path connected
(`AbstractSimplicialComplex.isPathConnected_image_range_realizationMap_skeleton`), so in any open
neighbourhood of `B₁` its path component is a path-connected open neighbourhood.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5, Theorem 6.5.3 and Remark 6.5.4.
* [F. Lalonde, D. McDuff, *Symplectic structures on fiber bundles*][LalondeMcDuff2003],
  with the erratum [LalondeMcDuff2005].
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
    rw [loopConcat_of_lt _ _ hp.1.1 hp.1.2]
  · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (mk_mem_prod ht (mem_univ v))]
      with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [loopConcat_of_le _ _ hp.1.1.le hp.1.2.le]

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

end Concat

section Disc

variable [IsManifold IM ∞ M] [FiniteDimensional ℝ EF] {F : Type} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [BoundarylessManifold IF F] [T2Space F]
  {A : Atlas F proj} {σ : SmoothTwoForm IF F} {Φ : Bundle.Trivialization F proj}

/-- **Loops bounding a disc in the base set have no loop transgression.** Let `Φ` be a symplectic
trivialization over its base set, and `γ` a loop in an open set `U` contained in the base set that
bounds a smooth disc in `U`. Then the loop transgression `H²_dR(M) → H¹_dR(F)` of the symplectic
trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)` along `γ`
(`isSymplecticTrivializationAlong_of_trivialization_subtypeVal`) vanishes. -/
theorem loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ Φ.baseSet) {γ : ℝ → U}
    (hγ : SymplecticGeometry.BoundsSmoothDisc IB γ) (a : deRhamCohomology IM M 2) :
    (isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU hγ.contMDiff
      hγ.periodic).loopTransgression a = 0 := by
  obtain ⟨τ, rfl⟩ := deRhamCohomology.mk_surjective IM 2 a
  refine deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero
    fun c hc _ x q hq ↦ ?_
  have hc₀ : c 0 = x := Path.apply_zero_eq_source_of_forall_apply_eq hq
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
    h₁.loopTransgression = h₂.loopTransgression :=
  smoothLoop_eq_of_homotopic
    (fun _ hγ hγp ↦
      (isSymplecticTrivializationAlong_of_trivialization_subtypeVal (A := A) hΦ hU hγ
        hγp).loopTransgression)
    (fun _ _ _ _ _ _ hc _ _ ↦
      IsSymplecticTrivializationAlong.loopTransgression_loopConcat_subtypeVal
        (isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU hc
          (loopConcat_periodic _ _)) _ _)
    (fun _ _ _ _ hΔ ↦ LinearMap.ext
      (loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc hΦ hU hΔ))
    hγ₁ hγ₂ hγ₁p hγ₂p hp₁ hp₂ h

end Base

end TauCeti.MapFiber.Atlas

/-! ### The transgression homomorphism on first homology -/

namespace Bundle.Trivialization

open TauCeti TauCeti.MapFiber TauCeti.MapFiber.Atlas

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
  smoothLoopHom
    (fun _ hγ hγp ↦
      (isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU hγ hγp).loopTransgression
        a)
    (fun _ _ _ _ _ _ hc _ _ ↦ by
      rw [IsSymplecticTrivializationAlong.loopTransgression_loopConcat_subtypeVal
        (isSymplecticTrivializationAlong_of_trivialization_subtypeVal hΦ hU hc
          (loopConcat_periodic _ _)), LinearMap.add_apply])
    (fun _ _ _ _ hΔ ↦ loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc hΦ hU hΔ a)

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
          hγp).loopTransgression a) :=
  smoothLoopHom_apply _ _ _ hγ hγp hq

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

/-! ### The transgression homomorphism and the flux homomorphism -/

namespace TauCeti.IsEhresmannConnection

open MapFiber MapFiber.Atlas

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [PathConnectedSpace B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : closedForms IF F 2}
  {τ : SmoothTwoForm IM M}
  {hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ)}
  {Φ : Bundle.Trivialization F proj} {U : TopologicalSpace.Opens B} [PathConnectedSpace U]

/-- **The transgression homomorphism lands in the flux group where the flux homomorphism
vanishes.** Let `A` be a smooth atlas of `proj : M → B`, over a path-connected base, whose
coordinate changes preserve a symplectic form `σ` on the compact model fibre `F`, and which has
symplectic trivializations along loops. Let `τ` be a closed two-form on `M` that restricts to `σ`
on the fibres, with connection `hD`, and `b₁ : B`. Let `Φ` be a symplectic trivialization over
its base set, and `U` a path-connected open set contained in the base set, with a point `b₀`.
Then the transgression homomorphism `H₁(U; ℤ) → H¹_dR(F)` of `[τ]` along `Φ` sends a class `w`
into `Γ_σ` exactly when the flux homomorphism `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of `hD` at `b₁`
vanishes on the image of `w` in `H₁(B; ℤ)`. -/
theorem transgressionHom_mem_fluxGroup_iff (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) (b₁ : B)
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ.val))
    (hU : (U : Set B) ⊆ Φ.baseSet) (b₀ : U)
    (w : ((singularChains ℤ).obj (TopCat.of U)).homology 1) :
    Φ.transgressionHom hΦ hU
        (deRhamCohomology.mk IM 2 ⟨τ, (SmoothForm.isClosed_iff_mem_closedForms τ).1 hτ⟩) b₀ w ∈
      fluxGroup σ ↔
    hD.holonomyFluxHom hA hG hσ hL hτ hr b₁
      (ContinuousMap.singularHomologyMap ℤ 1 ⟨Subtype.val, continuous_subtypeVal⟩ w) = 0 := by
  -- Every class of `H₁(U; ℤ)` is the Hurewicz class of a smooth loop in `U` at `b₀`.
  obtain ⟨γ, hγ, hγp, q, hq, rfl⟩ :=
    HurewiczOne.exists_contMDiff_periodic_loopClass_eq (J := IB) ⊤ b₀ w
  rw [ContinuousMap.singularHomologyMap_loopClass]
  obtain rfl : γ 0 = b₀ := Path.apply_zero_eq_source_of_forall_apply_eq hq
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB ∞ (Subtype.val ∘ γ) := contMDiff_subtypeVal.comp hγ
  rw [Bundle.Trivialization.transgressionHom_loopClass hΦ hU _ hγ hγp hq,
    loopTransgression_mk_mem_fluxGroup_iff_mem_ker hA hG hσ hL hτ hr b₁ hγ' (hγp.comp _)
      (q := q.map continuous_subtypeVal) (fun t ↦ by simp [hq]) _, AddMonoidHom.mem_ker]

end TauCeti.IsEhresmannConnection

/-! ### The characterization over the `1`-skeleton -/

namespace TauCeti.MapFiber.Atlas

open IsEhresmannConnection _root_.AbstractSimplicialComplex Set

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : closedForms IF F 2}
  {ι : Type*} {K : AbstractSimplicialComplex ι}
  {Φ : Bundle.Trivialization F proj} {U : TopologicalSpace.Opens B} [PathConnectedSpace U]

/-- **Statement 4 of the characterization over a neighbourhood of the `1`-skeleton.** Let `A` be
a smooth atlas of `proj : M → B`, over a path-connected σ-compact base, whose coordinate changes
preserve a symplectic form `σ` on the compact model fibre `F`, and which has symplectic
trivializations along loops. Let `f : Realization K ≃ₜ B` be a triangulation of `B`, with
`B₁ = f '' |K₁|` the image of the realization of the `1`-skeleton of `K`; `f` need not be smooth.
Let `Φ` be a symplectic trivialization over its base set, given here and not constructed, `U` a
path-connected open set with `B₁ ⊆ U ⊆ Φ.baseSet`, and `b₀ ∈ U`. Let `a ∈ H²_dR(M)` pull back to
`[σ]` along the inclusion of every fibre read in every chart of `A`. Then the following are
equivalent:
* for every smooth `1`-periodic loop `γ` that agrees on `[0, 1]` with a loop `q` whose class in
  `H₁(B; ℤ)` is torsion, and every symplectic trivialization `Ψ` along `γ`, the loop
  transgression of `a` lies in `Γ_σ`;
* for every class `z ∈ H₁(B₁; ℤ)` whose image in `H₁(B; ℤ)` is torsion, the transgression
  homomorphism `H₁(U; ℤ) → H¹_dR(F)` of `a` along `Φ` sends the image of `z` in `H₁(U; ℤ)` into
  `Γ_σ`. -/
theorem forall_loopTransgression_mem_fluxGroup_iff_transgressionHom_skeleton
    [PathConnectedSpace B] [SigmaCompactSpace B]
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (f : Realization K ≃ₜ B)
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ.val))
    (hU : (U : Set B) ⊆ Φ.baseSet) (hK : f '' range (realizationMap (K.skeleton_le 1)) ⊆ U)
    (b₀ : U) {a : deRhamCohomology IM M 2}
    (ha : ∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
      deRhamCohomology.map ((A.trivAt b).fiberInclusionMap hb')
          ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') 2 a =
        deRhamCohomology.mk IF 2 σ) :
    (∀ {γ : ℝ → B} (_ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (_ : Function.Periodic γ 1)
      {q : Path (γ 0) (γ 0)}, (∀ t : unitInterval, q t = γ t) →
      HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of B) (HurewiczOne.loopClass ℤ q) ∈
        AddCommGroup.torsion _ →
      ∀ {Ψ : ℝ × F → M} (hΨ : A.IsSymplecticTrivializationAlong IM σ.val γ Ψ),
        hΨ.loopTransgression a ∈ fluxGroup σ) ↔
      ∀ z : ((singularChains ℤ).obj
          (TopCat.of (f '' range (realizationMap (K.skeleton_le 1))))).homology 1,
        ContinuousMap.singularHomologyMap ℤ 1 ⟨Subtype.val, continuous_subtypeVal⟩ z ∈
            AddCommGroup.torsion _ →
          Φ.transgressionHom hΦ hU a b₀
              (ContinuousMap.singularHomologyMap ℤ 1 ⟨inclusion hK, continuous_inclusion hK⟩ z) ∈
            fluxGroup σ := by
  obtain ⟨τ, hτ, hr, rfl⟩ := A.exists_isClosed_restricts_of_map_eq hA hG
    ((SmoothForm.isClosed_iff_mem_closedForms _).2 σ.prop) ha
  have hD := hr.isEhresmannConnection hA hσ.isNondegenerate
  -- Both sides say that the flux homomorphism of the connection of `τ` vanishes on torsion: the
  -- left side by `forall_loopTransgression_mem_fluxGroup_iff_torsion_le_ker`, the right side
  -- since every class of `H₁(B; ℤ)` comes from `B₁`.
  rw [forall_loopTransgression_mem_fluxGroup_iff_torsion_le_ker (hD := hD) hA hG hσ hL hτ hr b₀]
  have hj (z) : ContinuousMap.singularHomologyMap ℤ 1 ⟨Subtype.val, continuous_subtypeVal⟩
      (ContinuousMap.singularHomologyMap ℤ 1 ⟨inclusion hK, continuous_inclusion hK⟩ z) =
      ContinuousMap.singularHomologyMap ℤ 1 ⟨Subtype.val, continuous_subtypeVal⟩ z :=
    (ContinuousMap.singularHomologyMap_comp _ _ z).symm
  refine ⟨fun h z hz ↦ (transgressionHom_mem_fluxGroup_iff (hD := hD) hA hG hσ hL hτ hr b₀ hΦ hU
      b₀ _).2 ((hj z).symm ▸ h hz), fun h x hx ↦ ?_⟩
  obtain ⟨z, rfl⟩ := surjective_singularHomologyMap_image_range_realizationMap_skeleton ℤ le_rfl f x
  have := (transgressionHom_mem_fluxGroup_iff (hD := hD) hA hG hσ hL hτ hr b₀ hΦ hU b₀ _).1
    (h z hx)
  rwa [hj] at this

/-- **The characterization of Hamiltonian fibrations, with a trivialization over the
`1`-skeleton.** Let `A` be a smooth atlas of `proj : M → B`, with compact connected total space,
whose coordinate changes preserve a symplectic form `σ` on the compact connected model fibre `F`,
and which has symplectic trivializations along loops. Let `f : Realization K ≃ₜ B` be a
triangulation of `B` (it need not be smooth), with `B₁` the image of the realization of the
`1`-skeleton of `K`, and let `Φ` be a symplectic trivialization over its base set, given here and
not constructed, with a path-connected open set `U` such that `B₁ ⊆ U ⊆ Φ.baseSet`, and
`b₀ ∈ U`. The following are equivalent:
1. `A` is a Hamiltonian fibration for `σ`;
2. the structure group reduces to the Hamiltonian group: some smooth atlas `A'` of `proj` has
   coordinate changes in `SmoothForm.hamiltonianGroup σ` and differs from `A` by
   diffeomorphisms in `SmoothForm.diffeomorphStabilizer σ`;
3. some closed two-form `τ` on `M` restricts to `σ` on the fibres, and the flux homomorphism
   `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` at `b₀` of the connection of `τ` lifts to a homomorphism
   `g : H₁(B; ℤ) → H¹_dR(F)`;
4. some class `a ∈ H²_dR(M)` pulls back to `[σ]` along the inclusion of every fibre read in
   every chart of `A`, and the transgression homomorphism `H₁(U; ℤ) → H¹_dR(F)` of `a` along `Φ`
   sends into `Γ_σ` the image of every class of `H₁(B₁; ℤ)` whose image in `H₁(B; ℤ)` is torsion;
5. some class `a` as in 4 has this property for every such `Φ`, `U` and `b₀`.

`isHamiltonianFibration_tfae_triangulation` gives the same list with no trivialization among its
hypotheses. -/
theorem isHamiltonianFibration_tfae_oneSkeleton [CompactSpace M] [ConnectedSpace M]
    [ConnectedSpace F] (hA : A.IsContMDiff ∞ IB IF IM)
    (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (f : Realization K ≃ₜ B)
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ.val))
    (hU : (U : Set B) ⊆ Φ.baseSet) (hK : f '' range (realizationMap (K.skeleton_le 1)) ⊆ U)
    (b₀ : U) :
    List.TFAE [
      A.IsHamiltonianFibration IM IB σ.val,
      ∃ A' : MapFiber.Atlas F proj, A'.IsContMDiff ∞ IB IF IM ∧
        A'.HasStructureGroup (SmoothForm.hamiltonianGroup σ.val) ∧
          A.CoordChangeMem A' (SmoothForm.diffeomorphStabilizer σ.val),
      -- The flux homomorphism is defined over a path-connected base, which `B` is, as the
      -- image of the connected `M`.
      haveI : ConnectedSpace B := A.connectedSpace_base
      haveI : PathConnectedSpace B := IB.pathConnectedSpace B
      ∃ (τ : SmoothTwoForm IM M) (hτ : τ.IsClosed) (hr : A.RestrictsTo σ.val τ)
        (g : ((singularChains ℤ).obj (TopCat.of B)).homology 1 →+ deRhamCohomology IF F 1),
        ∀ hD : IsEhresmannConnection IM IB ∞ proj
            (SmoothTwoForm.horizontalDistribution IB proj τ),
          (QuotientAddGroup.mk' (fluxGroup σ)).comp g =
            hD.holonomyFluxHom hA hS hσ hL hτ hr b₀,
      ∃ a : deRhamCohomology IM M 2,
        (∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
          deRhamCohomology.map ((A.trivAt b).fiberInclusionMap hb')
              ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') 2 a =
            deRhamCohomology.mk IF 2 σ) ∧
        ∀ z : ((singularChains ℤ).obj
            (TopCat.of (f '' range (realizationMap (K.skeleton_le 1))))).homology 1,
          ContinuousMap.singularHomologyMap ℤ 1 ⟨Subtype.val, continuous_subtypeVal⟩ z ∈
              AddCommGroup.torsion _ →
            Φ.transgressionHom hΦ hU a b₀
                (ContinuousMap.singularHomologyMap ℤ 1 ⟨inclusion hK, continuous_inclusion hK⟩
                  z) ∈
              fluxGroup σ,
      ∃ a : deRhamCohomology IM M 2,
        (∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
          deRhamCohomology.map ((A.trivAt b).fiberInclusionMap hb')
              ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') 2 a =
            deRhamCohomology.mk IF 2 σ) ∧
        ∀ (Φ' : Bundle.Trivialization F proj)
          (hΦ' : Φ'.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ.val))
          (U' : TopologicalSpace.Opens B) [PathConnectedSpace U'] (hU' : (U' : Set B) ⊆ Φ'.baseSet)
          (hK' : f '' range (realizationMap (K.skeleton_le 1)) ⊆ U') (b₀' : U')
          (z : ((singularChains ℤ).obj
            (TopCat.of (f '' range (realizationMap (K.skeleton_le 1))))).homology 1),
          ContinuousMap.singularHomologyMap ℤ 1 ⟨Subtype.val, continuous_subtypeVal⟩ z ∈
              AddCommGroup.torsion _ →
            Φ'.transgressionHom hΦ' hU' a b₀'
                (ContinuousMap.singularHomologyMap ℤ 1 ⟨inclusion hK', continuous_inclusion hK'⟩
                  z) ∈
              fluxGroup σ] := by
  have : CompactSpace B := A.compactSpace_base
  have : ConnectedSpace B := A.connectedSpace_base
  have : PathConnectedSpace B := IB.pathConnectedSpace B
  have h := isHamiltonianFibration_tfae hA hS hσ hL (b₀ : B)
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := (h.out 1 4).trans <| exists_congr fun _ ↦ and_congr_right fun ha ↦
    forall_loopTransgression_mem_fluxGroup_iff_transgressionHom_skeleton hA hS hσ hL f hΦ hU hK b₀
      ha
  tfae_have 1 → 5 := fun h₁ ↦ by
    obtain ⟨a, ha, ht⟩ := (h.out 1 4).1 h₁
    exact ⟨a, ha, fun _ hΦ' _ _ hU' hK' b₀' ↦
      (forall_loopTransgression_mem_fluxGroup_iff_transgressionHom_skeleton hA hS hσ hL f hΦ' hU'
        hK' b₀' ha).1 ht⟩
  tfae_have 5 → 4 := fun ⟨a, ha, ht⟩ ↦ ⟨a, ha, ht Φ hΦ U hU hK b₀⟩
  tfae_finish

/-- **The characterization of Hamiltonian fibrations over a triangulation.** Let `A` be a smooth
atlas of `proj : M → B`, with compact connected total space, whose coordinate changes preserve a
symplectic form `σ` on the compact connected model fibre `F`, and which has symplectic
trivializations along loops. Let `f : Realization K ≃ₜ B` be a triangulation of `B` (it need not
be smooth), with `B₁` the image of the realization of the `1`-skeleton of `K`, and let `b₀ : B`.
The following are equivalent:
1. `A` is a Hamiltonian fibration for `σ`;
2. the structure group reduces to the Hamiltonian group: some smooth atlas `A'` of `proj` has
   coordinate changes in `SmoothForm.hamiltonianGroup σ` and differs from `A` by
   diffeomorphisms in `SmoothForm.diffeomorphStabilizer σ`;
3. some closed two-form `τ` on `M` restricts to `σ` on the fibres, and the flux homomorphism
   `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` at `b₀` of the connection of `τ` lifts to a homomorphism
   `g : H₁(B; ℤ) → H¹_dR(F)`;
4. some class `a ∈ H²_dR(M)` pulls back to `[σ]` along the inclusion of every fibre read in
   every chart of `A`, and for some symplectic trivialization `Φ` over its base set, some
   path-connected open set `U` with `B₁ ⊆ U ⊆ Φ.baseSet` and some `b₀' ∈ U`, the transgression
   homomorphism `H₁(U; ℤ) → H¹_dR(F)` of `a` along `Φ` at `b₀'` sends into `Γ_σ` the image of
   every class of `H₁(B₁; ℤ)` whose image in `H₁(B; ℤ)` is torsion;
5. some class `a` as in 4 has this property for every such `Φ`, `U` and `b₀'`.

Such `Φ` and `U` exist (`exists_trivialization_skeleton_one`), so 5 is not vacuous.

Milestone: *Characterization of Hamiltonian fibrations*. -/
theorem isHamiltonianFibration_tfae_triangulation [CompactSpace M] [ConnectedSpace M]
    [ConnectedSpace F] (hA : A.IsContMDiff ∞ IB IF IM)
    (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (f : Realization K ≃ₜ B)
    (b₀ : B) :
    List.TFAE [
      A.IsHamiltonianFibration IM IB σ.val,
      ∃ A' : MapFiber.Atlas F proj, A'.IsContMDiff ∞ IB IF IM ∧
        A'.HasStructureGroup (SmoothForm.hamiltonianGroup σ.val) ∧
          A.CoordChangeMem A' (SmoothForm.diffeomorphStabilizer σ.val),
      -- The flux homomorphism is defined over a path-connected base, which `B` is, as the
      -- image of the connected `M`.
      haveI : ConnectedSpace B := A.connectedSpace_base
      haveI : PathConnectedSpace B := IB.pathConnectedSpace B
      ∃ (τ : SmoothTwoForm IM M) (hτ : τ.IsClosed) (hr : A.RestrictsTo σ.val τ)
        (g : ((singularChains ℤ).obj (TopCat.of B)).homology 1 →+ deRhamCohomology IF F 1),
        ∀ hD : IsEhresmannConnection IM IB ∞ proj
            (SmoothTwoForm.horizontalDistribution IB proj τ),
          (QuotientAddGroup.mk' (fluxGroup σ)).comp g =
            hD.holonomyFluxHom hA hS hσ hL hτ hr b₀,
      ∃ a : deRhamCohomology IM M 2,
        (∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
          deRhamCohomology.map ((A.trivAt b).fiberInclusionMap hb')
              ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') 2 a =
            deRhamCohomology.mk IF 2 σ) ∧
        ∃ (Φ' : Bundle.Trivialization F proj)
          (hΦ' : Φ'.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ.val))
          (U' : TopologicalSpace.Opens B) (_ : PathConnectedSpace U')
          (hU' : (U' : Set B) ⊆ Φ'.baseSet)
          (hK' : f '' range (realizationMap (K.skeleton_le 1)) ⊆ U') (b₀' : U'),
          ∀ z : ((singularChains ℤ).obj
              (TopCat.of (f '' range (realizationMap (K.skeleton_le 1))))).homology 1,
            ContinuousMap.singularHomologyMap ℤ 1 ⟨Subtype.val, continuous_subtypeVal⟩ z ∈
                AddCommGroup.torsion _ →
              Φ'.transgressionHom hΦ' hU' a b₀'
                  (ContinuousMap.singularHomologyMap ℤ 1
                    ⟨inclusion hK', continuous_inclusion hK'⟩ z) ∈
                fluxGroup σ,
      ∃ a : deRhamCohomology IM M 2,
        (∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
          deRhamCohomology.map ((A.trivAt b).fiberInclusionMap hb')
              ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') 2 a =
            deRhamCohomology.mk IF 2 σ) ∧
        ∀ (Φ' : Bundle.Trivialization F proj)
          (hΦ' : Φ'.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ.val))
          (U' : TopologicalSpace.Opens B) [PathConnectedSpace U'] (hU' : (U' : Set B) ⊆ Φ'.baseSet)
          (hK' : f '' range (realizationMap (K.skeleton_le 1)) ⊆ U') (b₀' : U')
          (z : ((singularChains ℤ).obj
            (TopCat.of (f '' range (realizationMap (K.skeleton_le 1))))).homology 1),
          ContinuousMap.singularHomologyMap ℤ 1 ⟨Subtype.val, continuous_subtypeVal⟩ z ∈
              AddCommGroup.torsion _ →
            Φ'.transgressionHom hΦ' hU' a b₀'
                (ContinuousMap.singularHomologyMap ℤ 1 ⟨inclusion hK', continuous_inclusion hK'⟩
                  z) ∈
              fluxGroup σ] := by
  have : CompactSpace B := A.compactSpace_base
  have : ConnectedSpace B := A.connectedSpace_base
  have : PathConnectedSpace B := IB.pathConnectedSpace B
  have h := isHamiltonianFibration_tfae hA hS hσ hL b₀
  -- A symplectic trivialization over a neighbourhood `U` of `B₁`, and a point of `B₁ ⊆ U`.
  obtain ⟨Φ, U, _, hU, hK, hΦ⟩ := exists_trivialization_skeleton_one hA hS hL f
  obtain ⟨x, hx⟩ := (isPathConnected_image_range_realizationMap_skeleton one_pos f).nonempty
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 → 5 :=
    ((isHamiltonianFibration_tfae_oneSkeleton hA hS hσ hL f hΦ hU hK ⟨x, hK hx⟩).out 1 5).1
  tfae_have 5 → 4 := fun ⟨a, ha, ht⟩ ↦
    ⟨a, ha, Φ, hΦ, U, ‹_›, hU, hK, ⟨x, hK hx⟩, ht Φ hΦ U hU hK _⟩
  tfae_have 4 → 1 := fun ⟨a, ha, Φ', hΦ', U', _, hU', hK', b₀', ht⟩ ↦ by
    have h' := (isHamiltonianFibration_tfae_oneSkeleton hA hS hσ hL f hΦ' hU' hK' b₀').out 1 4
    exact h'.2 ⟨a, ha, ht⟩
  tfae_finish

end TauCeti.MapFiber.Atlas

end
