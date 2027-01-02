/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.TameHermitian
public import SymplecticGeometry.LinearAlgebra.Symplectic.TameUnitaryNormalization
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import SymplecticGeometry.LinearAlgebra.Complex.LinearIndependent
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Unitary normalization of a complex frame on the tangent space of a tame structure

Let `ω` be a smooth two-form on `M` that tames a smooth almost complex structure `J`, and let `F`
be a complex inner product space with an orthonormal basis `e` indexed by a finite linearly
ordered type. For a point `x` and a real-linear map `Φ₀ : F → E`, read as a map into `T_x M`,
this file defines the unitary normalization `Φ` of `Φ₀` at `x`: the complex Gram–Schmidt
process, for the Hermitian product `TauCeti.SmoothTwoForm.Tames.hermitianCoreAt` on `T_x M`,
applied to the vectors `Φ₀ (e k)` and extended complex linearly for `J_x`. It is the linear
construction `TauCeti.SymplecticForm.Tames.unitaryNormalization` for the tame pair `(ω_x, J_x)`.

When `Φ₀` is bijective and `Φ₀ (i • v) = J_x (Φ₀ v)`, the map `Φ` is again bijective with
`Φ (i • v) = J_x (Φ v)`, and it carries the inner product of `F` to the Hermitian product at `x`.
The Gram–Schmidt outputs at `x` are given by a recursion that involves only the Hermitian
product at `x` and the complex structure of `J_x`
(`TauCeti.SmoothTwoForm.Tames.gramSchmidtAt_eq_sub_sum`,
`TauCeti.SmoothTwoForm.Tames.gramSchmidtNormedAt_eq_smul`), with positive squared norms
(`TauCeti.SmoothTwoForm.Tames.re_hermitianCoreAt_inner_gramSchmidtAt_self_pos`).

For a family of tame structures `J p`, maps `q : N → P`, `b : N → M` and a family `Φ₀ y`, the
normalizations `Φ y` of `Φ₀ y` for `J (q y)` at `b y` are as regular, on each vector, as the
fields `y ↦ Φ₀ y v` and the endomorphisms `J (q y)` at `b y`, provided that `Φ₀ y₀` is
injective and complex linear for `J (q y₀)`. The tangent bundle with a varying structure is not
one Hermitian bundle, so this is proved by induction on the index from the recursion above, with
the two regularity results of `TameHermitian.lean` in this folder for the Hermitian products
and the complex multiples, and without the normed structures that the Hermitian product puts on
`T_x M`. The proof of `TauCeti.SmoothTwoForm.contMDiffWithinAt_gramSchmidtAt` is adapted from
that of the library's `ContMDiffWithinAt.gramSchmidt_bundle_complex`
(`SymplecticGeometry/Geometry/Manifold/VectorBundle/Hermitian/Frame.lean`), itself adapted from
Tau Ceti's `ContMDiffWithinAt.gramSchmidt_bundle`, and the step to the normalized outputs
follows `ContMDiffWithinAt.gramSchmidtNormed_bundle_complex`, with the norm written as the
square root of the real part of the Hermitian product.

## Main definitions and results

* `TauCeti.SmoothTwoForm.Tames.gramSchmidtAt`, `TauCeti.SmoothTwoForm.Tames.gramSchmidtNormedAt`:
  the complex Gram–Schmidt process on `T_x M` for the Hermitian product at `x`.
* `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt`: the unitary normalization of `Φ₀` at
  `x`, with `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_apply` and
  `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_apply_basis`.
* `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_smul`,
  `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_I_smul`,
  `TauCeti.SmoothTwoForm.Tames.bijective_unitaryNormalizationAt` and
  `TauCeti.SmoothTwoForm.Tames.hermitianCoreAt_inner_unitaryNormalizationAt`: it is complex linear
  for `J_x`, is bijective, and carries the inner product of `F` to the Hermitian product.
* `TauCeti.SmoothTwoForm.Tames.isInvertible_unitaryNormalizationAt`: it is invertible when `Φ₀`
  is.
* `TauCeti.SmoothTwoForm.Tames.eval₂_unitaryNormalizationAt_of_invariant`: where `J_x` preserves
  `ω_x`, it carries `Im ⟪·, ·⟫` on `F` to `ω_x`.
* `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_congr`: it depends only on `ω`, `J`, `x`
  and `Φ₀`, not on the proof of tameness.
* `TauCeti.SmoothAlmostComplexStructure.linearIndependent_comp_of_map_I_smul`: an injective
  `Φ₀` with `Φ₀ (i • v) = J_x (Φ₀ v)` carries a family of `F` that is linearly independent over
  `ℂ` to one of `T_x M` that is linearly independent for `J_x`, as the positivity of the squared
  norms needs.
* `TauCeti.SmoothTwoForm.contMDiffWithinAt_gramSchmidtAt`,
  `TauCeti.SmoothTwoForm.contMDiffWithinAt_gramSchmidtNormedAt`: for a family of tame structures,
  the Gram–Schmidt outputs of tangent fields along a map are as regular as the fields and the
  structures, where the fields are linearly independent.
* `TauCeti.SmoothTwoForm.contMDiffWithinAt_unitaryNormalizationAt`,
  `TauCeti.SmoothTwoForm.contMDiffOn_unitaryNormalizationAt`: the same for the unitary
  normalization of a family `Φ₀ y`, within a set at a point and on a set.
* `TauCeti.SmoothTwoForm.Tames.contMDiffOn_unitaryNormalizationAt`: the case of a single
  structure, on a set.
* `TauCeti.SmoothTwoForm.isSymplecticFrame_unitaryNormalizationAt`: where the structures
  preserve `ω`, the unitary normalizations of a family of invertible complex-linear maps
  form a symplectic frame for `Im ⟪·, ·⟫`, once they are jointly continuous into the tangent bundle.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5, (2.5.23): the metric `(ω(v, J w) + ω(w, J v)) / 2` of a tame pair.
-/

public section

open Finset

namespace TauCeti.SmoothTwoForm.Tames

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The complex Gram–Schmidt process, without normalization, on the tangent space `T_x M` of a
tame pair `(ω, J)`, for the Hermitian product `Tames.hermitianCoreAt` and the complex structure
of `J_x`. -/
noncomputable def gramSchmidtAt (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) :
    ι → TangentSpace I x :=
  (h.isNondegenerate.tames_iff.1 h x).gramSchmidt f

/-- `Tames.gramSchmidtAt` is the Gram–Schmidt process of the tame linear pair at the point. -/
lemma gramSchmidtAt_def (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) :
    h.gramSchmidtAt x f = (h.isNondegenerate.tames_iff.1 h x).gramSchmidt f :=
  (rfl)

/-- The normalized complex Gram–Schmidt process on the tangent space `T_x M` of a tame pair
`(ω, J)`, for the Hermitian product `Tames.hermitianCoreAt` and the complex structure of
`J_x`. -/
noncomputable def gramSchmidtNormedAt (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) :
    ι → TangentSpace I x :=
  (h.isNondegenerate.tames_iff.1 h x).gramSchmidtNormed f

/-- `Tames.gramSchmidtNormedAt` is the normalized Gram–Schmidt process of the tame linear pair
at the point. -/
lemma gramSchmidtNormedAt_def (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) :
    h.gramSchmidtNormedAt x f = (h.isNondegenerate.tames_iff.1 h x).gramSchmidtNormed f :=
  (rfl)

/-- **The Gram–Schmidt recursion on `T_x M`**, with the Hermitian product `⟪·, ·⟫` at `x` and the
complex structure of `J_x` only: the `k`-th output `g k` is
`f k - ∑ i < k, (⟪g i, f k⟫ / Re ⟪g i, g i⟫) • g i`. -/
theorem gramSchmidtAt_eq_sub_sum (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) (k : ι) :
    letI := (J.almostComplexStructureAt x).complexModule
    h.gramSchmidtAt x f k = f k - ∑ i ∈ Iio k,
      (@inner ℂ _ (h.hermitianCoreAt x).toInner (h.gramSchmidtAt x f i) (f k) /
        ((@inner ℂ _ (h.hermitianCoreAt x).toInner (h.gramSchmidtAt x f i)
          (h.gramSchmidtAt x f i)).re : ℂ)) • h.gramSchmidtAt x f i := by
  rw [hermitianCoreAt_def, gramSchmidtAt_def]
  exact SymplecticForm.Tames.gramSchmidt_eq_sub_sum _ f k

/-- The normalized Gram–Schmidt outputs on `T_x M` are the outputs of `Tames.gramSchmidtAt`
divided by the square roots `√(Re ⟪g k, g k⟫)` of their squared norms for the Hermitian product
at `x`, a real scaling. -/
theorem gramSchmidtNormedAt_eq_smul (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) (k : ι) :
    letI := (J.almostComplexStructureAt x).complexModule
    h.gramSchmidtNormedAt x f k =
      (√(@inner ℂ _ (h.hermitianCoreAt x).toInner (h.gramSchmidtAt x f k)
        (h.gramSchmidtAt x f k)).re)⁻¹ • h.gramSchmidtAt x f k := by
  rw [hermitianCoreAt_def, gramSchmidtAt_def, gramSchmidtNormedAt_def]
  exact SymplecticForm.Tames.gramSchmidtNormed_eq_smul _ f k

/-- If the vectors `f k` of `T_x M` are linearly independent over `ℂ` for the complex structure
of `J_x`, the squared norms `Re ⟪g k, g k⟫` of the outputs of `Tames.gramSchmidtAt` for the
Hermitian product at `x` are positive. -/
theorem re_hermitianCoreAt_inner_gramSchmidtAt_self_pos (h : ω.Tames J) (x : M)
    {f : ι → TangentSpace I x}
    (hf : letI := (J.almostComplexStructureAt x).complexModule; LinearIndependent ℂ f) (k : ι) :
    letI := (J.almostComplexStructureAt x).complexModule
    0 < (@inner ℂ _ (h.hermitianCoreAt x).toInner (h.gramSchmidtAt x f k)
      (h.gramSchmidtAt x f k)).re := by
  rw [hermitianCoreAt_def, gramSchmidtAt_def]
  exact SymplecticForm.Tames.re_inner_gramSchmidt_self_pos _ hf k

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

/-- The **unitary normalization** at `x` of a real-linear map `Φ₀ : F → E`, read as a map into
`T_x M`, for a tame pair `(ω, J)` and an orthonormal basis `e` of `F`: the map
`v ↦ ∑ k, ⟪e k, v⟫ • u k`, where `u` is the normalized Gram–Schmidt process
`Tames.gramSchmidtNormedAt` applied to the vectors `Φ₀ (e k)` and `•` is the complex structure of
`J_x`. -/
noncomputable def unitaryNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) : F →L[ℝ] E :=
  haveI := Module.Finite.of_basis e.toBasis
  LinearMap.toContinuousLinearMap
    ((h.isNondegenerate.tames_iff.1 h x).unitaryNormalization e Φ₀.toLinearMap)

/-- The unitary normalization at `x` is the linear unitary normalization of the tame linear pair
at `x`. -/
lemma unitaryNormalizationAt_apply_eq (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (v : F) :
    h.unitaryNormalizationAt e x Φ₀ v =
      (h.isNondegenerate.tames_iff.1 h x).unitaryNormalization e Φ₀.toLinearMap v :=
  (rfl)

/-- The unitary normalization at `x` is `v ↦ ∑ k, ⟪e k, v⟫ • u k`, with `u k` the normalized
Gram–Schmidt outputs on `T_x M` and `•` the complex structure of `J_x`. -/
theorem unitaryNormalizationAt_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (v : F) :
    letI := (J.almostComplexStructureAt x).complexModule
    (h.unitaryNormalizationAt e x Φ₀ v : TangentSpace I x) =
      ∑ k, inner ℂ (e k) v • h.gramSchmidtNormedAt x (fun i ↦ Φ₀ (e i)) k := by
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`),
  -- which `rw` cannot use here since `TangentSpace I x` is `E` only by unfolding.
  exact SymplecticForm.Tames.unitaryNormalization_apply _ e _ v

/-- The unitary normalization at `x` sends the `k`-th vector of the basis `e` to the `k`-th
normalized Gram–Schmidt output on `T_x M` of the vectors `Φ₀ (e i)`. -/
@[simp]
theorem unitaryNormalizationAt_apply_basis (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (k : ι) :
    h.unitaryNormalizationAt e x Φ₀ (e k) = h.gramSchmidtNormedAt x (fun i ↦ Φ₀ (e i)) k := by
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`),
  -- which `rw` cannot use here since `TangentSpace I x` is `E` only by unfolding.
  exact SymplecticForm.Tames.unitaryNormalization_apply_basis _ e _ k

/-- The unitary normalization at `x` is complex linear for the complex structure of `J_x`. -/
theorem unitaryNormalizationAt_smul (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (z : ℂ) (v : F) :
    letI := (J.almostComplexStructureAt x).complexModule
    -- `HSMul` is given its types, since `z • _` would look for a complex action on `E`.
    (h.unitaryNormalizationAt e x Φ₀ (z • v) : TangentSpace I x) =
      @HSMul.hSMul ℂ (TangentSpace I x) _ _ z (h.unitaryNormalizationAt e x Φ₀ v) := by
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`),
  -- which `rw` cannot use here since `TangentSpace I x` is `E` only by unfolding.
  exact SymplecticForm.Tames.unitaryNormalization_smul _ e _ z v

/-- The unitary normalization at `x` intertwines multiplication by `i` on `F` with `J_x`. -/
theorem unitaryNormalizationAt_I_smul (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (v : F) :
    h.unitaryNormalizationAt e x Φ₀ (Complex.I • v) = J x (h.unitaryNormalizationAt e x Φ₀ v) := by
  have := SymplecticForm.Tames.unitaryNormalization_I_smul (h.isNondegenerate.tames_iff.1 h x) e
    Φ₀.toLinearMap v
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at this
  rw [unitaryNormalizationAt_apply_eq, unitaryNormalizationAt_apply_eq]
  exact this

/-- If `Φ₀` is bijective and `Φ₀ (i • v) = J_x (Φ₀ v)`, the unitary normalization at `x` is
bijective. -/
theorem bijective_unitaryNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) {x : M}
    {Φ₀ : F →L[ℝ] E} (hbij : Function.Bijective Φ₀)
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J x (Φ₀ v)) :
    Function.Bijective (h.unitaryNormalizationAt e x Φ₀) := by
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`).
  exact SymplecticForm.Tames.bijective_unitaryNormalization _ e hbij (fun v ↦
    (hΦ₀ v).trans (J.almostComplexStructureAt_apply x (Φ₀ v)).symm)

/-- If `Φ₀` is invertible and `Φ₀ (i • v) = J_x (Φ₀ v)`, the unitary normalization at `x` is
invertible. -/
theorem isInvertible_unitaryNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) {x : M}
    {Φ₀ : F →L[ℝ] E} (hinv : Φ₀.IsInvertible) (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J x (Φ₀ v)) :
    (h.unitaryNormalizationAt e x Φ₀).IsInvertible := by
  have := Module.Finite.of_basis e.toBasis
  -- `E` is finite-dimensional, hence complete, as it is isomorphic to `F`.
  have : FiniteDimensional ℝ E := Module.Finite.equiv hinv.toContinuousLinearEquiv.toLinearEquiv
  exact ContinuousLinearMap.isInvertible_iff_bijective.2
    (h.bijective_unitaryNormalizationAt e hinv.bijective hΦ₀)

/-- If `Φ₀` is injective and `Φ₀ (i • v) = J_x (Φ₀ v)`, the unitary normalization at `x` carries
the inner product of `F` to the Hermitian product `Tames.hermitianCoreAt` at `x`. -/
theorem hermitianCoreAt_inner_unitaryNormalizationAt (h : ω.Tames J)
    (e : OrthonormalBasis ι ℂ F) {x : M} {Φ₀ : F →L[ℝ] E} (hinj : Function.Injective Φ₀)
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J x (Φ₀ v)) (u v : F) :
    letI := (J.almostComplexStructureAt x).complexModule
    @inner ℂ (TangentSpace I x) (h.hermitianCoreAt x).toInner (h.unitaryNormalizationAt e x Φ₀ u)
      (h.unitaryNormalizationAt e x Φ₀ v) = inner ℂ u v := by
  rw [hermitianCoreAt_def]
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`).
  exact SymplecticForm.Tames.inner_unitaryNormalization _ e hinj (fun v ↦
    (hΦ₀ v).trans (J.almostComplexStructureAt_apply x (Φ₀ v)).symm) u v

/-- Where `J_x` preserves `ω_x`, if `Φ₀` is injective and `Φ₀ (i • v) = J_x (Φ₀ v)`, the unitary
normalization at `x` carries the symplectic form `Im ⟪·, ·⟫` of `F` to `ω_x`. -/
theorem eval₂_unitaryNormalizationAt_of_invariant (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    {x : M} {Φ₀ : F →L[ℝ] E} (hinj : Function.Injective Φ₀)
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J x (Φ₀ v))
    (hinv : ∀ v w : TangentSpace I x, ω.eval₂ x (J x v) (J x w) = ω.eval₂ x v w) (v w : F) :
    ω.eval₂ x (h.unitaryNormalizationAt e x Φ₀ v) (h.unitaryNormalizationAt e x Φ₀ w) =
      imInnerSymplecticForm F v w := by
  rw [imInnerSymplecticForm_apply, ← h.hermitianCoreAt_inner_unitaryNormalizationAt e hinj hΦ₀ v w]
  exact (h.im_hermitianCoreAt_inner_of_invariant hinv _ _).symm

/-- **The unitary normalization depends only on the form, the structure, the point and `Φ₀`**:
for equal two-forms, equal almost complex structures (equal as structures on all of `M`), equal
points and equal maps it is the same map, whichever proofs of tameness are given. So a family of
structures with `J (t + 1) = J t`, say, and a family `Φ₀` with the same period have a periodic
unitary normalization. -/
theorem unitaryNormalizationAt_congr {ω' : SmoothTwoForm I M}
    {J' : SmoothAlmostComplexStructure I M} (hω : ω = ω') (hJ : J = J') (h : ω.Tames J)
    (h' : ω'.Tames J') (e : OrthonormalBasis ι ℂ F)
    {x x' : M} (hx : x = x') {Φ₀ Φ₀' : F →L[ℝ] E} (hΦ : Φ₀ = Φ₀') :
    h.unitaryNormalizationAt e x Φ₀ = h'.unitaryNormalizationAt e x' Φ₀' := by
  subst hω hJ hx hΦ
  rfl

end TauCeti.SmoothTwoForm.Tames

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {J : SmoothAlmostComplexStructure I M} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- If a real-linear map `Φ₀ : F → E`, read as a map into `T_x M`, is injective and satisfies
`Φ₀ (i • v) = J_x (Φ₀ v)`, it carries a family of `F` that is linearly independent over `ℂ` to a
family of `T_x M` that is linearly independent over `ℂ` for the complex structure of `J_x`. -/
theorem linearIndependent_comp_of_map_I_smul {ι : Type*} {b : ι → F}
    (hb : LinearIndependent ℂ b) {x : M} {Φ₀ : F →L[ℝ] E} (hinj : Function.Injective Φ₀)
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J x (Φ₀ v)) :
    letI := (J.almostComplexStructureAt x).complexModule
    LinearIndependent (M := TangentSpace I x) ℂ (fun k ↦ Φ₀ (b k)) := by
  let := (J.almostComplexStructureAt x).complexModule
  have := (J.almostComplexStructureAt x).complexModule_isScalarTower
  -- The `show` gives `Φ₀` the module structures of `T_x M`, which carry the complex structure of
  -- `J_x`, in place of those of `E`.
  refine LinearMap.linearIndependent_comp_of_map_I_smul
    (u := show F →ₗ[ℝ] TangentSpace I x from Φ₀.toLinearMap) hinj (fun v ↦ ?_) hb
  rw [(J.almostComplexStructureAt x).complexModule_I_smul, J.almostComplexStructureAt_apply]
  exact hΦ₀ v

end TauCeti.SmoothAlmostComplexStructure

open Bundle
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {ω : SmoothTwoForm I M} {P : Type*} {J : P → SmoothAlmostComplexStructure I M} {q : N → P}
  {b : N → M} {s : Set N} {y₀ : N} {n : WithTop ℕ∞} [ENat.LEInfty n]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- **Regularity of the Gram–Schmidt process for a family of tame structures.** Let `J p` be
smooth almost complex structures, depending on a parameter `p`, each tamed by `ω`, and let `f i`
be tangent fields along a map `y ↦ (q y, b y)`. If the fields `f i` and the endomorphisms
`J (q y)` at `b y` are `C^n` within `s` at `y₀`, and the vectors `f i y₀` are linearly
independent over `ℂ` for the complex structure of `J (q y₀)` at `b y₀`, then each output
`Tames.gramSchmidtAt` of the fields, for `J (q y)` at `b y`, is `C^n` within `s` at `y₀`. -/
theorem contMDiffWithinAt_gramSchmidtAt (hτ : ∀ p, ω.Tames (J p))
    {f : ι → ∀ y : N, TangentSpace I (b y)}
    (hJ : ContMDiffWithinAt I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b y) ((J (q y)).toEndomorphism (b y))) s y₀)
    (hf : ∀ i, ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (f i y)) s y₀)
    (hli : letI := ((J (q y₀)).almostComplexStructureAt (b y₀)).complexModule
      LinearIndependent ℂ (fun i ↦ f i y₀)) (j : ι) :
    ContMDiffWithinAt I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (b y) ((hτ (q y)).gramSchmidtAt (b y) (fun i ↦ f i y) j)) s y₀ := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hb : ContMDiffWithinAt I' I n b s y₀ :=
      (contMDiff_proj (TangentSpace I)).contMDiffAt.comp_contMDiffWithinAt y₀ (hf j)
    -- The coefficient of the `i`-th output in the recursion for the `j`-th one.
    have hc (i : ι) (hi : i < j) : ContMDiffWithinAt I' 𝓘(ℝ, ℂ) n (fun y ↦
        letI := ((J (q y)).almostComplexStructureAt (b y)).complexModule
        @inner ℂ _ ((hτ (q y)).hermitianCoreAt (b y)).toInner
            ((hτ (q y)).gramSchmidtAt (b y) (fun i ↦ f i y) i) (f j y) /
          ((@inner ℂ _ ((hτ (q y)).hermitianCoreAt (b y)).toInner
            ((hτ (q y)).gramSchmidtAt (b y) (fun i ↦ f i y) i)
            ((hτ (q y)).gramSchmidtAt (b y) (fun i ↦ f i y) i)).re : ℂ)) s y₀ := by
      have hd := (Complex.reCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt y₀
        (contMDiffWithinAt_hermitianCoreAt_inner hτ hJ (ih i hi) (ih i hi))).inv₀
        (Tames.re_hermitianCoreAt_inner_gramSchmidtAt_self_pos _ _ hli i).ne'
      refine (hd.smul (contMDiffWithinAt_hermitianCoreAt_inner hτ hJ (ih i hi) (hf j))).congr
        (fun y _ ↦ ?_) ?_ <;>
      simp only [Pi.smul_apply', Function.comp_apply, Complex.reCLM_apply, Complex.real_smul,
        Complex.ofReal_inv, div_eq_inv_mul]
    refine ((hf j).sub_sectionAlong (ContMDiffWithinAt.sum_sectionAlong (Iio j) _ hb
      fun i hi ↦ SmoothAlmostComplexStructure.contMDiffWithinAt_complexModule_smul
        (hc i (mem_Iio.1 hi)) hJ (ih i (mem_Iio.1 hi)))).congr (fun y _ ↦ ?_) ?_ <;>
    rw [Tames.gramSchmidtAt_eq_sub_sum]

/-- **Regularity of the normalized Gram–Schmidt process for a family of tame structures.** Under
the hypotheses of `TauCeti.SmoothTwoForm.contMDiffWithinAt_gramSchmidtAt`, each normalized output
`Tames.gramSchmidtNormedAt` of the fields, for `J (q y)` at `b y`, is `C^n` within `s` at
`y₀`. -/
theorem contMDiffWithinAt_gramSchmidtNormedAt (hτ : ∀ p, ω.Tames (J p))
    {f : ι → ∀ y : N, TangentSpace I (b y)}
    (hJ : ContMDiffWithinAt I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b y) ((J (q y)).toEndomorphism (b y))) s y₀)
    (hf : ∀ i, ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (f i y)) s y₀)
    (hli : letI := ((J (q y₀)).almostComplexStructureAt (b y₀)).complexModule
      LinearIndependent ℂ (fun i ↦ f i y₀)) (j : ι) :
    ContMDiffWithinAt I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (b y) ((hτ (q y)).gramSchmidtNormedAt (b y) (fun i ↦ f i y) j))
      s y₀ := by
  have hg := contMDiffWithinAt_gramSchmidtAt hτ hJ hf hli j
  have hpos := Tames.re_hermitianCoreAt_inner_gramSchmidtAt_self_pos (hτ (q y₀)) (b y₀) hli j
  have hre := Complex.reCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt y₀
    (contMDiffWithinAt_hermitianCoreAt_inner hτ hJ hg hg)
  have hsqrt := (hre.sqrt hpos.ne').inv₀ (Real.sqrt_pos.2 hpos).ne'
  refine (hsqrt.smul_totalSpace hg).congr (fun y _ ↦ ?_) ?_ <;>
  rw [Tames.gramSchmidtNormedAt_eq_smul] <;> simp only [Function.comp_apply, Complex.reCLM_apply]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

/-- **Regularity of the unitary normalization for a family of tame structures.** Let `J p` be
smooth almost complex structures, depending on a parameter `p`, each tamed by `ω`, and let
`Φ₀ y : F → E` be real-linear maps, read as maps into the tangent spaces at `b y`. If the fields
`y ↦ Φ₀ y v` and the endomorphisms `J (q y)` at `b y` are `C^n` within `s` at `y₀`, and at `y₀`
the map `Φ₀ y₀` is injective with `Φ₀ y₀ (i • v) = J (q y₀) (b y₀) (Φ₀ y₀ v)`, then for each `v`
the field `y ↦ Φ y v` is `C^n` within `s` at `y₀`, where `Φ y` is the unitary normalization
`Tames.unitaryNormalizationAt` of `Φ₀ y` for `J (q y)` at `b y`. -/
theorem contMDiffWithinAt_unitaryNormalizationAt (hτ : ∀ p, ω.Tames (J p))
    (e : OrthonormalBasis ι ℂ F) {Φ₀ : N → F →L[ℝ] E}
    (hJ : ContMDiffWithinAt I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b y) ((J (q y)).toEndomorphism (b y))) s y₀)
    (hΦ : ∀ v, ContMDiffWithinAt I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (b y) (Φ₀ y v)) s y₀)
    (hinj : Function.Injective (Φ₀ y₀))
    (hΦ₀ : ∀ v, Φ₀ y₀ (Complex.I • v) = J (q y₀) (b y₀) (Φ₀ y₀ v)) (v : F) :
    ContMDiffWithinAt I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (b y)
        ((hτ (q y)).unitaryNormalizationAt e (b y) (Φ₀ y) v))
      s y₀ := by
  have hli := SmoothAlmostComplexStructure.linearIndependent_comp_of_map_I_smul
    e.orthonormal.linearIndependent hinj hΦ₀
  have hb : ContMDiffWithinAt I' I n b s y₀ :=
    (contMDiff_proj (TangentSpace I)).contMDiffAt.comp_contMDiffWithinAt y₀ (hΦ v)
  refine (ContMDiffWithinAt.sum_sectionAlong univ _ hb fun k _ ↦
    SmoothAlmostComplexStructure.contMDiffWithinAt_complexModule_smul
      (contMDiffWithinAt_const (c := inner ℂ (e k) v)) hJ
      (contMDiffWithinAt_gramSchmidtNormedAt hτ hJ (f := fun i y ↦ Φ₀ y (e i))
        (fun i ↦ hΦ (e i)) hli k)).congr (fun y _ ↦ ?_) ?_ <;>
  rw [Tames.unitaryNormalizationAt_apply]

/-- **Regularity of the unitary normalization for a family of tame structures, on a set.** If
the fields `y ↦ Φ₀ y v` and the endomorphisms `J (q y)` at `b y` are `C^n` on `s`, and on `s`
each `Φ₀ y` is injective with `Φ₀ y (i • v) = J (q y) (b y) (Φ₀ y v)`, then for each `v` the
field `y ↦ Φ y v` of the unitary normalizations `Tames.unitaryNormalizationAt` is `C^n` on
`s`. -/
theorem contMDiffOn_unitaryNormalizationAt (hτ : ∀ p, ω.Tames (J p))
    (e : OrthonormalBasis ι ℂ F) {Φ₀ : N → F →L[ℝ] E}
    (hJ : ContMDiffOn I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b y) ((J (q y)).toEndomorphism (b y))) s)
    (hΦ : ∀ v, ContMDiffOn I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (b y) (Φ₀ y v)) s)
    (hinj : ∀ y ∈ s, Function.Injective (Φ₀ y))
    (hΦ₀ : ∀ y ∈ s, ∀ v, Φ₀ y (Complex.I • v) = J (q y) (b y) (Φ₀ y v)) (v : F) :
    ContMDiffOn I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (b y)
        ((hτ (q y)).unitaryNormalizationAt e (b y) (Φ₀ y) v)) s :=
  fun y hy ↦ contMDiffWithinAt_unitaryNormalizationAt hτ e (hJ y hy) (fun w ↦ hΦ w y hy)
    (hinj y hy) (hΦ₀ y hy) v

/-- **Regularity of the unitary normalization for one tame structure, on a set.** If the fields
`y ↦ Φ₀ y v`, read as tangent vectors at `b y`, are `C^n` on `s`, and on `s` each `Φ₀ y` is
injective with `Φ₀ y (i • v) = J (b y) (Φ₀ y v)`, then for each `v` the field `y ↦ Φ y v` of the
unitary normalizations `Tames.unitaryNormalizationAt` of `Φ₀ y` for `J` at `b y` is `C^n` on
`s`. This is `contMDiffOn_unitaryNormalizationAt` for a constant family of structures. -/
theorem Tames.contMDiffOn_unitaryNormalizationAt {J₀ : SmoothAlmostComplexStructure I M}
    (h : ω.Tames J₀) (e : OrthonormalBasis ι ℂ F) {Φ₀ : N → F →L[ℝ] E}
    (hΦ : ∀ v, ContMDiffOn I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (b y) (Φ₀ y v)) s)
    (hinj : ∀ y ∈ s, Function.Injective (Φ₀ y))
    (hΦ₀ : ∀ y ∈ s, ∀ v, Φ₀ y (Complex.I • v) = J₀ (b y) (Φ₀ y v)) (v : F) :
    ContMDiffOn I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (b y)
        (h.unitaryNormalizationAt e (b y) (Φ₀ y) v)) s :=
  SmoothTwoForm.contMDiffOn_unitaryNormalizationAt (J := fun _ : Unit ↦ J₀) (q := fun _ ↦ ())
    (fun _ ↦ h) e (((J₀.toEndomorphism.contMDiff).of_le ENat.LEInfty.out).comp_contMDiffOn
      ((contMDiff_proj (TangentSpace I)).comp_contMDiffOn (hΦ 0))) hΦ hinj hΦ₀ v

/-- **The unitary normalizations form a symplectic frame where the structures preserve `ω`.**
Let `J p` be smooth almost complex structures, each tamed by `ω`, and `Φ₀ y : F → E` invertible
real-linear maps, read as maps into the tangent spaces at `f y`, with
`Φ₀ y (i • v) = J (p y) (f y) (Φ₀ y v)`. If each `J (p y)` preserves `ω` and the unitary
normalizations `Φ y` (`Tames.unitaryNormalizationAt` of `Φ₀ y` for `J (p y)` at `f y`) are jointly
continuous into the tangent bundle, then the `Φ y` form a symplectic frame along `f` for the
symplectic form `Im ⟪·, ·⟫` of `F`. -/
theorem isSymplecticFrame_unitaryNormalizationAt (hτ : ∀ p, ω.Tames (J p))
    (e : OrthonormalBasis ι ℂ F) {Y : Type*} [TopologicalSpace Y] {p : Y → P} {f : Y → M}
    {Φ₀ : Y → F →L[ℝ] E} (hinv : ∀ y, (Φ₀ y).IsInvertible)
    (hΦ₀ : ∀ y v, Φ₀ y (Complex.I • v) = J (p y) (f y) (Φ₀ y v))
    (hJinv : ∀ y, ω.Invariant (J (p y)))
    (hcont : Continuous fun z : Y × F ↦
      (⟨f z.1, (hτ (p z.1)).unitaryNormalizationAt e (f z.1) (Φ₀ z.1) z.2⟩ : TangentBundle I M)) :
    IsSymplecticFrame ω (imInnerSymplecticForm F) f fun y ↦
      ((hτ (p y)).isInvertible_unitaryNormalizationAt e (hinv y) (hΦ₀ y)).toContinuousLinearEquiv
  := by
  refine ⟨hcont.congr fun z ↦ ?_, fun y v w ↦ ?_⟩
  · exact congrArg (TotalSpace.mk (E := TangentSpace I) (f z.1))
      (((hτ (p z.1)).isInvertible_unitaryNormalizationAt e (hinv z.1)
        (hΦ₀ z.1)).toContinuousLinearEquiv_apply z.2).symm
  · -- The values of the frame are those of the normalization
    -- (`IsInvertible.toContinuousLinearEquiv_apply`), which `rw` cannot use since the frame is
    -- read in `TangentSpace I _` and the normalization in `E`.
    exact (congrArg₂ (ω.eval₂ (f y))
      (ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply _ v)
      (ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply _ w)).trans
      ((hτ (p y)).eval₂_unitaryNormalizationAt_of_invariant e (hinv y).bijective.1 (hΦ₀ y)
        (invariant_iff.1 (hJinv y) _) v w)

end TauCeti.SmoothTwoForm

end
