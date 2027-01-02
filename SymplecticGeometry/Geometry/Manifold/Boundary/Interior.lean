/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
import SymplecticGeometry.Geometry.Manifold.Orientation.Diffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Boundary.Invariance
public import TauCeti.Geometry.Manifold.IntegralCurve.Interior
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Orientation.Interior
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.Orientation.OpenSubset
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# Maps into the charted interior, and its identification with the open interior

Let `M` be a manifold modelled on `I : ModelWithCorners 𝕜 E H`, a model which may have boundary
or corners, with `E` finite-dimensional. Tau Ceti makes the interior `I.interior M`, as a
subtype of `M`, a charted space over `E`, and a `C^n` manifold over `𝓘(𝕜, E)` when `M` is a
`C^n` manifold (`ModelWithCorners.instChartedSpaceInterior`,
`ModelWithCorners.instIsManifoldInterior`); its charts are the extended charts of `M` restricted
to the interior. This is the model the library uses for the interior of a manifold with boundary.

This file gives the maps into and out of that charted interior. A `C^n` map into `M` with values
in the interior is `C^n` into `I.interior M` (`ContMDiff.codRestrict_interior`), since read in
the chart of the interior it is the map followed by an extended chart of `M`. The open subset
`I.interiorOpens M` and the charted interior `I.interior M` have the same points, and the
identity between them is a `C^n` diffeomorphism at every `n`, with no smoothness of `M`
(`ModelWithCorners.interiorOpensDiffeomorph`): into `I.interior M` by the previous result, and
into `I.interiorOpens M` by Tau Ceti's `TauCeti.ContMDiff.subtypeVal_comp_iff` and
`ModelWithCorners.contMDiff_subtypeVal_interior`. An orientation `o` of `M` induces Tau Ceti's
orientation `o.interior` of `I.interior M` (`TauCeti.Manifold.Orientation.interior`); the last
section characterizes it and shows that every orientation of the interior arises so.

## Main definitions

* `ModelWithCorners.interiorOpensDiffeomorph I M n`: for `E` finite-dimensional, the identity of
  the interior of `M`, as a `C^n` diffeomorphism, at every regularity `n`, from
  the open subset `I.interiorOpens M` to Tau Ceti's charted interior `I.interior M`.

## Main results

* `ContMDiff.codRestrict_interior`: a `C^n` map with values in the interior of `M` is `C^n`
  into Tau Ceti's charted interior `I.interior M`.
* `ModelWithCorners.coe_interiorOpensDiffeomorph_apply`,
  `ModelWithCorners.coe_interiorOpensDiffeomorph_symm_apply`: the diffeomorphism
  `I.interiorOpens M ≃ I.interior M` and its inverse fix the underlying points of `M`.
* `ModelWithCorners.subtypeVal_comp_interiorOpensDiffeomorph`,
  `ModelWithCorners.subtypeVal_comp_interiorOpensDiffeomorph_symm`: the diffeomorphism, or its
  inverse, followed by one inclusion into `M` is the other inclusion.
* `ModelWithCorners.isLocalDiffeomorph_subtypeVal_interior'`: with no smoothness of `M`, the
  inclusion `I.interior M → M` is a `C^n` local diffeomorphism at every `n`.
* `ModelWithCorners.mfderiv_comp_subtypeVal_interior`: since the differential of the inclusion
  is the identity (Tau Ceti's `ModelWithCorners.mfderiv_subtypeVal_interior`), precomposing a map
  on `M` with it does not change its differential at a point of the interior.
* `Diffeomorph.restrictInterior`, `Diffeomorph.mfderiv_restrictInterior`: a diffeomorphism of
  manifolds with the same model restricts, by Tau Ceti's `Homeomorph.restrictInterior`, to a
  diffeomorphism of the charted interiors, with the same differential;
  `Diffeomorph.toHomeomorph_restrictInterior`, `Diffeomorph.restrictInterior_symm`,
  `Diffeomorph.coe_restrictInterior_symm_apply`, `Diffeomorph.restrictInterior_refl` and
  `Diffeomorph.restrictInterior_trans` relate it to the underlying homeomorphism, the inverse,
  the identity and composition. The definition, `Diffeomorph.coe_restrictInterior_apply` and
  the lemmas `_symm`, `_refl` and `_trans` adapt from the boundary to the interior Tau Ceti's
  `Diffeomorph.restrictBoundary`, `Diffeomorph.coe_restrictBoundary_apply`,
  `Diffeomorph.restrictBoundary_symm`, `Diffeomorph.restrictBoundary_refl` and
  `Diffeomorph.restrictBoundary_trans` (`TauCeti/Geometry/Manifold/Boundary/Diffeomorph.lean`);
  `Homeomorph.subtypeVal_comp_restrictInterior` and `Diffeomorph.subtypeVal_comp_restrictInterior`
  say that the restriction commutes with the inclusions.
* `ModelWithCorners.restrictInterior_mpullback`: the restriction to the interior (Tau Ceti's
  `ModelWithCorners.restrictInterior`) of the pull-back of a vector field along a map `f` is its
  pull-back along `f ∘ Subtype.val`, since the restriction is the pull-back along the inclusion
  (Tau Ceti's `ModelWithCorners.mpullback_subtypeVal_interior`) and pull-backs compose
  (`VectorField.mpullback_comp_apply_of_right`). `Diffeomorph.mpullback_restrictInterior`: for a
  diffeomorphism `Φ`, pulling back the restricted field along `Φ.restrictInterior` restricts the
  pull-back along `Φ`.
* `TauCeti.Manifold.Orientation.eq_interior_iff`: for an orientation `o` of `M`, Tau Ceti's
  `o.interior` is the only orientation of `I.interior M` from which the inclusion
  `I.interior M → M` preserves orientation into `o` at every point.
* `TauCeti.Manifold.Orientation.interior_neg`: the orientation that `-o` induces on the interior
  is `-o.interior`.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_interiorOpensDiffeomorph`,
  `TauCeti.Manifold.Orientation.isOrientationPreservingAt_interiorOpensDiffeomorph_symm`: the
  identification `I.interiorOpens M ≃ I.interior M` and its inverse preserve orientation, between
  the restriction of `o` to the open interior and `o.interior`.
* `TauCeti.Manifold.Orientation.exists_restrict_interiorOpens_eq`,
  `TauCeti.Manifold.Orientation.exists_interior_eq`: every orientation of the interior, as the
  open subset `I.interiorOpens M` or as Tau Ceti's charted interior, comes from an orientation of
  `M`. The interior is dense (Tau Ceti's `ModelWithCorners.dense_interior`) and locally
  preconnected near every point of `M`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218 (2013),
  Chapter 1, Proposition 1.17, and Chapter 15 (pulling back orientations along local
  diffeomorphisms).
-/

public section

noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace ModelWithCorners

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A `C^n` map `f : N → M`, with values in the interior of `M`, is `C^n` as a map into Tau
Ceti's charted interior `I.interior M`, modelled on `E`. No smoothness of `M` is needed. -/
theorem _root_.ContMDiff.codRestrict_interior {n : ℕ∞ω} {f : N → M}
    (hf : ContMDiff J I n f) (h : ∀ x, f x ∈ I.interior M) :
    ContMDiff J 𝓘(𝕜, E) n (Set.codRestrict f (I.interior M) h) := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(hf.continuous.codRestrict h).continuousAt, ?_⟩
  -- Read in the chart of the interior at `f x`, the map is the extended chart of `M` at `f x`
  -- composed with `f`.
  have he : extChartAt 𝓘(𝕜, E) (Set.codRestrict f (I.interior M) h x) ∘
      Set.codRestrict f (I.interior M) h = extChartAt I (f x) ∘ f := by
    ext y
    simp only [Function.comp_apply, extChartAt_interior_apply, Set.val_codRestrict_apply]
  rw [he]
  exact (contMDiffAt_iff_target.1 (hf x)).2

variable (I M) in
/-- For a charted space `M` over a finite-dimensional space `E`, with no smoothness, the identity
of the interior of `M`, as a `C^n` diffeomorphism from the open subset `I.interiorOpens M`,
modelled on `I`, to Tau Ceti's charted interior `I.interior M`, modelled on `E`, at every
regularity `n`. -/
def interiorOpensDiffeomorph (n : ℕ∞ω) :
    I.interiorOpens M ≃ₘ^n⟮I, 𝓘(𝕜, E)⟯ I.interior M where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ I.mem_interiorOpens_iff_mem_interior
  contMDiff_toFun := contMDiff_subtypeVal.codRestrict_interior _
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (I.interiorOpens M) _).1
    (contMDiff_subtypeVal_interior I)

variable {n : ℕ∞ω}

theorem coe_interiorOpensDiffeomorph :
    ⇑(interiorOpensDiffeomorph I M n) =
      fun x ↦ ⟨x, I.mem_interiorOpens_iff_mem_interior.1 x.property⟩ :=
  (rfl)

theorem coe_interiorOpensDiffeomorph_symm :
    ⇑(interiorOpensDiffeomorph I M n).symm =
      fun x ↦ ⟨x, I.mem_interiorOpens_iff_mem_interior.2 x.property⟩ :=
  (rfl)

/-- The diffeomorphism sends each interior point to the same point of `M`. -/
@[simp]
theorem coe_interiorOpensDiffeomorph_apply (x : I.interiorOpens M) :
    (interiorOpensDiffeomorph I M n x : M) = x := by
  rw [coe_interiorOpensDiffeomorph]

/-- The inverse diffeomorphism sends each interior point to the same point of `M`. -/
@[simp]
theorem coe_interiorOpensDiffeomorph_symm_apply (x : I.interior M) :
    ((interiorOpensDiffeomorph I M n).symm x : M) = x := by
  rw [coe_interiorOpensDiffeomorph_symm]

/-- The diffeomorphism followed by the inclusion of the charted interior is the inclusion of the
open interior. -/
theorem subtypeVal_comp_interiorOpensDiffeomorph :
    Subtype.val ∘ ⇑(interiorOpensDiffeomorph I M n) = Subtype.val := by
  ext; simp

/-- The inverse diffeomorphism followed by the inclusion of the open interior is the inclusion of
the charted interior. -/
theorem subtypeVal_comp_interiorOpensDiffeomorph_symm :
    Subtype.val ∘ ⇑(interiorOpensDiffeomorph I M n).symm = Subtype.val := by
  ext; simp

/-- For a charted space `M` over a finite-dimensional space `E`, with no smoothness, the inclusion
of Tau Ceti's charted interior `I.interior M`, modelled on `E`, into `M` is a `C^n` local
diffeomorphism, at every regularity `n`. Tau Ceti's
`ModelWithCorners.isLocalDiffeomorph_subtypeVal_interior` asks for `M` to be `C^n`. -/
theorem isLocalDiffeomorph_subtypeVal_interior' :
    IsLocalDiffeomorph 𝓘(𝕜, E) I n (Subtype.val : I.interior M → M) := by
  simpa only [← Function.comp_def, subtypeVal_comp_interiorOpensDiffeomorph_symm] using
    (interiorOpensDiffeomorph I M n).symm.isLocalDiffeomorph_subtypeVal_comp

/-- Precomposing a map `g : M → N`, differentiable at an interior point `x`, with the inclusion of
Tau Ceti's charted interior `I.interior M` does not change its differential at `x`. -/
theorem mfderiv_comp_subtypeVal_interior {g : M → N} (x : I.interior M)
    (hg : MDifferentiableAt I J g x) :
    mfderiv 𝓘(𝕜, E) J (g ∘ Subtype.val) x = mfderiv I J g x := by
  rw [mfderiv_comp x hg (hasMFDerivAt_subtypeVal_interior I x).mdifferentiableAt,
    mfderiv_subtypeVal_interior]
  -- The identity is that of `TangentSpace 𝓘(𝕜, E) x`, and the differential of `g` starts at
  -- `TangentSpace I x`: both are `E`, but `rw [comp_id]` does not see it.
  exact ContinuousLinearMap.comp_id _

end ModelWithCorners

namespace Homeomorph

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N]

/-- The restriction of a homeomorphism to the interiors commutes with the inclusions. -/
theorem subtypeVal_comp_restrictInterior (e : M ≃ₜ N) (I : ModelWithCorners 𝕜 E H) :
    Subtype.val ∘ e.restrictInterior I = e ∘ Subtype.val := by
  ext; simp

end Homeomorph

namespace Diffeomorph

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N]
  {n : ℕ∞ω}

/-- The restriction of a `C^n` diffeomorphism `Φ : M → N` to the interiors is a `C^n` local
diffeomorphism of the charted interiors. A step of `Diffeomorph.restrictInterior`. -/
private theorem isLocalDiffeomorph_toHomeomorph_restrictInterior (Φ : M ≃ₘ^n⟮I, I⟯ N) :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) n (Φ.toHomeomorph.restrictInterior I) := fun x ↦ by
  have hfe : IsLocalDiffeomorphAt 𝓘(𝕜, E) I n
      (Subtype.val ∘ Φ.toHomeomorph.restrictInterior I) x := by
    rw [Homeomorph.subtypeVal_comp_restrictInterior]
    exact (I.isLocalDiffeomorph_subtypeVal_interior' x).comp (hg := Φ.isLocalDiffeomorph x.val)
  exact hfe.of_comp_left (I.isLocalDiffeomorph_subtypeVal_interior' _)
    (Φ.toHomeomorph.restrictInterior I).continuous.continuousAt

/-- **The restriction of a diffeomorphism to the interiors.** A `C^n` diffeomorphism `M ≃ N` of
manifolds with the same model `I` restricts, by Tau Ceti's `Homeomorph.restrictInterior`, to a
`C^n` diffeomorphism of the charted interiors `I.interior M ≃ I.interior N`, modelled on `E`. -/
def restrictInterior (Φ : M ≃ₘ^n⟮I, I⟯ N) :
    I.interior M ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ I.interior N where
  toEquiv := (Φ.toHomeomorph.restrictInterior I).toEquiv
  contMDiff_toFun := (isLocalDiffeomorph_toHomeomorph_restrictInterior Φ).contMDiff
  contMDiff_invFun := by
    have h := (isLocalDiffeomorph_toHomeomorph_restrictInterior Φ.symm).contMDiff
    rwa [symm_toHomeomorph, Homeomorph.restrictInterior_symm] at h

/-- The restriction of a diffeomorphism to the interiors has the values of the diffeomorphism. -/
@[simp]
theorem coe_restrictInterior_apply (Φ : M ≃ₘ^n⟮I, I⟯ N) (x : I.interior M) :
    (Φ.restrictInterior x : N) = Φ x :=
  Φ.toHomeomorph.coe_restrictInterior_apply I x

/-- The homeomorphism underlying the restriction of a diffeomorphism to the interiors is the
restriction of its homeomorphism. -/
theorem toHomeomorph_restrictInterior (Φ : M ≃ₘ^n⟮I, I⟯ N) :
    Φ.restrictInterior.toHomeomorph = Φ.toHomeomorph.restrictInterior I :=
  (rfl)

/-- The restriction of the inverse to the interiors is the inverse of the restriction. -/
@[simp]
theorem restrictInterior_symm (Φ : M ≃ₘ^n⟮I, I⟯ N) :
    Φ.symm.restrictInterior = Φ.restrictInterior.symm := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, Φ.restrictInterior y = x := ⟨_, Φ.restrictInterior.apply_symm_apply x⟩
  simp

/-- The inverse of the restriction of a diffeomorphism to the interiors has the values of the
inverse diffeomorphism. -/
@[simp]
theorem coe_restrictInterior_symm_apply (Φ : M ≃ₘ^n⟮I, I⟯ N) (x : I.interior N) :
    (Φ.restrictInterior.symm x : M) = Φ.symm x := by
  rw [← restrictInterior_symm, coe_restrictInterior_apply]

/-- The restriction of the identity to the interior is the identity. -/
@[simp]
theorem restrictInterior_refl :
    (Diffeomorph.refl I M n).restrictInterior = Diffeomorph.refl 𝓘(𝕜, E) _ n := by
  ext x
  simp

/-- The restriction of a composite to the interiors is the composite of the restrictions. -/
@[simp]
theorem restrictInterior_trans {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    (Φ : M ≃ₘ^n⟮I, I⟯ N) (Ψ : N ≃ₘ^n⟮I, I⟯ P) :
    (Φ.trans Ψ).restrictInterior = Φ.restrictInterior.trans Ψ.restrictInterior := by
  ext x
  simp

/-- The restriction of a diffeomorphism to the interiors commutes with the inclusions. -/
theorem subtypeVal_comp_restrictInterior (Φ : M ≃ₘ^n⟮I, I⟯ N) :
    Subtype.val ∘ Φ.restrictInterior = Φ ∘ Subtype.val := by
  ext; simp

/-- The differential of the restriction of a diffeomorphism `Φ : M → N` to the charted interiors
is the differential of `Φ`, at every interior point: both tangent spaces are `E`. -/
theorem mfderiv_restrictInterior (Φ : M ≃ₘ^n⟮I, I⟯ N) (hn : n ≠ 0) (x : I.interior M) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) Φ.restrictInterior x = mfderiv I I Φ x := by
  have hΦ : MDifferentiableAt I I Φ x := Φ.mdifferentiable hn x
  have h : HasMFDerivAt 𝓘(𝕜, E) I (Subtype.val ∘ Φ.restrictInterior) x (mfderiv I I Φ x) := by
    rw [subtypeVal_comp_restrictInterior, ← I.mfderiv_comp_subtypeVal_interior x hΦ]
    exact (hΦ.comp x (I.hasMFDerivAt_subtypeVal_interior x).mdifferentiableAt).hasMFDerivAt
  exact ((I.hasMFDerivAt_subtypeVal_comp_iff).1 h).mfderiv

end Diffeomorph

section VectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N]

/-- **Restricting a pull-back to the interior.** If `f : M → N` is differentiable at every
interior point of `M`, the restriction to Tau Ceti's charted interior `I.interior M` of the
pull-back of a vector field `V` along `f` is the pull-back of `V` along `f` read on the
interior, `f ∘ Subtype.val`. -/
theorem ModelWithCorners.restrictInterior_mpullback {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' N]
    {f : M → N} (hf : ∀ x : I.interior M, MDifferentiableAt I J f x)
    (V : Π y : N, TangentSpace J y) :
    I.restrictInterior (VectorField.mpullback I J f V) =
      VectorField.mpullback 𝓘(ℝ, E) J (f ∘ Subtype.val) V := by
  funext x
  rw [← I.mpullback_subtypeVal_interior, VectorField.mpullback_comp_apply_of_right (hf x)
    ((I.isLocalDiffeomorph_subtypeVal_interior' (n := 1) x).isInvertible_mfderiv one_ne_zero)]

/-- **Restricting a pull-back along a diffeomorphism to the interiors.** For a `C^n`
diffeomorphism `Φ : M → N`, `n ≠ 0`, the pull-back along the restriction `Φ.restrictInterior` of
`Φ` to the interiors of the restriction of a vector field `V` on `N` to the interior of `N` is
the restriction to the interior of `M` of the pull-back of `V` along `Φ`. -/
theorem Diffeomorph.mpullback_restrictInterior [ChartedSpace H N] {n : ℕ∞ω}
    (Φ : M ≃ₘ^n⟮I, I⟯ N) (hn : n ≠ 0) (V : Π y : N, TangentSpace I y) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.restrictInterior (I.restrictInterior V) =
      I.restrictInterior (VectorField.mpullback I I Φ V) := by
  rw [I.restrictInterior_mpullback fun x ↦ Φ.mdifferentiable hn x,
    ← I.mpullback_subtypeVal_interior, ← Φ.subtypeVal_comp_restrictInterior,
    VectorField.mpullback_comp_of_left
      (Φ.restrictInterior.mdifferentiable hn)
      fun y ↦ (I.isLocalDiffeomorph_subtypeVal_interior' (n := 1) y).isInvertible_mfderiv
        one_ne_zero]

end VectorField

namespace TauCeti.Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {ι : Type*} [Fintype ι]

/-- The orientation `o.interior` of Tau Ceti's charted interior `I.interior M` is the only one
from which the inclusion `I.interior M → M` preserves orientation into `o` at every point. -/
theorem eq_interior_iff {o : Orientation I M ι} {o' : Orientation 𝓘(ℝ, E) (I.interior M) ι} :
    o' = o.interior ↔ ∀ x, IsOrientationPreservingAt o' o Subtype.val x :=
  ⟨fun h ↦ h ▸ o.isOrientationPreservingAt_interior, fun h ↦ ext fun x ↦
    (h x).orientationAt_eq_left (o.isOrientationPreservingAt_interior x)⟩

/-- The orientation that `-o` induces on Tau Ceti's charted interior `I.interior M` is the
opposite of `o.interior`. -/
@[simp]
theorem interior_neg (o : Orientation I M ι) : (-o).interior = -o.interior :=
  (eq_interior_iff.2 fun x ↦ by simpa using o.isOrientationPreservingAt_interior x).symm

/-- The identification `I.interiorOpens M → I.interior M` preserves orientation, from the
restriction of `o` to the open interior to `o.interior`, at every regularity `n`. -/
theorem isOrientationPreservingAt_interiorOpensDiffeomorph (o : Orientation I M ι) (n : ℕ∞ω)
    (p : I.interiorOpens M) :
    IsOrientationPreservingAt (o.restrict (I.interiorOpens M)) o.interior
      (I.interiorOpensDiffeomorph M n) p := by
  rw [ModelWithCorners.coe_interiorOpensDiffeomorph,
    ← ModelWithCorners.coe_interiorOpensDiffeomorph (n := 1)]
  refine (o.isOrientationPreservingAt_interior _).of_comp ?_
    ((I.interiorOpensDiffeomorph M 1).contMDiff.mdifferentiableAt one_ne_zero)
  rw [ModelWithCorners.subtypeVal_comp_interiorOpensDiffeomorph]
  exact o.isOrientationPreservingAt_restrict (I.interiorOpens M) p

/-- The inverse `I.interior M → I.interiorOpens M` of the identification preserves orientation,
from `o.interior` to the restriction of `o` to the open interior, at every regularity `n`. -/
theorem isOrientationPreservingAt_interiorOpensDiffeomorph_symm (o : Orientation I M ι)
    (n : ℕ∞ω) (x : I.interior M) :
    IsOrientationPreservingAt o.interior (o.restrict (I.interiorOpens M))
      (I.interiorOpensDiffeomorph M n).symm x := by
  rw [ModelWithCorners.coe_interiorOpensDiffeomorph_symm,
    ← ModelWithCorners.coe_interiorOpensDiffeomorph_symm (n := 1)]
  refine (o.isOrientationPreservingAt_restrict (I.interiorOpens M) _).of_comp ?_
    ((I.interiorOpensDiffeomorph M 1).symm.contMDiff.mdifferentiableAt one_ne_zero)
  rw [ModelWithCorners.subtypeVal_comp_interiorOpensDiffeomorph_symm]
  exact o.isOrientationPreservingAt_interior x

/-- **Orientations of the interior extend.** Every orientation of the interior of `M`, as the open
subset `I.interiorOpens M`, is the restriction of an orientation of `M`. The interior is dense,
and near each point of `M` its points form a preconnected set, so this is
`exists_restrict_eq_of_dense`. -/
theorem exists_restrict_interiorOpens_eq (o' : Orientation I (I.interiorOpens M) ι) :
    ∃ o : Orientation I M ι, o.restrict (I.interiorOpens M) = o' := by
  refine exists_restrict_eq_of_dense ?_ (fun x _ hN ↦ ?_) o'
  · rw [ModelWithCorners.coe_interiorOpens]
    exact I.dense_interior one_ne_zero
  · rw [ModelWithCorners.coe_interiorOpens]
    exact I.exists_isOpen_isPreconnected_inter_interior one_ne_zero x hN

/-- Every orientation of Tau Ceti's charted interior `I.interior M` is the orientation
`o.interior` induced by an orientation `o` of `M`. -/
theorem exists_interior_eq (o' : Orientation 𝓘(ℝ, E) (I.interior M) ι) :
    ∃ o : Orientation I M ι, o.interior = o' := by
  obtain ⟨o, ho⟩ := exists_restrict_interiorOpens_eq
    (o'.map (I.interiorOpensDiffeomorph M 1).symm one_ne_zero o'.card_eq)
  refine ⟨o, (eq_interior_iff.2 fun x ↦ ?_).symm⟩
  have h := (o.isOrientationPreservingAt_restrict (I.interiorOpens M) _).comp
    (ho ▸ isOrientationPreservingAt_map o' (I.interiorOpensDiffeomorph M 1).symm one_ne_zero
      o'.card_eq x)
  rwa [ModelWithCorners.subtypeVal_comp_interiorOpensDiffeomorph_symm] at h

end TauCeti.Manifold.Orientation

end
