/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import SymplecticGeometry.LinearAlgebra.Eigenspace.SpectralSubspace
import SymplecticGeometry.Analysis.ODE.Linear
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.LieDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
import TauCeti.Topology.MetricSpace.SeparatedBalls
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Opens
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.LinearAlgebra.SesquilinearForm.SpectralSubspace

/-!
# Liouville vector fields: pullback, linearization at a zero, linear fields, local differences

Let `Φ : M' → M` be a smooth map, `σ` a smooth two-form on `M` and `X` a Liouville vector field
of `σ`. If a vector field `Y` on `M'` is `Φ`-related to `X`, that is `dΦ_x (Y x) = X (Φ x)` for
every `x`, then `Y` is a Liouville vector field of `Φ^* σ`
(`TauCeti.IsLiouvilleVectorField.mpullback`). The form need not be closed, the differential of
`Φ` need not be invertible, and the models are arbitrary models with corners, so this applies
for instance to the inclusion of a regular sublevel set, a manifold with boundary, into the
ambient manifold. In particular, a `C¹` Liouville field of any smooth two-form on an open set
restricts to one, of the restricted form, on every smaller open set
(`TauCeti.IsLiouvilleVectorField.mpullback_inclusion`), and a `C^n` Liouville field of the
restriction of `σ`, with `1 ≤ n`, to a `C^n` one
(`TauCeti.IsLiouvilleVectorField.contMDiff_and_mpullback_inclusion`).

The proof applies the naturality of the Lie derivative along related fields,
`TauCeti.mpullback_mlieDerivForm_of_related`: `Φ^* (L_X σ) = L_Y (Φ^* σ)`.

The Lie derivative is linear in the form, so `X` is also a Liouville field of every constant
multiple `c • σ` (`TauCeti.IsLiouvilleVectorField.smul`). On a manifold modelled on a
zero-dimensional space, every field is a Liouville field of every two-form
(`TauCeti.isLiouvilleVectorField_of_subsingleton`), since all two-forms there vanish.

Liouville fields also move forward along local diffeomorphisms
(`TauCeti.IsLiouvilleVectorField.exists_mfderiv_apply_eq_of_isLocalDiffeomorphAt`). Let `ψ` be a
local diffeomorphism at `p` and `X'` a smooth Liouville field, on an open set `U ∋ p`, of a form
`σ'` that equals `ψ^* σ` near `p`. A partial diffeomorphism that agrees with `ψ` near `p`
(Tau Ceti's `IsLocalDiffeomorphAt.exists_partialDiffeomorph_eqOn`) is a diffeomorphism `D`
between open sets (`PartialDiffeomorph.toDiffeomorphSourceTarget`), and the pull-back of `X'`
along `D⁻¹` is a smooth Liouville field of the restriction of `σ` near `ψ p`, into which `dψ`
carries `X'`. That the pulled-back form is the restriction of `σ` comes from Tau Ceti's
`TauCeti.mpullback_toDiffeomorphSourceTarget_apply`, which reads a form pulled back along `D` as
one pulled back along the partial diffeomorphism.

At a zero `p` of a Liouville vector field `Z` of a two-form `σ`, the condition `L_Z σ = σ`, read
at `p`, says that the linearization `A` of `Z` (Tau Ceti's `TauCeti.sectionLinearization`)
satisfies `σ_p (A u, v) + σ_p (u, A v) = σ_p (u, v)`
(`TauCeti.IsLiouvilleVectorField.apply_sectionLinearization_add`). The Lie derivative at a zero
of the field involves only the derivative of the field (`TauCeti.mlieDerivForm_apply_of_eq_zero`),
so no regularity of `Z` or `σ` is needed. Only the value of `L_Z σ` at `p` enters: the identity
holds as soon as `(L_Z σ)_p = σ_p`
(`TauCeti.apply_sectionLinearization_add_of_mlieDerivForm_eq`). Along the flow of `A` the form
`σ_p` then grows like `e ^ t`, so it vanishes on the stable subspace of `A`
(`TauCeti.IsLiouvilleVectorField.apply_eq_zero_of_mem_stableSubspace`, by
`ContinuousLinearMap.apply_eq_zero_of_mem_stableSubspace`). More generally, `σ_p` vanishes
on the spectral subspace of `A` for real part `≤ 0`, the sum of its stable and centre spaces
(`TauCeti.IsLiouvilleVectorField.apply_eq_zero_of_mem_spectralSubspace_re_nonpos`): `A` and
`1 - A` are adjoint for `σ_p` (`LinearMap.isAdjointPair_one_sub_iff`), and no two eigenvalues
of real part `≤ 0` add up to `1`
(`LinearMap.IsAdjointPair.apply_eq_zero_of_mem_spectralSubspace_re_nonpos`).

On a finite-dimensional real normed space `V`, with a linear symplectic form `σ` seen as a
constant form, a vector field `Z` is Liouville as soon as its derivative satisfies
`σ (DZ_x u) v + σ u (DZ_x v) = σ u v` at every point
(`TauCeti.SymplecticForm.isLiouvilleVectorField_constSmooth_of_fderiv`): since the form is
constant, its Lie derivative along the field involves only the derivative of the field. For a
linear field `x ↦ A x` the condition reads `σ (A u) v + σ u (A v) = σ u v`
(`TauCeti.SymplecticForm.isLiouvilleVectorField_constSmooth`). For linear fields
this is the converse of `TauCeti.IsLiouvilleVectorField.apply_sectionLinearization_add`, read at
the zero `0`.

For a closed smooth two-form `σ` and a smooth Liouville field `X`, the contraction `ι_X σ` is a
primitive of `σ` as a smooth one-form (`TauCeti.IsLiouvilleVectorField.mextDerivₗ_interiorₗ`),
by Tau Ceti's `TauCeti.isLiouvilleVectorField_iff_mextDeriv_interior_eq`; pointwise, contracting
`d(ι_X σ)` with `X` gives back `ι_X σ`
(`TauCeti.IsLiouvilleVectorField.bilinFormAt_mextDerivₗ_interiorₗ`), and as rough forms,
`ι_X d(ι_X σ) = ι_X σ` (`TauCeti.IsLiouvilleVectorField.interior_mextDeriv_interiorₗ`).

The Lie derivative is additive in the field (Tau Ceti's `TauCeti.mlieDerivForm_add_left`), so
adding to a Liouville field `X` of `σ` a field `Z` with `L_Z σ = 0` gives again a Liouville field
of `σ` (`TauCeti.IsLiouvilleVectorField.add_of_mlieDerivForm_eq_zero`). For a closed `σ`, a
Hamiltonian field `Z` of a `C²` function has `L_Z σ = 0`
(`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mlieDerivForm_eq_zero`), so `X + t • Z` is a
Liouville field of `σ` for every real `t`
(`TauCeti.IsLiouvilleVectorField.add_smul_of_isHamiltonianVectorField`).

Two smooth Liouville fields `X`, `X'` of one closed two-form `σ` differ, near any point, by a
Hamiltonian field (`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv`). By
`TauCeti.IsLiouvilleVectorField.mextDerivₗ_interiorₗ`, both `ι_X σ` and `ι_{X'} σ` are
primitives of `σ`, so `ι_{X' - X} σ` is closed
(`TauCeti.IsLiouvilleVectorField.isClosed_interiorₗ_sub_interiorₗ`), and Tau Ceti's local
primitives of closed `1`-forms, `TauCeti.exists_contMDiff_isPrimitiveOn`, write it near `p` as
`dg`; the function `K` is `g - g p`. In the convention of
`TauCeti.SmoothTwoForm.IsHamiltonianVectorField`, `σ (X' - X, ·) = dK`. The same holds when `X'`
is only defined on an open set `U`, seen as a manifold, with `K` smooth on `U`
(`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens`): restrict `X` to `U`, where
it is a Liouville field of the restriction of `σ`
(`TauCeti.IsLiouvilleVectorField.mpullback_subtypeVal`), apply the first statement there, and
extend the primitive to `N`
(`TauCeti.SmoothForm.exists_comp_subtypeVal_eq_and_eval₂_sub_eq_mvfderiv`).
Where `X'` and `X` agree at `p`, as when both vanish there, `p` is a critical point of `K`
(`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens_of_eq`).

The same holds along a disc instead of at a point
(`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens_of_eq_image_closedBall`).
Let `ι : F → N` be a smooth embedding of a finite-dimensional normed space whose disc
`Δ = ι '' closedBall 0 1` lies in `U`, with `X' = X` at the points of `Δ` and on an open set `O`.
Then `K` can be taken smooth near `Δ`, with `K` and `dK` zero along `Δ`, and `K` zero near
`Δ ∩ O`. The closed form `ι_{X' - X} σ` on `U` vanishes along `Δ`. On a ball `B` of radius
`r' > 1` that `ι` maps into `U`, the restriction of `ι` is a smooth embedding `B → U`, so
`TauCeti.SmoothEmbedding.exists_mextDeriv_ofFunction_eq_and_eq_zero_of_starConvex` gives a
primitive of `ι_{X' - X} σ` near `Δ` that vanishes on `Δ`, and it is extended to `N` as
before. On `O` the form vanishes, so `K` is locally constant there (Tau Ceti's
`MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero`), and it vanishes near each point of
`Δ ∩ O`.

The Liouville condition at a point only sees the germs of the field and of the form there
(`Filter.EventuallyEq.mlieDerivForm_apply_eq`, `TauCeti.mlieDerivForm_congr_of_eventuallyEq`), so a
field that agrees near each point with a Liouville field of a form that agrees there with `σ` is a
Liouville field of `σ` (`TauCeti.IsLiouvilleVectorField.of_forall_exists_eventuallyEq`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.5
  (Liouville vector fields)
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.1, where Liouville fields are defined by `L_X ω = ω`. The identity at a zero is the
  derivative at `t = 0` of `e^t ω_p (v, w) = ω_p (e^{tA} v, e^{tA} w)`, the expansion of `ω_p`
  by the linearized flow in the proof of Proposition 11.9 (a). Part (a) itself, the isotropy of
  the sum of the stable and centre spaces at any zero, is
  `TauCeti.IsLiouvilleVectorField.apply_eq_zero_of_mem_spectralSubspace_re_nonpos`, proved by
  pairing spectral subspaces instead of by the flow. The radial field of
  Example 11.12 (1) and the field of Example 11.18 are linear Liouville fields. The local
  Hamiltonian of the difference of two Liouville fields is the first step of the proof of
  Lemma 12.9, and the fields `X + t • Z`, with `Z` Hamiltonian, are those of its cut-off step.
  Moving a local Liouville field forward along a change of chart is a step of the proof of
  Proposition 12.12.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [IsManifold I 2 M] [IsManifold I' 2 M']

omit [IsManifold I 2 M] in
/-- A Liouville field of `σ` is a Liouville field of every constant multiple `c • σ`, since the
Lie derivative is linear in the form. -/
theorem IsLiouvilleVectorField.smul {σ : RoughForm I M ℝ 2} {X : (x : M) → TangentSpace I x}
    (h : IsLiouvilleVectorField σ X) (c : ℝ) : IsLiouvilleVectorField (c • σ) X := by
  rw [isLiouvilleVectorField_iff, mlieDerivForm_smul, isLiouvilleVectorField_iff.1 h]

omit [IsManifold I 2 M] in
/-- On a manifold modelled on a zero-dimensional space, every vector field is a Liouville field of
every two-form, since both `L_X σ` and `σ` are two-forms on zero tangent spaces. -/
theorem isLiouvilleVectorField_of_subsingleton [Subsingleton E] (σ : RoughForm I M ℝ 2)
    (X : (x : M) → TangentSpace I x) : IsLiouvilleVectorField σ X :=
  isLiouvilleVectorField_iff.2 (Subsingleton.elim _ _)

omit [IsManifold I 2 M] in
open scoped Topology in
/-- **Being a Liouville field is a local property.** If, near each point, the vector field `X`
and the two-form `σ` agree with a Liouville field of some two-form and that form, both of which may
change from point to point, then `X` is a Liouville field of `σ`. -/
theorem IsLiouvilleVectorField.of_forall_exists_eventuallyEq {σ : RoughForm I M ℝ 2}
    {X : (x : M) → TangentSpace I x}
    (h : ∀ x, ∃ (τ : RoughForm I M ℝ 2) (Y : (x : M) → TangentSpace I x),
      IsLiouvilleVectorField τ Y ∧ (∀ᶠ y in 𝓝 x, σ y = τ y) ∧ X =ᶠ[𝓝 x] Y) :
    IsLiouvilleVectorField σ X := by
  refine isLiouvilleVectorField_iff.2 (funext fun x ↦ ?_)
  obtain ⟨τ, Y, hτ, hστ, hXY⟩ := h x
  rw [hXY.mlieDerivForm_apply_eq, mlieDerivForm_congr_of_eventuallyEq _ hστ,
    isLiouvilleVectorField_iff.1 hτ, hστ.self_of_nhds]

/-- **Liouville fields pull back along related fields.** Let `Φ : M' → M` be smooth, `σ` a
smooth two-form on `M`, and `X` a `C¹` Liouville vector field of `σ`. A differentiable vector
field `Y` on `M'` with `dΦ_x (Y x) = X (Φ x)` for every `x` is a Liouville vector field of the
pulled-back form `Φ^* σ`. No invertibility of `dΦ` is assumed, and `M'` may have a
boundary. -/
theorem IsLiouvilleVectorField.mpullback {Φ : M' → M} (hΦ : ContMDiff I' I ∞ Φ)
    {σ : SmoothForm I M ℝ 2} {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (X y : TangentBundle I M)))
    (hXσ : IsLiouvilleVectorField σ.val X) {Y : (x : M') → TangentSpace I' x}
    (hY : MDifferentiable I' I'.tangent (fun y ↦ (Y y : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I' I Φ x (Y x) = X (Φ x)) :
    IsLiouvilleVectorField (SmoothForm.mpullback Φ hΦ σ).val Y := by
  rw [isLiouvilleVectorField_iff, SmoothForm.coe_mpullback,
    ← mpullback_mlieDerivForm_of_related (k := 2) (hΦ.of_le (by simp))
      (σ.isSmoothForm.of_le (by simp)) hX hY hXY, isLiouvilleVectorField_iff.mp hXσ]

/-- **Liouville fields restrict to smaller open sets.** Let `U₀ ≤ U` be open subsets of `M`, `σ'`
a smooth two-form on `U`, and `X` a `C¹` vector field on `U` that is a Liouville vector field of
`σ'`. Then the restriction `x ↦ X x` of `X` to `U₀` is a Liouville vector field of the
restriction of `σ'` to `U₀`. -/
theorem IsLiouvilleVectorField.mpullback_inclusion {U U₀ : TopologicalSpace.Opens M}
    (h : U₀ ≤ U) {σ' : SmoothForm I U ℝ 2} {X : (x : U) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (T% X)) (hXσ' : IsLiouvilleVectorField σ'.val X) :
    IsLiouvilleVectorField
      (SmoothForm.mpullback (TopologicalSpace.Opens.inclusion h) (contMDiff_inclusion h) σ').val
      fun x ↦ X (TopologicalSpace.Opens.inclusion h x) :=
  hXσ'.mpullback (contMDiff_inclusion h) hX
    ((Manifold.contMDiff_tangentBundle_comp_inclusion h hX).mdifferentiable one_ne_zero)
    fun x ↦ Manifold.mfderiv_inclusion_apply h x _

/-- **Smooth Liouville fields restrict to smaller open sets.** Let `U₀ ≤ U` be open subsets of
`M`, `σ` a smooth two-form on `M`, and `X` a `C^n` vector field on `U`, with `1 ≤ n`, that is a
Liouville vector field of the restriction of `σ` to `U`. Then the restriction `x ↦ X x` of `X`
to `U₀` is `C^n`, and is a Liouville vector field of the restriction of `σ` to `U₀`. -/
theorem IsLiouvilleVectorField.contMDiff_and_mpullback_inclusion {n : ℕ∞ω} (hn : 1 ≤ n)
    {U U₀ : TopologicalSpace.Opens M} (h : U₀ ≤ U) {σ : SmoothForm I M ℝ 2}
    {X : (x : U) → TangentSpace I x} (hX : ContMDiff I I.tangent n (T% X))
    (hXσ : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).val X) :
    ContMDiff I I.tangent n
        (fun x : U₀ ↦ (⟨x, X (TopologicalSpace.Opens.inclusion h x)⟩ : TangentBundle I U₀)) ∧
      IsLiouvilleVectorField
        (SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal σ).val
        fun x ↦ X (TopologicalSpace.Opens.inclusion h x) :=
  ⟨Manifold.contMDiff_tangentBundle_comp_inclusion h hX, by
    simpa only [SmoothForm.mpullback_inclusion_mpullback_subtypeVal] using
      hXσ.mpullback_inclusion h (hX.of_le hn)⟩

section LocalDiffeomorph

/-! ### Pushing a local Liouville field forward along a local diffeomorphism -/

open TopologicalSpace Filter
open scoped Topology

/-- **Pushing a local Liouville field forward along a local diffeomorphism.** Let
`ψ : M → M'` be a smooth local diffeomorphism at `p`, `σ` a smooth two-form on `M'`, `U ∋ p` an
open subset of `M` and `σ'` a smooth two-form on `U` that equals `ψ^* σ` near `p`. Let `X'` be a
smooth vector field on `U` that is a Liouville vector field of `σ'`. Then there are an open set
`U₁ ∋ ψ p` of `M'` and a smooth vector field `X₁` on `U₁` that is a Liouville vector field of the
restriction of `σ` to `U₁`, such that for every `y` of `U` near `p`, `ψ y` lies in `U₁` and
`dψ_y (X' y) = X₁ (ψ y)`. The field `X₁` is the pull-back of `X'` along a local inverse of `ψ`. -/
theorem IsLiouvilleVectorField.exists_mfderiv_apply_eq_of_isLocalDiffeomorphAt [CompleteSpace E']
    {ψ : M → M'} {p : M} (hψ : IsLocalDiffeomorphAt I I' ∞ ψ p) {σ : SmoothForm I' M' ℝ 2}
    {U : Opens M} (hp : p ∈ U) {σ' : SmoothForm I U ℝ 2}
    (hσ' : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, TauCeti.mpullback I I' ψ σ.val y = σ'.val y)
    {X' : (x : U) → TangentSpace I x} (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hX'σ' : IsLiouvilleVectorField σ'.val X') :
    ∃ U₁ : Opens M', ψ p ∈ U₁ ∧ ∃ X₁ : (x : U₁) → TangentSpace I' x,
      ContMDiff I' I'.tangent ∞ (T% X₁) ∧
      IsLiouvilleVectorField
        (SmoothForm.mpullback (Subtype.val : U₁ → M') contMDiff_subtypeVal σ).val X₁ ∧
      ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, ∃ h : ψ y ∈ U₁, mfderiv I I' ψ y (X' y) = X₁ ⟨ψ y, h⟩ := by
  -- A partial diffeomorphism `Φ` that agrees with `ψ` on its source, inside the part of `U`
  -- where `ψ^* σ = σ'`, read as a diffeomorphism `D` from its source onto its target.
  obtain ⟨T, hTσ, hT, hpT⟩ := eventually_nhds_iff.1 hσ'
  obtain ⟨Φ, hpΦ, hΦT, hψΦ⟩ :=
    hψ.exists_partialDiffeomorph_eqOn
      ((U.isOpen.isOpenMap_subtypeVal T hT).mem_nhds ⟨_, hpT, rfl⟩)
  set U₀ : Opens M := ⟨Φ.source, Φ.open_source⟩
  set U₁ : Opens M' := ⟨Φ.target, Φ.open_target⟩
  have hU₀ : U₀ ≤ U := fun x hx ↦ Subtype.coe_image_subset _ _ (hΦT hx)
  set D : U₀ ≃ₘ^∞⟮I, I'⟯ U₁ := Φ.toDiffeomorphSourceTarget
  have hDψ : (Subtype.val : U₁ → M') ∘ D = ψ ∘ Subtype.val :=
    funext fun x ↦ (Φ.toDiffeomorphSourceTarget_apply_coe x).trans (hψΦ x.property).symm
  -- The restriction `X₀` of `X'` to `U₀`, and its pull-back `X₁` along `D⁻¹`.
  set X₀ : (x : U₀) → TangentSpace I x := fun x ↦ X' (Opens.inclusion hU₀ x)
  have hX₀ : ContMDiff I I.tangent ∞ (T% X₀) :=
    Manifold.contMDiff_tangentBundle_comp_inclusion hU₀ hX'
  set X₁ := VectorField.mpullback I' I D.symm X₀
  have hX₁ : ContMDiff I' I'.tangent ∞ (T% X₁) :=
    D.symm.isLocalDiffeomorph.contMDiff_mpullback hX₀ (by simp)
  have hL := (hX'σ'.mpullback_inclusion hU₀ (hX'.of_le (by simp))).mpullback
    D.symm.contMDiff (hX₀.of_le (by simp)) (hX₁.mdifferentiable (by simp))
    (D.symm.mfderiv_apply_mpullback (by simp) X₀)
  refine ⟨U₁, by rw [hψΦ hpΦ]; exact Φ.map_source hpΦ, X₁, hX₁, ?_, ?_⟩
  · -- The restriction of `σ` to `U₁`, pulled back along `D`, is `σ'` read on `U₀`.
    have hD : SmoothForm.mpullback D D.contMDiff
        (SmoothForm.mpullback (Subtype.val : U₁ → M') contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Opens.inclusion hU₀) (contMDiff_inclusion hU₀) σ' := by
      refine Subtype.ext (funext fun x ↦ ?_)
      obtain ⟨z, hzT, hz⟩ := hΦT x.property
      have hzx : Opens.inclusion hU₀ x = z := Subtype.ext hz.symm
      simp only [SmoothForm.coe_mpullback]
      rw [mpullback_toDiffeomorphSourceTarget_apply Φ,
        ← (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds x.property) hψΦ).mpullback_eq,
        mpullback_inclusion_apply, hzx, ← hTσ z hzT, hz]
    rwa [← hD, SmoothForm.mpullback_symm_mpullback] at hL
  · filter_upwards [(U₀.isOpen.preimage continuous_subtypeVal).mem_nhds hpΦ] with y hy
    set x : U₀ := ⟨y, hy⟩
    -- The differential of `ψ` at `y` is that of `D` at `x`, and `X₁` is `D`-related to `X₀`.
    have key (w : U₁) (hw : D x = w) : mfderiv I I' ψ y (X' y) = X₁ w := by
      subst hw
      -- `X₀ x` is `X' y`, the point `x` being `y` read in `U₀`.
      have hd : mfderiv I I' ψ y (X' y) = mfderiv I I' D x (X₀ x) :=
        (Manifold.mfderiv_apply_of_subtype_val_comp_eq (f := D) (x := x) hDψ _).symm
      rw [hd, ← D.mpullback_mpullback_symm (by simp) X₀]
      exact D.mfderiv_apply_mpullback (by simp) X₁ x
    exact ⟨hψΦ hy ▸ Φ.map_source hy,
      key _ (Subtype.ext (congrFun hDψ x))⟩

end LocalDiffeomorph

section Linearization

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [I.Boundaryless] [IsManifold I 1 N]

/-- **The linearized Liouville identity at a point.** Let `Z` be a vector field on a boundaryless
manifold and `σ` a two-form with `(L_Z σ)_p = σ_p` at a zero `p` of `Z`, and let `A` be the
linearization of `Z` at `p`. Then `σ_p (A u, v) + σ_p (u, A v) = σ_p (u, v)` for all tangent
vectors `u`, `v` at `p`: the Lie derivative at a zero of the field is read off its linearization.
-/
theorem apply_sectionLinearization_add_of_mlieDerivForm_eq {σ : RoughForm I N ℝ 2}
    {Z : (x : N) → TangentSpace I x} {p : N} (hZ : mlieDerivForm Z σ p = σ p) (hp : Z p = 0)
    (u v : TangentSpace I p) :
    σ p ![sectionLinearization (F := E) I id Z p u, v] +
        σ p ![u, sectionLinearization (F := E) I id Z p v] = σ p ![u, v] := by
  conv_rhs => rw [← hZ]
  rw [mlieDerivForm_apply_of_eq_zero hp, Fin.sum_univ_two,
    sectionLinearization_apply_eq_vectorFieldChartDerivative,
    sectionLinearization_apply_eq_vectorFieldChartDerivative]
  -- Each entry of the updated pairs is computed by `Function.update` on `Fin 2`; the entries are
  -- tangent vectors at `p`, which `simp` does not match against vectors of `E`.
  congr 2 <;> funext i <;> fin_cases i <;> rfl

/-- **The linearized Liouville identity.** Let `Z` be a Liouville vector field of a two-form `σ`
(`L_Z σ = σ`) on a boundaryless manifold, and let `p` be a zero of `Z`, with linearization `A`.
Then `σ_p (A u, v) + σ_p (u, A v) = σ_p (u, v)` for all tangent vectors `u`, `v` at `p`. -/
theorem IsLiouvilleVectorField.apply_sectionLinearization_add {σ : RoughForm I N ℝ 2}
    {Z : (x : N) → TangentSpace I x} (hZ : IsLiouvilleVectorField σ Z) {p : N} (hp : Z p = 0)
    (u v : TangentSpace I p) :
    σ p ![sectionLinearization (F := E) I id Z p u, v] +
        σ p ![u, sectionLinearization (F := E) I id Z p v] = σ p ![u, v] :=
  apply_sectionLinearization_add_of_mlieDerivForm_eq
    (by rw [isLiouvilleVectorField_iff.1 hZ]) hp u v

/-- **The stable subspace at a zero of a Liouville field is isotropic.** Let `Z` be a Liouville
vector field of a two-form `σ` on a boundaryless manifold, let `p` be a zero of `Z`, and let `A`
be the linearization of `Z` at `p`. Then `σ_p (u, v) = 0` for all `u`, `v` in the stable
subspace of `A`. -/
theorem IsLiouvilleVectorField.apply_eq_zero_of_mem_stableSubspace [CompleteSpace E]
    {σ : RoughForm I N ℝ 2} {Z : (x : N) → TangentSpace I x} (hZ : IsLiouvilleVectorField σ Z)
    {p : N} (hp : Z p = 0) {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) I id Z p)
    {u v : E} (hu : u ∈ A.stableSubspace) (hv : v ∈ A.stableSubspace) : σ p ![u, v] = 0 := by
  subst hA
  -- The value of `σ` at `p`, an alternating map on the tangent space `E` at `p`.
  let σ₀ : E [⋀^Fin 2]→L[ℝ] ℝ := σ p
  have hB (u v : E) : ContinuousAlternatingMap.flatL ℝ E ℝ σ₀ u v = σ p ![u, v] :=
    ContinuousAlternatingMap.flatL_apply_apply σ₀ u v
  rw [← hB]
  refine ContinuousLinearMap.apply_eq_zero_of_mem_stableSubspace (fun u v ↦ ?_) hu hv
  simp only [hB]
  exact hZ.apply_sectionLinearization_add hp u v

/-- **The centre-stable subspace at a zero of a Liouville field is isotropic.** Let `Z` be a
Liouville vector field of a two-form `σ` on a boundaryless manifold, let `p` be a zero of `Z`, and
let `A` be the linearization of `Z` at `p`. Then `σ_p (u, v) = 0` for all `u`, `v` in the
spectral subspace of `A` for the closed left half-plane `re ≤ 0`, which in finite dimension is the
sum of the stable and centre spaces of `A`. The zero need not be nondegenerate, nor `σ_p`
nondegenerate. -/
theorem IsLiouvilleVectorField.apply_eq_zero_of_mem_spectralSubspace_re_nonpos
    {σ : RoughForm I N ℝ 2} {Z : (x : N) → TangentSpace I x} (hZ : IsLiouvilleVectorField σ Z)
    {p : N} (hp : Z p = 0) {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) I id Z p)
    {u v : E} (hu : u ∈ LinearMap.spectralSubspace (A : E →ₗ[ℝ] E) {z | z.re ≤ 0})
    (hv : v ∈ LinearMap.spectralSubspace (A : E →ₗ[ℝ] E) {z | z.re ≤ 0}) : σ p ![u, v] = 0 := by
  have hA' (u v : E) : σ p ![A u, v] + σ p ![u, A v] = σ p ![u, v] := by
    subst hA
    exact hZ.apply_sectionLinearization_add hp u v
  -- The value of `σ` at `p`, an alternating map on the tangent space `E` at `p`, as a bilinear
  -- map.
  let σ₀ : E [⋀^Fin 2]→L[ℝ] ℝ := σ p
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (ContinuousAlternatingMap.flatL ℝ E ℝ σ₀).toLinearMap₁₂
  have hB (u v : E) : B u v = σ p ![u, v] := by
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
    exact ContinuousAlternatingMap.flatL_apply_apply σ₀ u v
  have hAB : LinearMap.IsAdjointPair B B (A : E →ₗ[ℝ] E) ⇑(1 - (A : E →ₗ[ℝ] E)) :=
    LinearMap.isAdjointPair_one_sub_iff.2 fun u v ↦ by
      rw [hB, hB, hB, ContinuousLinearMap.coe_coe]
      exact hA' u v
  rw [← hB]
  exact hAB.apply_eq_zero_of_mem_spectralSubspace_re_nonpos hu hv

end Linearization

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Liouville fields of a constant form.** Let `σ` be a linear symplectic form and `Z` a vector
field whose derivative at every point satisfies `σ (DZ_x u) v + σ u (DZ_x v) = σ u v`. Then `Z`
is a Liouville vector field of the constant form `σ`. -/
theorem SymplecticForm.isLiouvilleVectorField_constSmooth_of_fderiv (σ : SymplecticForm V)
    {Z : V → V} (hZ : ∀ x u v, σ (fderiv ℝ Z x u) v + σ u (fderiv ℝ Z x v) = σ u v) :
    IsLiouvilleVectorField σ.constSmooth.val
      (fun x ↦ Z x : (x : V) → TangentSpace 𝓘(ℝ, V) x) := by
  refine isLiouvilleVectorField_iff.2 (funext fun x ↦ ?_)
  refine (mlieDerivForm_eq_lieDerivForm _ _ x).trans ?_
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  refine (lieDerivForm_apply _ v).trans ?_
  rw [Fin.sum_univ_two]
  -- The form, read in the model space, is the constant map `u ↦ σ (u 0) (u 1)`.
  set W : V → V [⋀^Fin 2]→L[ℝ] ℝ := σ.constSmooth.val
  have h (y : V) (u : Fin 2 → V) : W y u = σ (u 0) (u 1) := by
    have hu : u = ![u 0, u 1] := (FinVec.etaExpand_eq u).symm
    rw [hu]
    exact σ.constSmooth_val_apply_pair y (u 0) (u 1)
  have hc : W = fun _ ↦ W x := funext fun y ↦ by ext u; rw [h, h]
  rw [hc]
  simp only [fderiv_fun_const, zero_apply, h]
  simpa using hZ x (v 0) (v 1)

/-- **Linear Liouville fields.** Let `σ` be a linear symplectic form and `A` an operator with
`σ (A u) v + σ u (A v) = σ u v` for all `u`, `v`. Then the linear vector field `x ↦ A x` is a
Liouville vector field of the constant form `σ`. -/
theorem SymplecticForm.isLiouvilleVectorField_constSmooth (σ : SymplecticForm V)
    {A : V →L[ℝ] V} (hA : ∀ u v, σ (A u) v + σ u (A v) = σ u v) :
    IsLiouvilleVectorField σ.constSmooth.val
      (fun x ↦ A x : (x : V) → TangentSpace 𝓘(ℝ, V) x) :=
  σ.isLiouvilleVectorField_constSmooth_of_fderiv fun _ u v ↦ by simpa only [A.fderiv] using hA u v

end Linear

end TauCeti

namespace TauCeti.IsLiouvilleVectorField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For a closed smooth two-form `σ` and a smooth Liouville vector field `X` of `σ`, the one-form
`ι_X σ` is a primitive of `σ`: `d(ι_X σ) = σ`, as smooth forms. -/
theorem mextDerivₗ_interiorₗ {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hX : IsLiouvilleVectorField σ.val X) :
    mextDerivₗ I 1 (σ.interiorₗ X) = σ :=
  SmoothForm.mextDerivₗ_eq_iff.2 <| by
    rw [SmoothTwoForm.coe_interiorₗ]
    exact (isLiouvilleVectorField_iff_mextDeriv_interior_eq σ.mdifferentiable
      (X.contMDiff.mdifferentiable (by simp)) ((SmoothForm.isClosed_def _).1 hσ)).1 hX

/-- For a closed smooth two-form `σ` and a smooth Liouville vector field `X` of `σ`, contracting
`d(ι_X σ)` with `X` gives back `ι_X σ`: `ι_X d(ι_X σ) = ι_X σ`, as rough forms. -/
theorem interior_mextDeriv_interiorₗ {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hX : IsLiouvilleVectorField σ.val X) :
    (mextDeriv (σ.interiorₗ X).val).interior X = (σ.interiorₗ X).val := by
  rw [← mextDerivₗ_apply, hX.mextDerivₗ_interiorₗ hσ, SmoothTwoForm.coe_interiorₗ]

/-- For a closed smooth two-form `σ` and a smooth Liouville vector field `X` of `σ`, contracting
`d(ι_X σ)` at `x` with `X x` gives `ι_X σ` at `x`. -/
theorem bilinFormAt_mextDerivₗ_interiorₗ {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hX : IsLiouvilleVectorField σ.val X) (x : M)
    (w : TangentSpace I x) :
    (mextDerivₗ I 1 (σ.interiorₗ X)).bilinFormAt x (X x) w = (σ.interiorₗ X).val x ![w] := by
  rw [hX.mextDerivₗ_interiorₗ hσ, SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
    SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply]

/-- For a closed smooth two-form `σ` and two smooth Liouville vector fields `X`, `X'` of `σ`, the
one-form `ι_{X'} σ - ι_X σ` is closed. -/
theorem isClosed_interiorₗ_sub_interiorₗ {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    {X X' : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hXσ : IsLiouvilleVectorField σ.val X)
    (hX'σ : IsLiouvilleVectorField σ.val X') : (σ.interiorₗ X' - σ.interiorₗ X).IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_sub, mextDerivₗ_interiorₗ hσ hX'σ,
    mextDerivₗ_interiorₗ hσ hXσ, sub_self]

section AddField

/-! ### Adding a field that preserves the form -/

omit [IsManifold I ∞ M] in
/-- **Adding a field that preserves the form keeps a Liouville field Liouville.** If `X` is a
differentiable Liouville vector field of a two-form `σ` and `Z` a differentiable vector field
with `L_Z σ = 0`, then `X + Z` is a Liouville vector field of `σ`. -/
theorem add_of_mlieDerivForm_eq_zero [IsManifold I 1 M] {σ : RoughForm I M ℝ 2}
    {X Z : (x : M) → TangentSpace I x} (hXσ : IsLiouvilleVectorField σ X)
    (hX : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hZ : MDifferentiable I I.tangent (fun y ↦ (Z y : TangentBundle I M)))
    (hZσ : mlieDerivForm Z σ = 0) :
    IsLiouvilleVectorField σ (X + Z) := by
  refine isLiouvilleVectorField_iff.2 (funext fun x ↦ ?_)
  rw [mlieDerivForm_add_left σ (hX x) (hZ x), hZσ, isLiouvilleVectorField_iff.1 hXσ,
    Pi.zero_apply, add_zero]

/-- **Adding a Hamiltonian field keeps a Liouville field Liouville.** Let `σ` be a closed smooth
two-form, `X` a differentiable Liouville vector field of `σ`, and `Z` a differentiable
Hamiltonian vector field of a `C²` function `G`. Then `X + t • Z` is a Liouville vector field of
`σ` for every real `t`. -/
theorem add_smul_of_isHamiltonianVectorField {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    {X Z : (x : M) → TangentSpace I x} (hXσ : IsLiouvilleVectorField σ.val X)
    (hX : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    {G : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) 2 G) (hZG : σ.IsHamiltonianVectorField G Z)
    (hZ : MDifferentiable I I.tangent (fun y ↦ (Z y : TangentBundle I M))) (t : ℝ) :
    IsLiouvilleVectorField σ.val (X + t • Z) := by
  refine hXσ.add_of_mlieDerivForm_eq_zero (Z := t • Z) hX
    (mdifferentiable_smul_const_section hZ) ?_
  rw [mlieDerivForm_const_smul_left, hZG.mlieDerivForm_eq_zero hσ hG hZ, smul_zero]

end AddField

section LocalHamiltonian

/-! ### The difference of two Liouville fields is locally Hamiltonian -/

open TopologicalSpace Set Metric
open scoped Topology

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [FiniteDimensional ℝ E]
  [IsManifold I ∞ N] [T2Space N]

/-- **The difference of two Liouville fields is locally Hamiltonian.** Let `σ` be a closed
two-form on `N`, and `X`, `X'` two smooth Liouville fields of `σ` on `N`. Then for every `p`
there are an open `V ∋ p` and a smooth function `K : N → ℝ` with `K p = 0` and
`σ (X' - X, v) = dK (v)` on `V`: on `V`, `X' - X` is the Hamiltonian field of `K` in the
convention of `SmoothTwoForm.IsHamiltonianVectorField`. -/
theorem exists_eval₂_sub_eq_mvfderiv {σ : SmoothTwoForm I N}
    (hσ : σ.IsClosed) {X X' : (x : N) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hXσ : IsLiouvilleVectorField σ.val X) (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hX'σ : IsLiouvilleVectorField σ.val X') (p : N) :
    ∃ V : Set N, IsOpen V ∧ p ∈ V ∧ ∃ K : N → ℝ, ContMDiff I 𝓘(ℝ) ∞ K ∧ K p = 0 ∧
      ∀ x ∈ V, ∀ v : TangentSpace I x,
        SmoothBundleForm.eval₂ σ x (X' x) v - SmoothBundleForm.eval₂ σ x (X x) v =
          mvfderiv I K x v := by
  -- Both `ι_X σ` and `ι_{X'} σ` are primitives of `σ`, so their difference is closed.
  set β := σ.interiorₗ ⟨X, hX⟩
  set β' := σ.interiorₗ ⟨X', hX'⟩
  have hcl : mextDeriv (β' - β).val = 0 :=
    (SmoothForm.isClosed_def _).1 (isClosed_interiorₗ_sub_interiorₗ hσ hXσ hX'σ)
  obtain ⟨g, hg, V, hpV, hgV⟩ := exists_contMDiff_isPrimitiveOn le_top (β' - β).isSmoothForm hcl p
  have hK := hgV.add_const (-g p)
  refine ⟨V, hK.isOpen, hpV, fun y ↦ g y + -g p, hg.add contMDiff_const, add_neg_cancel _,
    fun x hx v ↦ ?_⟩
  rw [mvfderiv_eq_mfderiv_apply, ← mextDeriv_ofFunction_apply, hK.mextDeriv_eq x hx]
  simp [β, β', SmoothBundleForm.eval₂_apply, RoughForm.interior_apply]

omit [T2Space N] in
/-- **Liouville fields restrict to open sets.** The restriction to an open set `U` of a smooth
Liouville field `X` of a smooth two-form `σ` is a Liouville field of the restriction of `σ` to
`U`. -/
theorem mpullback_subtypeVal {σ : SmoothTwoForm I N} {X : (x : N) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hXσ : IsLiouvilleVectorField σ.val X) (U : Opens N) :
    IsLiouvilleVectorField (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ).val
      (VectorField.mpullback I I (Subtype.val : U → N) X) :=
  hXσ.mpullback contMDiff_subtypeVal (hX.of_le (by simp))
    ((VectorField.contMDiff_mpullback_subtypeVal hX.contMDiffOn).mdifferentiable (by simp))
    (VectorField.mfderiv_subtypeVal_mpullback_subtypeVal X)

/-- **The difference of two Liouville fields is locally Hamiltonian, on an open set.** Let `σ` be
a closed two-form on `N`, `X` a smooth Liouville field of `σ` on `N`, and `X'` a smooth Liouville
field, on an open set `U` seen as a manifold, of the restriction of `σ` to `U`. Then for every
`p ∈ U` there are an open `V` with `p ∈ V ⊆ U` and a function `K : N → ℝ`, smooth on `U`, with
`K p = 0` and `σ (X' - X, v) = dK (v)` on `V`: on `V`, `X' - X` is the Hamiltonian field of `K` in
the convention of `SmoothTwoForm.IsHamiltonianVectorField`. -/
theorem exists_eval₂_sub_eq_mvfderiv_opens {σ : SmoothTwoForm I N}
    (hσ : σ.IsClosed) {X : (x : N) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hXσ : IsLiouvilleVectorField σ.val X) {U : Opens N} {X' : (x : U) → TangentSpace I x}
    (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hX'σ : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ).val X')
    {p : N} (hp : p ∈ U) :
    ∃ V : Opens N, ∃ hVU : V ≤ U, p ∈ V ∧ ∃ K : N → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ K U ∧ K p = 0 ∧
      ∀ x (hx : x ∈ V) (v : TangentSpace I x),
        SmoothBundleForm.eval₂ σ x (X' ⟨x, hVU hx⟩) v - SmoothBundleForm.eval₂ σ x (X x) v =
          mvfderiv I K x v := by
  -- Restrict `X` to `U`, where it is a Liouville field of the restriction of `σ`.
  obtain ⟨W, hW, hpW, g, hg, hgp, hgW⟩ := exists_eval₂_sub_eq_mvfderiv
    (hσ.mpullback _ contMDiff_subtypeVal) (VectorField.contMDiff_mpullback_subtypeVal
      hX.contMDiffOn) (hXσ.mpullback_subtypeVal hX U) hX' hX'σ ⟨p, hp⟩
  obtain ⟨V, hVU, hV, K, hK, hKV⟩ :=
    SmoothForm.exists_comp_subtypeVal_eq_and_eval₂_sub_eq_mvfderiv σ X X' hW hgW
  refine ⟨V, hVU, SetLike.mem_coe.1 (hV ▸ ⟨⟨p, hp⟩, hpW, rfl⟩), K,
    contMDiff_subtype_iff.1 (by rwa [← hK] at hg), (congrFun hK ⟨p, hp⟩).trans hgp, hKV⟩

/-- If moreover `X'` and `X` agree at `p`, for instance when both vanish there, the function `K`
of `TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens` also has `dK p = 0`: `p`
is a critical point of `K`. -/
theorem exists_eval₂_sub_eq_mvfderiv_opens_of_eq {σ : SmoothTwoForm I N}
    (hσ : σ.IsClosed) {X : (x : N) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hXσ : IsLiouvilleVectorField σ.val X) {U : Opens N} {X' : (x : U) → TangentSpace I x}
    (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hX'σ : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ).val X')
    {p : N} (hp : p ∈ U) (hXp : X' ⟨p, hp⟩ = X p) :
    ∃ V : Opens N, ∃ hVU : V ≤ U, p ∈ V ∧ ∃ K : N → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ K U ∧ K p = 0 ∧
      mvfderiv I K p = 0 ∧ ∀ x (hx : x ∈ V) (v : TangentSpace I x),
        SmoothBundleForm.eval₂ σ x (X' ⟨x, hVU hx⟩) v - SmoothBundleForm.eval₂ σ x (X x) v =
          mvfderiv I K x v := by
  obtain ⟨V, hVU, hpV, K, hK, hKp, hdK⟩ :=
    hXσ.exists_eval₂_sub_eq_mvfderiv_opens hσ hX hX' hX'σ hp
  refine ⟨V, hVU, hpV, K, hK, hKp, ContinuousLinearMap.ext fun v ↦ ?_, hdK⟩
  rw [← hdK p hpV v, zero_apply, hXp, sub_self]

/-- The first step of `exists_eval₂_sub_eq_mvfderiv_opens_of_eq_image_closedBall`, on `U`: the
one-form `σ (X' - X, ·)` on `U` has, near the disc, a primitive that vanishes on the disc. -/
private theorem exists_eval₂_sub_eq_mvfderiv_of_eq_image_closedBall_aux [I.Boundaryless]
    [SecondCountableTopology N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {σ : SmoothTwoForm I N}
    (hσ : σ.IsClosed) {X : (x : N) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hXσ : IsLiouvilleVectorField σ.val X) {U : Opens N} {X' : (x : U) → TangentSpace I x}
    (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hX'σ : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ).val X')
    {ι : F → N} (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) I ∞ ι)
    (hΔ : ι '' closedBall 0 1 ⊆ U)
    (hXΔ : ∀ x (hx : x ∈ ι '' closedBall 0 1), X' ⟨x, hΔ hx⟩ = X x) :
    ∃ W : Set U, IsOpen W ∧ (∀ z (hz : z ∈ closedBall 0 1), ⟨ι z, hΔ ⟨z, hz, rfl⟩⟩ ∈ W) ∧
      ∃ g : U → ℝ, (∀ y ∈ W, ContMDiffAt I 𝓘(ℝ) ∞ g y) ∧
      (∀ z (hz : z ∈ closedBall 0 1), g ⟨ι z, hΔ ⟨z, hz, rfl⟩⟩ = 0) ∧
      ∀ y ∈ W, ∀ v : TangentSpace I y,
        SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ)
            y (X' y) v -
          SmoothBundleForm.eval₂
            (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ) y
            (VectorField.mpullback I I (Subtype.val : U → N) X y) v = mvfderiv I g y v := by
  set σU : SmoothTwoForm I U :=
    SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ
  set Y := VectorField.mpullback I I (Subtype.val : U → N) X
  have hY : ContMDiff I I.tangent ∞ (T% Y) :=
    VectorField.contMDiff_mpullback_subtypeVal hX.contMDiffOn
  -- The closed one-form `ι_{X' - X} σ` on `U`, which vanishes where `X' = X`.
  obtain ⟨θ, hθdef⟩ : ∃ θ : SmoothForm I U ℝ 1,
      θ = σU.interiorₗ ⟨X', hX'⟩ - σU.interiorₗ ⟨Y, hY⟩ := ⟨_, rfl⟩
  have hθ : θ.IsClosed := hθdef ▸ isClosed_interiorₗ_sub_interiorₗ
    (hσ.mpullback _ contMDiff_subtypeVal) (hXσ.mpullback_subtypeVal hX U) hX'σ
  have hθv (y : U) (v : TangentSpace I y) : θ.val y ![v] =
      SmoothBundleForm.eval₂ σU y (X' y) v - SmoothBundleForm.eval₂ σU y (Y y) v := by
    rw [hθdef]
    simp [SmoothBundleForm.eval₂_apply, RoughForm.interior_apply]
  have hθ0 (y : U) (hy : X' y = X y) : θ.val y = 0 := by
    refine ContinuousAlternatingMap.ext_fin_one fun w ↦ ?_
    rw [hθv,
      SmoothForm.eval₂_mpullback_subtypeVal,
      SmoothForm.eval₂_mpullback_subtypeVal_mpullback, hy, sub_self]
    simp
  -- A ball `B` of radius `ρ₀ > 1` that `ι` maps into `U`, and the restriction of `ι` to `B`, as a
  -- smooth embedding into `U`.
  obtain ⟨ρ₀, hρ₀, hρ₀U⟩ := (U.isOpen.preimage hι.contMDiff.continuous).exists_gt_closedBall_subset
    (image_subset_iff.1 hΔ)
  set B : Opens F := ⟨ball 0 ρ₀, isOpen_ball⟩
  let ι' : SmoothEmbedding 𝓘(ℝ, F) I ∞ B N :=
    (SmoothEmbedding.ofIsSmoothEmbedding ι hι).restrictOpens B
  have hι' (z : B) : ι' z = ι z := by
    rw [SmoothEmbedding.restrictOpens_apply, SmoothEmbedding.ofIsSmoothEmbedding_apply]
  have hBU (z : B) : ι' z ∈ U := hι' z ▸ hρ₀U (ball_subset_closedBall z.property)
  let j := ι'.codRestrict U hBU
  have hj (z : F) (hz : z ∈ closedBall (0 : F) 1) :
      j ⟨z, closedBall_subset_ball hρ₀ hz⟩ = ⟨ι z, hΔ ⟨z, hz, rfl⟩⟩ :=
    Subtype.ext ((SmoothEmbedding.val_codRestrict_apply ι' U hBU _).trans (hι' _))
  -- `θ` vanishes along the disc, so it has a primitive near the disc that vanishes on it.
  obtain ⟨W, hW, hjW, g, hgs, hdg, hg0⟩ :=
    j.exists_mextDeriv_ofFunction_eq_and_eq_zero_of_starConvex
      ((convex_ball (0 : F) ρ₀).starConvex (mem_ball_self (by linarith)))
      ((convex_closedBall (0 : F) 1).starConvex (mem_closedBall_self zero_le_one)) hθ
      fun z hz ↦ hθ0 _ (by rw [hj z hz]; exact hXΔ (ι z) ⟨z, hz, rfl⟩)
  refine ⟨W, hW, fun z hz ↦ hj z hz ▸ hjW ⟨_, rfl⟩, g, hgs, fun z hz ↦ hj z hz ▸ hg0 _ hz,
    fun y hy v ↦ ?_⟩
  rw [mvfderiv_eq_mfderiv_apply, ← mextDeriv_ofFunction_apply, hdg y hy, hθv]

/-- **The difference of two Liouville fields is Hamiltonian near a disc.** Let `σ` be a closed
two-form on `N`, `X` a smooth Liouville field of `σ` on `N`, and `X'` a smooth Liouville field, on
an open set `U` seen as a manifold, of the restriction of `σ` to `U`. Let `ι : F → N` be a smooth
embedding of a finite-dimensional real normed space whose disc `Δ = ι '' closedBall 0 1` lies in
`U`, with `X' = X` at the points of `Δ` and at the points of `U` in an open set `O`. Then there are
an open `V` with `Δ ⊆ V ⊆ U` and a function `K : N → ℝ`, smooth on `V`, with
`σ (X' - X, v) = dK (v)` on `V` (the convention of `SmoothTwoForm.IsHamiltonianVectorField`),
`K = 0` and `dK = 0` at the points of `Δ`, and `K = 0` on an open set containing `Δ ∩ O`. -/
theorem exists_eval₂_sub_eq_mvfderiv_opens_of_eq_image_closedBall [I.Boundaryless]
    [SecondCountableTopology N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {σ : SmoothTwoForm I N}
    (hσ : σ.IsClosed) {X : (x : N) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hXσ : IsLiouvilleVectorField σ.val X) {U : Opens N} {X' : (x : U) → TangentSpace I x}
    (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hX'σ : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ).val X')
    {ι : F → N} (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) I ∞ ι)
    (hΔ : ι '' closedBall 0 1 ⊆ U)
    (hXΔ : ∀ x (hx : x ∈ ι '' closedBall 0 1), X' ⟨x, hΔ hx⟩ = X x) {O : Set N} (hO : IsOpen O)
    (hXO : ∀ x (hx : x ∈ U), x ∈ O → X' ⟨x, hx⟩ = X x) :
    ∃ V : Opens N, ∃ hVU : V ≤ U, ι '' closedBall 0 1 ⊆ V ∧ ∃ K : N → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ K V ∧ (∀ x ∈ ι '' closedBall 0 1, K x = 0 ∧ mvfderiv I K x = 0) ∧
      (∃ O' : Set N, IsOpen O' ∧ ι '' closedBall 0 1 ∩ O ⊆ O' ∧ ∀ x ∈ O', K x = 0) ∧
      ∀ x (hx : x ∈ V) (v : TangentSpace I x),
        SmoothBundleForm.eval₂ σ x (X' ⟨x, hVU hx⟩) v - SmoothBundleForm.eval₂ σ x (X x) v =
          mvfderiv I K x v := by
  -- A primitive `g` on `U`, near the disc, extended to `N`.
  obtain ⟨W, hW, hΔW, g, hgs, hg0, hdg⟩ :=
    exists_eval₂_sub_eq_mvfderiv_of_eq_image_closedBall_aux hσ hX hXσ hX' hX'σ hι hΔ hXΔ
  obtain ⟨V, hVU, hV, K, hK, hdK⟩ :=
    SmoothForm.exists_comp_subtypeVal_eq_and_eval₂_sub_eq_mvfderiv σ X X' hW hdg
  have hΔV : ι '' closedBall 0 1 ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact SetLike.mem_coe.1 (hV ▸ ⟨_, hΔW z hz, rfl⟩)
  have hKV : ContMDiffOn I 𝓘(ℝ) ∞ K V := by
    intro x hx
    rw [hV] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have h : ContMDiffAt I 𝓘(ℝ) ∞ (fun x : U ↦ K x) y := by
      rw [show (fun x : U ↦ K x) = g from hK]; exact hgs y hy
    exact (contMDiffAt_subtype_iff.1 h).contMDiffWithinAt
  have hKΔ (x : N) (hx : x ∈ ι '' closedBall 0 1) : K x = 0 := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact (congrFun hK ⟨ι z, hΔ ⟨z, hz, rfl⟩⟩).trans (hg0 z hz)
  refine ⟨V, hVU, hΔV, K, hKV, fun x hx ↦ ⟨hKΔ x hx, ?_⟩, ?_, hdK⟩
  · exact ContinuousLinearMap.ext fun v ↦ by rw [← hdK x (hΔV hx) v, hXΔ x hx, sub_self, zero_apply]
  -- On `O`, `dK = 0`, so `K` is locally constant there, and vanishes near `Δ ∩ O`.
  refine ⟨{x | ∀ᶠ y in 𝓝 x, K y = 0}, isOpen_setOfPred_eventually_nhds, ?_,
    fun x hx ↦ hx.self_of_nhds⟩
  rintro p ⟨hpΔ, hpO⟩
  have hVO : IsOpen ((V : Set N) ∩ O) := V.isOpen.inter hO
  have h0 (y : N) (hy : y ∈ (V : Set N) ∩ O) : mfderiv I 𝓘(ℝ) K y = 0 :=
    mvfderiv_eq_zero_iff.1 <| ContinuousLinearMap.ext fun v ↦ by
      rw [← hdK y hy.1 v, hXO y (hVU hy.1) hy.2, sub_self, zero_apply]
  have hKd : MDifferentiableOn I 𝓘(ℝ) K ((V : Set N) ∩ O) :=
    (hKV.mono inter_subset_left).mdifferentiableOn (by simp)
  filter_upwards [hKd.eventuallyEq_const_of_mfderiv_eq_zero hVO h0 ⟨hΔV hpΔ, hpO⟩] with y hy
  rw [hy, hKΔ p hpΔ]

end LocalHamiltonian

end TauCeti.IsLiouvilleVectorField

end
