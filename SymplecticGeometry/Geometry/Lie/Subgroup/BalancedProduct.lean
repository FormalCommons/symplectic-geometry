/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
public import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
public import TauCeti.Geometry.Manifold.Submersion.Basic
import SymplecticGeometry.Geometry.Lie.Exponential.Derivative
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem
import TauCeti.Geometry.Lie.Subgroup.BalancedProduct.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Slice
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph

/-!
# The projection `G × Z → G ×_K Z`

Let `G` be a finite-dimensional real Lie group, `K` a closed subgroup with a Lie group structure
for which it acts smoothly on `G` by left multiplication, and `Z` a manifold on which `K` acts
smoothly. Tau Ceti's `TauCeti.Geometry.Lie.Subgroup.BalancedProduct` makes the balanced product
`G ×_K Z`, the quotient of `G × Z` by `h • (g, z) = (g h⁻¹, h • z)`, a smooth manifold
(`TauCeti.BalancedProduct.rightTranslationChartedSpace`) for which the projection
`π : (g, z) ↦ [g, z]` is a submersion. This file states that on `G × Z`, studies the lifts of
equivariant maps to `G ×_K Z`, and gives exponential coordinates near `[1, z]`.

Tau Ceti states its results for the quotient map of `K.RightTranslation × Z`, while the library
states them for `(g, z) ↦ [g, z]` on `G × Z`. The two are related by one equation: the projection
on `G × Z` is the quotient map after `Prod.map K.toRightTranslation id`. That map is a
diffeomorphism, the product of `Subgroup.RightTranslation.toRightTranslationDiffeomorph` with the
identity, so the projection is a submersion by Tau Ceti's `IsLocalDiffeomorph.isSubmersion_comp`.
Its differential follows from the chain rule and Tau Ceti's
`Subgroup.RightTranslation.mfderiv_toRightTranslation`. Neither step unfolds the type synonym
`K.RightTranslation`.

The balanced product is Hausdorff when `K` is closed and acts continuously on a Hausdorff `Z`
(Tau Ceti's `TauCeti.BalancedProduct.instT2SpaceRightTranslation`), and second countable when
`G` and `Z` are and `K` acts on `Z` by homeomorphisms
(`TauCeti.BalancedProduct.instSecondCountableTopologyRightTranslation`).

For a `K`-equivariant map `ι : Z → M` to a `G`-manifold, the lift `[g, z] ↦ g • ι z`
(`TauCeti.BalancedProduct.liftRightTranslation`) is smooth at `[g, z]` when `ι` is smooth at `z`:
this is the pointwise form of Tau Ceti's `TauCeti.BalancedProduct.contMDiff_liftRightTranslation`,
whose proof it follows; likewise it is differentiable at `[g, z]` when `ι` is differentiable at
`z`, by Tau Ceti's `TauCeti.mdifferentiableAt_smul_slice`. Composed with `dπ` at `(1, z)`, its
differential at `[1, z]` sends `(ξ, v)` to `ξ_M(ι z) + dι v`, by Tau Ceti's
`TauCeti.mfderiv_smul_slice_apply`.

At a point `z` fixed by `K`, `dπ` at `(1, z)` kills `(ξ, 0)` for every `ξ` whose one-parameter
subgroup lies in `K`, since the curve `t ↦ (exp (t ξ), z)` stays in the class `[1, z]`. So the
lift is a local diffeomorphism at `[1, z]` when its differential composed with `dπ` is onto and
vanishes only on such vectors `(ξ, 0)`: its own differential is then bijective, and the inverse
function theorem `TauCeti.isLocalDiffeomorphAt_of_bijective_mfderiv`
(`Geometry/Manifold/LocalDiffeomorph/Basic.lean`) applies. Since the
lift is `G`-equivariant, it is one at `[g, z]` when it is one at `[1, z]` (Tau Ceti's
`TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one`),
and the set of such `z` is open and `K`-invariant.

At a point `z` fixed by `K`, the balanced product has exponential coordinates near `[1, z]`: for
an injective linear map `j : C → Lie(G)` whose image is a complement of the Lie algebra of `K`,
the map `(w, p) ↦ [exp (j w), p]` from `C × Z` is a local diffeomorphism at `(0, z)`. It is `π`
after `(w, p) ↦ (exp (j w), p)`, whose differential at `(0, z)` is `(w, q) ↦ (j w, q)`, since
`w ↦ exp (j w)` has differential `j` at `0` (`hasMFDerivAt_mulInvariantExp_comp_zero`).
Followed by `dπ` at `(1, z)`, that differential is bijective: this is Tau Ceti's
`TauCeti.BalancedProduct.tangentEquivOfIsCompl`, the coordinates `(w, q) ↦ dπ (j w, q)` on the
tangent space at `[1, z]`. So the inverse function theorem applies again.

## Main results

* `Subgroup.RightTranslation.toRightTranslationDiffeomorph`: the identification of `G` with
  `K.RightTranslation`, as a diffeomorphism.
* `TauCeti.BalancedProduct.mk_toRightTranslation_eq_quotientMk_comp`: the projection on `G × Z`
  is Tau Ceti's quotient map of `K.RightTranslation × Z` after `K.toRightTranslation`.
* `TauCeti.BalancedProduct.surjective_mk_toRightTranslation`,
  `TauCeti.BalancedProduct.isSubmersion_mk_toRightTranslation`: on `G × Z`, the projection is a
  surjective smooth submersion.
* `TauCeti.BalancedProduct.mfderiv_mk_toRightTranslation`: its differential is that of Tau Ceti's
  quotient map.
* `TauCeti.BalancedProduct.contMDiffAt_liftRightTranslation`: the lift of an equivariant map is
  smooth at `[g, z]` when the map is smooth at `z`.
* `TauCeti.BalancedProduct.mdifferentiableAt_liftRightTranslation`: the lift is differentiable
  at `[g, z]` when the map is differentiable at `z`.
* `TauCeti.BalancedProduct.mfderiv_liftRightTranslation_mfderiv_quotientMk`: the differential of
  the lift at `[1, z]`, composed with `dπ`, is `(ξ, v) ↦ ξ_M(ι z) + dι v`.
* `TauCeti.BalancedProduct.mfderiv_quotientMk_apply_eq_zero_of_forall_mem`: at a `K`-fixed point,
  `dπ` kills the directions of `Lie(G)` whose one-parameter subgroups lie in `K`.
* `TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_mk_one`: the inverse
  function theorem for the lift at `[1, z]`, in terms of its differential composed with `dπ`.
* `TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_mk_one_smul_iff`,
  `TauCeti.BalancedProduct.isOpen_setOfPred_isLocalDiffeomorphAt_liftRightTranslation_mk_one`: where
  the lift is a local diffeomorphism.
* `TauCeti.BalancedProduct.isLocalDiffeomorphAt_mk_mulInvariantExp`: exponential coordinates
  `(w, p) ↦ [exp (j w), p]` near `[1, z]`, for `z` fixed by `K`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Chapter 21 (the quotient manifold theorem) and Chapter 20 (infinitesimal
  generators of Lie group actions).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Section 2.4.
-/

public section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace Subgroup.RightTranslation

variable {G : Type*} [Group G] {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  [TopologicalSpace G] [ChartedSpace H G] (K : Subgroup G) (n : ℕ∞ω)

/-- The identification `K.toRightTranslation` of `G` with its type synonym `K.RightTranslation`,
as a `C^n` diffeomorphism for the charts of `G` on both sides. -/
def toRightTranslationDiffeomorph : G ≃ₘ^n⟮I, I⟯ K.RightTranslation where
  toEquiv := K.toRightTranslation
  contMDiff_toFun := contMDiff_toRightTranslation n
  contMDiff_invFun := contMDiff_toRightTranslation_symm n

@[simp]
theorem toEquiv_toRightTranslationDiffeomorph :
    (toRightTranslationDiffeomorph I K n).toEquiv = K.toRightTranslation :=
  (rfl)

@[simp]
theorem coe_toRightTranslationDiffeomorph :
    ⇑(toRightTranslationDiffeomorph I K n) = K.toRightTranslation :=
  (rfl)

@[simp]
theorem coe_toRightTranslationDiffeomorph_symm :
    ⇑(toRightTranslationDiffeomorph I K n).symm = K.toRightTranslation.symm :=
  (rfl)

end Subgroup.RightTranslation

namespace TauCeti.BalancedProduct

variable {G : Type*} [Group G] {K : Subgroup G} {Z : Type*} [MulAction K Z]

/-- The projection `(g, z) ↦ [g, z]` from `G × Z` onto the balanced product `G ×_K Z` is
surjective. -/
theorem surjective_mk_toRightTranslation :
    Surjective fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2 :=
  fun y ↦ induction_on_toRightTranslation y fun g z ↦ ⟨(g, z), rfl⟩

/-- At a point `z` fixed by `K`, each `k ∈ K` fixes the class `[1, z]` of `G ×_K Z`:
`k • [1, z] = [1, k • z] = [1, z]`. -/
theorem smul_mk_toRightTranslation_one {z : Z} (hz : ∀ k : K, k • z = z) (k : K) :
    (k : G) • mk K (K.toRightTranslation 1) z = mk K (K.toRightTranslation 1) z := by
  rw [← mk_toRightTranslation_one_smul, hz]

/-- The projection `(g, z) ↦ [g, z]` from `G × Z` onto `G ×_K Z` is Tau Ceti's quotient map of
`K.RightTranslation × Z` after `K.toRightTranslation` on the first factor. -/
theorem mk_toRightTranslation_eq_quotientMk_comp :
    (fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2) =
      Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) ∘
        Prod.map K.toRightTranslation id :=
  rfl

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [IsClosed (K : Set G)]
  {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z]
  [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [T2Space Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [ContMDiffSMul 𝓘(ℝ, F) IZ ∞ K Z]

/-- The projection `(g, z) ↦ [g, z]` from `G × Z` onto the balanced product `G ×_K Z` is a smooth
submersion. -/
theorem isSubmersion_mk_toRightTranslation :
    letI := rightTranslationChartedSpace K Z I IZ F
    IsSubmersion (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) ∞
      (fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have hT := ((Subgroup.RightTranslation.toRightTranslationDiffeomorph I K ∞).prodCongr
    (Diffeomorph.refl IZ Z ∞)).isLocalDiffeomorph
  rw [Diffeomorph.coe_prodCongr, Subgroup.RightTranslation.coe_toRightTranslationDiffeomorph,
    Diffeomorph.coe_refl] at hT
  rw [mk_toRightTranslation_eq_quotientMk_comp]
  exact IsLocalDiffeomorph.isSubmersion_comp hT isSubmersion_quotientMk_rightTranslation

/-- The differential of the projection `(g, z) ↦ [g, z]` from `G × Z` at `(g, z)` is that of
Tau Ceti's quotient map of `K.RightTranslation × Z` at `(K.toRightTranslation g, z)`. -/
theorem mfderiv_mk_toRightTranslation (g : G) (z : Z) :
    letI := rightTranslationChartedSpace K Z I IZ F
    mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2) (g, z) =
      mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
        (K.toRightTranslation g, z) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have hq := (isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
    (F := F)).contMDiff.mdifferentiableAt (x := (K.toRightTranslation g, z)) (by simp)
  have hT : MDifferentiableAt I I K.toRightTranslation g :=
    (Subgroup.RightTranslation.contMDiff_toRightTranslation 1).mdifferentiableAt one_ne_zero
  ext v
  rw [mk_toRightTranslation_eq_quotientMk_comp,
    mfderiv_comp_apply (g, z) hq (hT.prodMap mdifferentiableAt_id), mfderiv_prodMap hT
      mdifferentiableAt_id]
  -- The differential of `Prod.map K.toRightTranslation id` acts on each factor, where both
  -- differentials are the identity.
  exact congrArg _ (Prod.ext (Subgroup.RightTranslation.mfderiv_toRightTranslation g v.1)
    (DFunLike.congr_fun (mfderiv_id (I := IZ) (x := z)) v.2))

section Lift

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction G M] {ι : Z →ₑ[((↑) : K → G)] M} {z : Z}

/-- **The action map to a `G`-manifold is smooth at `[g, z]`** when the `K`-equivariant map `ι`
is smooth at `z`. -/
theorem contMDiffAt_liftRightTranslation [ContMDiffSMul I IM ∞ G M]
    (hι : ContMDiffAt IZ IM ∞ ι z) (g : G) :
    letI := rightTranslationChartedSpace K Z I IZ F
    ContMDiffAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞ (liftRightTranslation ι)
      (mk K (K.toRightTranslation g) z) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have hπ := (isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
    (F := F)).isSubmersionAt (K.toRightTranslation g, z)
  refine (hπ.contMDiffAt_comp_iff le_rfl).1 ?_
  rw [liftRightTranslation_comp_quotientMk]
  exact ((Subgroup.RightTranslation.contMDiff_toRightTranslation_symm (I := I) ∞).comp
    (contMDiff_fst (J := IZ) (N := Z))).contMDiffAt.smul (hι.comp _ contMDiffAt_snd)

/-- **The action map to a `G`-manifold is differentiable at `[g, z]`** when the `K`-equivariant
map `ι` is differentiable at `z`. -/
theorem mdifferentiableAt_liftRightTranslation [ContMDiffSMul I IM 1 G M]
    (hι : MDifferentiableAt IZ IM ι z) (g : G) :
    letI := rightTranslationChartedSpace K Z I IZ F
    MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM (liftRightTranslation ι)
      (mk K (K.toRightTranslation g) z) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have hπ := (isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
    (F := F)).isSubmersionAt (K.toRightTranslation g, z)
  refine (hπ.mdifferentiableAt_comp_iff (by simp)).1 ?_
  rw [liftRightTranslation_comp_quotientMk]
  exact mdifferentiableAt_smul_slice (G := G) (I := I) (σ := ι) hι g

/-- **The differential of the action map at `[1, z]`.** Composed with the differential at
`(1, z)` of the projection `π : G × Z → G ×_K Z`, the differential at `[1, z]` of the map
`[g, z] ↦ g • ι z` sends `(ξ, v)` to `ξ_M(ι z) + dι v`, when `ι` is differentiable at `z`. -/
theorem mfderiv_liftRightTranslation_mfderiv_quotientMk [ContMDiffSMul I IM 1 G M]
    (hι : MDifferentiableAt IZ IM ι z) (ξ : GroupLieAlgebra I G) (v : TangentSpace IZ z) :
    letI := rightTranslationChartedSpace K Z I IZ F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM (liftRightTranslation ι)
        (Quotient.mk _ (K.toRightTranslation 1, z))
        (mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
          (K.toRightTranslation 1, z) (ξ, v)) =
      fundamentalVectorField IM ξ (ι z) + mfderiv IZ IM ι z v := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have hπ := (isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
    (F := F)).contMDiff.mdifferentiableAt (x := (K.toRightTranslation 1, z)) (by simp)
  have hΦ : MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM
      (liftRightTranslation ι) (Quotient.mk _ (K.toRightTranslation 1, z)) :=
    mdifferentiableAt_liftRightTranslation hι 1
  refine (mfderiv_comp_apply _ hΦ hπ _).symm.trans ?_
  rw [liftRightTranslation_comp_quotientMk]
  -- `K.RightTranslation` is `G` with the same charts, and `toRightTranslation` is the identity,
  -- so this is the differential of `(g, z) ↦ g • ι z` on `G × Z` at `(1, z)`.
  exact mfderiv_smul_slice_apply (σ := ι) hι ξ v

/-! ### Where the lift is a local diffeomorphism -/

variable (F) in
/-- **The projection is constant along directions of `K` at a fixed point.** If `z` is fixed by
`K` and the one-parameter subgroup `t ↦ exp (t ξ)` of `ξ ∈ Lie(G)` lies in `K`, then the
differential at `(1, z)` of the projection `G × Z → G ×_K Z` vanishes on `(ξ, 0)`: the curve
`t ↦ (exp (t ξ), z)` stays in the class `[1, z]`. -/
theorem mfderiv_quotientMk_apply_eq_zero_of_forall_mem [T2Space G] (hz : ∀ k : K, k • z = z)
    {ξ : GroupLieAlgebra I G} (hξ : ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ K) :
    letI := rightTranslationChartedSpace K Z I IZ F
    mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
      (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
      (K.toRightTranslation 1, z) (ξ, 0) = 0 := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  -- The curve `γ t = (exp (t ξ), z)` in `G × Z`, with velocity `(ξ, 0)` at `0`.
  let γ : ℝ → K.RightTranslation × Z :=
    fun t ↦ (K.toRightTranslation (mulInvariantExp (I := I) (t • ξ)), z)
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod IZ) γ 0 (((1 : ℝ →L[ℝ] ℝ).smulRight ξ).prod 0) :=
    (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) ξ).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := IZ) z 0)
  -- It stays in the class `[1, z]`.
  have hconst : Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) ∘ γ =
      fun _ ↦ Quotient.mk _ (K.toRightTranslation 1, z) := by
    funext t
    simp only [comp_apply, γ]
    rw [quotientMk_eq_mk_toRightTranslation, quotientMk_eq_mk_toRightTranslation,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← one_mul (mulInvariantExp (t • ξ))]
    exact (mk_toRightTranslation_mul 1 ⟨_, hξ t⟩ z).trans (congrArg _ (hz _))
  have hγ0 : γ 0 = (K.toRightTranslation 1, z) := by
    simp only [γ, zero_smul, mulInvariantExp_zero]
  have h := TauCeti.mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const (J := 𝓘(ℝ, ℝ))
    (I := I.prod IZ) (K := 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)))
    (s := 0) (.of_eq hconst) (1 : ℝ)
  rw [hγ.mfderiv, hγ0] at h
  -- The velocity of `γ` applied to `1` is `(ξ, 0)`.
  convert h using 1
  exact congrArg _ (Prod.ext (one_smul ℝ ξ).symm rfl)

variable (F) in
/-- **The inverse function theorem for the lift at `[1, z]`.** Let `z` be fixed by `K`, and let the
`K`-equivariant map `ι` be smooth on an open neighbourhood of `z`. If the differential of the lift
`[g, z] ↦ g • ι z` at `[1, z]`, composed with that of the projection `π : G × Z → G ×_K Z` at
`(1, z)`, is onto, and vanishes at `(ξ, v)` only when `v = 0` and the one-parameter subgroup of `ξ`
lies in `K`, then the lift is a local diffeomorphism at `[1, z]`. -/
theorem isLocalDiffeomorphAt_liftRightTranslation_mk_one [T2Space G] [IsManifold IM ∞ M]
    [ContMDiffSMul I IM ∞ G M]
    {s : Set Z} (hs : IsOpen s) (hzs : z ∈ s) (hι : ContMDiffOn IZ IM ∞ ι s)
    (hz : ∀ k : K, k • z = z) :
    letI := rightTranslationChartedSpace K Z I IZ F
    (Surjective fun p : GroupLieAlgebra I G × TangentSpace IZ z ↦
      mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM (liftRightTranslation ι)
        (Quotient.mk _ (K.toRightTranslation 1, z))
        (mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
          (K.toRightTranslation 1, z) p)) →
    (∀ (ξ : GroupLieAlgebra I G) (v : TangentSpace IZ z),
      mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM (liftRightTranslation ι)
        (Quotient.mk _ (K.toRightTranslation 1, z))
        (mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
          (K.toRightTranslation 1, z) (ξ, v)) = 0 →
        (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ K) ∧ v = 0) →
    IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
      (liftRightTranslation ι) (Quotient.mk _ (K.toRightTranslation 1, z)) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  intro hsurj hker
  have := isManifold_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := IZ) (G := K) (M := Z) ∞
  have hπ := (isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
    (F := F)).surjective_mfderiv (by simp) (K.toRightTranslation 1, z)
  -- The lift is smooth on the open image of `G × s`.
  have hopen : IsOpen ((fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2) '' (univ ×ˢ s)) :=
    isOpenQuotientMap_mk_toRightTranslation.isOpenMap _ (isOpen_univ.prod hs)
  have hsmooth : ContMDiffOn 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
      (liftRightTranslation ι) ((fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2) ''
        (univ ×ˢ s)) := by
    rintro _ ⟨⟨g, z'⟩, ⟨-, hz'⟩, rfl⟩
    exact (contMDiffAt_liftRightTranslation (hι.contMDiffAt (hs.mem_nhds hz')) g).contMDiffWithinAt
  set A := mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM (liftRightTranslation ι)
    (Quotient.mk _ (K.toRightTranslation 1, z))
  have hAsurj : Surjective A := fun w ↦ by
    obtain ⟨p, hp⟩ := hsurj w
    exact ⟨_, hp⟩
  have hAinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun w hw ↦ ?_
    obtain ⟨⟨ξ, v⟩, rfl⟩ := hπ w
    obtain ⟨hξ, rfl⟩ := hker ξ v hw
    exact mfderiv_quotientMk_apply_eq_zero_of_forall_mem F hz hξ
  exact isLocalDiffeomorphAt_of_bijective_mfderiv hsmooth hopen
    ⟨(1, z), ⟨mem_univ _, hzs⟩, rfl⟩ BoundarylessManifold.isInteriorPoint (by simp)
    ⟨hAinj, hAsurj⟩

variable (F) in
/-- The points `z` at whose class `[1, z]` the lift is a local diffeomorphism are invariant
under `K`: the class `[1, k • z]` is `k • [1, z]`, and the lift is `G`-equivariant. -/
theorem isLocalDiffeomorphAt_liftRightTranslation_mk_one_smul_iff [ContMDiffSMul I IM ∞ G M]
    (k : K) (z : Z) :
    letI := rightTranslationChartedSpace K Z I IZ F
    IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
        (liftRightTranslation ι) (mk K (K.toRightTranslation 1) (k • z)) ↔
      IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
        (liftRightTranslation ι) (mk K (K.toRightTranslation 1) z) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one h (k⁻¹ : K)
    rwa [← mk_toRightTranslation_mul, Subgroup.coe_inv, inv_mul_cancel] at this
  · have := isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one h (k : G)
    rwa [mk_toRightTranslation_one_smul, smul_mk_toRightTranslation, mul_one]

variable (F) in
/-- The set of points `z` at whose class `[1, z]` the lift is a local diffeomorphism is open. -/
theorem isOpen_setOfPred_isLocalDiffeomorphAt_liftRightTranslation_mk_one :
    letI := rightTranslationChartedSpace K Z I IZ F
    IsOpen {z : Z | IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
      (liftRightTranslation ι) (mk K (K.toRightTranslation 1) z)} := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have hc : Continuous fun z : Z ↦ mk K (K.toRightTranslation 1) z :=
    continuous_quotient_mk'.curry_right
  exact (SymplecticGeometry.isOpen_setOfPred_isLocalDiffeomorphAt _ _ _ _).preimage hc

end Lift

/-! ### Exponential coordinates near `[1, z]` -/

section ExpCoordinates

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {j : C →L[ℝ] E} {z : Z}

variable (F) in
/-- **Exponential coordinates on the balanced product near `[1, z]`.** Let `z` be fixed by `K`,
and let `j : C → Lie(G)` be an injective linear map whose image is a complement of the Lie algebra
of `K` in `Lie(G)`. Then `(w, p) ↦ [exp (j w), p]` is a local diffeomorphism at `(0, z)` from
`C × Z` to `G ×_K Z`. -/
theorem isLocalDiffeomorphAt_mk_mulInvariantExp [T2Space G] (hj : Injective j)
    (hcompl : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range j.toLinearMap))
    (hz : ∀ k : K, k • z = z) :
    letI := rightTranslationChartedSpace K Z I IZ F
    IsLocalDiffeomorphAt (𝓘(ℝ, C).prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) ∞
      (fun p : C × Z ↦
        mk K (K.toRightTranslation (mulInvariantExp (I := I) (j p.1 : GroupLieAlgebra I G))) p.2)
      (0, z) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have := isManifold_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  have hπ := isSubmersion_mk_toRightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  have := FiniteDimensional.of_injective j.toLinearMap hj
  set π : G × Z → BalancedProduct K K.RightTranslation Z :=
    fun p ↦ mk K (K.toRightTranslation p.1) p.2
  -- The map is `π` after `φ : (w, p) ↦ (exp (j w), p)`, whose derivative at `(0, z)` is
  -- `(w, q) ↦ (j w, q)`.
  set φ : C × Z → G × Z :=
    fun p ↦ (mulInvariantExp (I := I) (G := G) (j p.1 : GroupLieAlgebra I G), p.2)
  have hφ : ContMDiff (𝓘(ℝ, C).prod IZ) (I.prod IZ) ∞ φ :=
    ((j.contDiff.contMDiff.mulInvariantExp (I := I) (G := G)).comp contMDiff_fst).prodMk
      contMDiff_snd
  have hφ0 : φ (0, z) = (1, z) := by
    simp only [φ, map_zero]
    exact congrArg (·, z) (mulInvariantExp_zero (I := I) (G := G))
  have hφd : HasMFDerivAt (𝓘(ℝ, C).prod IZ) (I.prod IZ) φ (0, z)
      (j.prodMap (ContinuousLinearMap.id ℝ EZ)) := by
    rw [ContinuousLinearMap.prodMap, ContinuousLinearMap.id_comp]
    exact ((hasMFDerivAt_mulInvariantExp_comp_zero (I := I) (G := G) j).comp (0, z)
      (hasMFDerivAt_fst (I := 𝓘(ℝ, C)) (I' := IZ) (0, z))).prodMk
      (hasMFDerivAt_snd (I := 𝓘(ℝ, C)) (I' := IZ) (0, z))
  set P := mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) π (1, z)
  have hπd : HasMFDerivAt (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) π
      (φ (0, z)) P := by
    rw [hφ0]
    exact (hπ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  -- The derivative `(w, q) ↦ (j w, q)` of `φ`, followed by `P`, is bijective: it is Tau Ceti's
  -- tangent coordinates `tangentEquivOfIsCompl` at the fixed point `z`.
  have hbij : Bijective (P.comp (j.prodMap (ContinuousLinearMap.id ℝ EZ))) := by
    have hP : P = mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
        (K.toRightTranslation 1, z) := mfderiv_mk_toRightTranslation 1 z
    rw [hP]
    -- `tangentEquivOfIsCompl_apply` gives `dq (j w, q)`, the value of the composite at `(w, q)`.
    exact (congrArg Bijective (funext (tangentEquivOfIsCompl_apply (F := F) (IZ := IZ) hz hj
      hcompl))).mp (tangentEquivOfIsCompl F (IZ := IZ) hz (φ := j.toLinearMap) hj hcompl).bijective
  -- `hbij` is about `P` on the tangent space at `(1, z)`, the chain rule about the tangent space
  -- at `φ (0, z)`; both are `E × EZ` by definition, so `exact` closes the goal.
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (f := π ∘ φ)
    (hπ.contMDiff.comp hφ).contMDiffOn isOpen_univ (mem_univ _)
    BoundarylessManifold.isInteriorPoint (by simp)
    (by rw [(hπd.comp (0, z) hφd).mfderiv]; exact hbij)

end ExpCoordinates

end TauCeti.BalancedProduct

end
