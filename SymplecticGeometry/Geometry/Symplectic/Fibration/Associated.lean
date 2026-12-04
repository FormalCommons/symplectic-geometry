/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.FixedPoint
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Principal
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.Connection.Circle
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.LocalSection
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.RestrictsTo
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.ContMDiff
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Dual
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.FunSMul
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Leibniz
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Chart
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Equivariant
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Commutative
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Topology.FiberBundle.Circle

/-!
# Weinstein's form on `P × F` and its descent to `P ×_G F`

Let `P` be a smooth principal `G`-bundle over `B` with a connection form `A`, and let `G` act on
the left on a manifold `F` with a closed invariant two-form `σ` and a moment map `μ : F → 𝔤*`, in
the sign convention `⟨dμ, ξ⟩ = -ι_{X_ξ} σ` (so that `-μ` is a moment map in Tau Ceti's sense,
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). On the product `P × F`, pairing `μ` with `A`
gives a real one-form `⟨μ, A⟩`, and **Weinstein's form** is the closed two-form

  `σ + d ⟨μ, A⟩`,

where `σ` stands for its pull-back along the projection to `F`. It is invariant under the diagonal
action `(x, v) ↦ (x · g, g⁻¹ • v)` of `G`, the action whose orbits are the fibres of the quotient
map `P × F → P ×_G F` (`TauCeti.AssociatedBundle.chartedMk`), and it vanishes on the vectors
`(x ξ, -X_ξ(v))` that span the kernel of the derivative of that map. These are the two hypotheses
of the descent theorem `TauCeti.AssociatedBundle.existsUnique_mpullback_chartedMk_eq`, so
Weinstein's form is the pull-back of a unique closed two-form on `P ×_G F`, which restricts to `σ`
on every fibre: this is Weinstein's construction.

## Main definitions

* `SymplecticGeometry.momentMapCLM μ hμs`: a map `μ : F → 𝔤*` with smooth components, as a smooth
  map to the continuous dual `𝔤 →L[ℝ] ℝ`.
* `SymplecticGeometry.momentPairing μ hμs A`: the one-form `⟨μ, A⟩` on `P × F`, the paired wedge
  of the zero-form `μ` with the pull-back of `A`, along the evaluation of `𝔤 →L[ℝ] ℝ` on `𝔤`.
* `SymplecticGeometry.weinsteinForm σ μ hμs A`: the two-form `σ + d ⟨μ, A⟩` on `P × F`.
* `SymplecticGeometry.associatedForm σ hμ hσG hA`: the two-form on `P ×_G F` whose pull-back
  to `P × F` is Weinstein's form.
* `SymplecticGeometry.circleMomentFunction hμ` and `SymplecticGeometry.associatedMomentFunction`:
  for `G = Circle`, the function `v ↦ μ(v)(ξ₀)` on `F`, `ξ₀` being
  `SymplecticGeometry.circleLieGenerator`, and the function `μ̃ : [x, v] ↦ μ(v)(ξ₀)` that it
  induces on `P ×_G F`.

## Main results

* `SymplecticGeometry.momentPairing_apply`: `⟨μ, A⟩_{(x, v)}(a, b) = μ(v)(A_x a)`.
* `SymplecticGeometry.mextDerivₗ_momentPairing_apply`: `d ⟨μ, A⟩` on two tangent vectors, by the
  Leibniz rule.
* `SymplecticGeometry.mextDerivₗ_momentPairing_apply_eq_zero`: `d ⟨μ, A⟩` vanishes where `μ`
  vanishes to second order.
* `SymplecticGeometry.mpullback_prodMap_id_momentPairing`: `⟨μ, A⟩` pulls back along `id × g`
  to `⟨μ ∘ g, A⟩`.
* `SymplecticGeometry.weinsteinForm_apply`: Weinstein's form in terms of the curvature `F_A`,
  `σ(b₁ + X_{A a₁}, b₂ + X_{A a₂}) + ⟨μ, F_A(a₁, a₂)⟩`.
* `SymplecticGeometry.isClosed_weinsteinForm`: Weinstein's form is closed.
* `SymplecticGeometry.mpullback_prodMk_weinsteinForm_eq_zero`: Weinstein's form pulls back to
  zero along `x ↦ (x, v₀)` when `μ` vanishes at `v₀`.
* `SymplecticGeometry.mpullback_smul_momentPairing`: `⟨μ, A⟩` is invariant under the diagonal
  action when `A` is equivariant and `μ` is coadjoint-equivariant.
* `SymplecticGeometry.mpullback_smul_weinsteinForm`: Weinstein's form is invariant under the
  diagonal action of `G`.
* `SymplecticGeometry.weinsteinForm_apply_eq_zero_of_fundamental`: Weinstein's form vanishes on
  the fundamental vectors `(x ξ, -X_ξ(v))` of the diagonal action.
* `SymplecticGeometry.mpullback_chartedMk_associatedForm`,
  `SymplecticGeometry.isClosed_associatedForm`, `SymplecticGeometry.mpullback_associatedForm_fiber`:
  the associated form pulls back to Weinstein's form, is closed, and pulls back to `σ` along each
  fibre inclusion `v ↦ [x, v]`.
* `SymplecticGeometry.eq_associatedForm_iff`: the associated form is the only two-form on
  `P ×_G F` whose pull-back to `P × F` is Weinstein's form.
* `SymplecticGeometry.restrictsTo_associatedForm`: the associated form restricts to `σ` along the
  atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas`: it pulls back to `σ` along the fibre
  inclusion of each chart over each point of its base set, which is `v ↦ [x, g⁻¹ • v]` for some
  `x` and `g`.
* `SymplecticGeometry.mpullback_chartedMk_left_associatedForm`,
  `SymplecticGeometry.mpullback_proj_mpullback_fixedPointSection_associatedForm`: for a point `v₀`
  fixed by `G`, the associated form pulls back along `x ↦ [x, v₀]`, and along the projection of
  `P` followed by the section `b ↦ [p, v₀]`, to `μ(v₀)(F_A)`.
* `SymplecticGeometry.IsCircleConnectionForm.mpullback_fixedPointSection_associatedForm`: for
  `G = Circle` and a circle connection form `α`, the associated form pulls back along the section
  through `v₀` to `μ(v₀)(ξ₀)` times the curvature of `α` on the base, `ξ₀` being
  `SymplecticGeometry.circleLieGenerator`.
* `SymplecticGeometry.associatedForm_trivAt_symm_apply` and
  `SymplecticGeometry.associatedForm_apply_mfderiv_symm`: through the chart at `b` of the atlas
  `TauCeti.ManifoldTotalSpace.mapFiberAtlas`, whose inverse is `(b', u) ↦ [s b', u]` for the
  preferred local section `s` of `P` at `b`, the associated form at `(b', u)` on two vectors
  `(a, w)` is Weinstein's form at `(s b', u)` on `(ds a, w)`.
* `SymplecticGeometry.IsCircleConnectionForm.associatedForm_trivAt_symm_apply` and
  `SymplecticGeometry.IsCircleConnectionForm.associatedForm_apply_mfderiv_symm`: for `G = Circle`
  and a circle connection form `α`, the same value is
  `σ_u (w₁ + α(ds a₁) X_{ξ₀}(u), w₂ + α(ds a₂) X_{ξ₀}(u)) + μ(u)(ξ₀) F_α(a₁, a₂)`.
* `SymplecticGeometry.exists_isClosed_mpullback_eq_weinsteinForm`: Weinstein's construction.
* `SymplecticGeometry.IsCircleConnectionForm.weinsteinForm_apply`: for `G = Circle` and a circle
  connection form `α`, Weinstein's form at `(x, v)` is `σ_v` pulled back by
  `(a, b) ↦ b + α(a) X_{ξ₀}(v)`, plus `μ(v)(ξ₀)` times the curvature of `α`.
* `SymplecticGeometry.restrictsTo_funSMulₗ_associatedForm`: for `G = Circle`, `μ̃` times the
  associated form restricts on the fibres of the atlas to `v ↦ μ(v)(ξ₀)` times `σ`.
* `SymplecticGeometry.IsCircleConnectionForm.wedge_weinsteinForm_self` and
  `SymplecticGeometry.IsCircleConnectionForm.wedge_associatedForm_self`: for a circle connection
  form `α` and a base and a fibre of dimension at most `3`, the square of Weinstein's form is
  `2 (μ_{ξ₀} W) ∧ F_α`, and that of the associated form `Θ` is `Θ ∧ Θ = 2 (μ̃ Θ) ∧ π^* F_α`,
  `F_α` being the curvature of `α` and `π` the projection of `P ×_G F`.

## Implementation notes

The definitions take the smoothness of the components of `μ` as the argument `hμs`, which is all
they need; the theorems take it as an implicit argument, so that it is never asked for beside the
moment map hypothesis, from which it follows
(`TauCeti.SmoothTwoForm.IsMomentMap.contMDiff_of_neg`). The pairing turns `μ` into a map to
`𝔤 →L[ℝ] ℝ`, which is smooth since `𝔤` is finite-dimensional
(`SymplecticGeometry.contMDiff_toContinuousLinearMap_of_contMDiff_apply`).
Closedness needs only that `σ` is closed; invariance needs the
equivariance of `A` and of `μ`, and the invariance of `σ`, which Tau Ceti's moment maps
do not include. The expression in terms of the curvature (`weinsteinForm_apply`) needs only the
moment map condition and its infinitesimal equivariance, `σ(X_ξ, X_η) = -μ(⁅ξ, η⁆)`, which
Tau Ceti derives from equivariance
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_eq_zero`), read on fundamental
vector fields in `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.eval₂_fundamentalVectorField`.
The connection form takes its values in the model space `EG` of `G`, which is `𝔤` by definition,
and the moment map is paired with it through `momentMapCLM`, with values in `EG →L[ℝ] ℝ`.

The associated form is Tau Ceti's descent `TauCeti.SmoothForm.descendedForm` of Weinstein's form
along the quotient map, a surjective submersion
(`TauCeti.AssociatedBundle.isSubmersion_chartedMk`). Its statements take the smoothness of the
associated bundle as an instance argument, since smooth forms on `P ×_G F` need it; it holds by
`TauCeti.AssociatedBundle.contMDiffFiberBundle`, which is not an instance. Neither `F` nor `G`
need be compact, and `σ` need not be nondegenerate.

The identity `Θ ∧ Θ = 2 (μ̃ Θ) ∧ π^* F_α` is proved on `P × F`, where pull-back along the
quotient map is injective. There Weinstein's form is `a + μ_{ξ₀} F_α` by
`IsCircleConnectionForm.weinsteinForm_apply`, where `a` is `σ` pulled back pointwise by the map
`(a', b) ↦ b + α(a') X_{ξ₀}(v)` to the tangent space of `F`; so `a ∧ a` and `F_α ∧ F_α`
vanish as `4`-forms pulled back from spaces of dimension at most `3`, and the two even forms
`a` and `F_α` commute.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3
  (Theorem 6.3.3 and equations (6.3.1)–(6.3.3)). The book's `μ` is the negative of the one in
  this file, which is why its version (6.3.3) of Weinstein's form is `σ - d ⟨μ, A⟩`.
* [A. Weinstein, *A universal phase space for particles in Yang–Mills fields*][Weinstein1978].
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti TauCeti.Lie
open TauCeti.PrincipalBundle (IsConnectionForm preferredSection
  mdifferentiableAt_preferredSection_of_mem_baseSet)
open scoped Manifold ContDiff Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]

/-! ### The pairing of the moment map with the connection form -/

/-- A map `μ : F → 𝔤*` with smooth components, as a smooth map to the continuous dual
`EG →L[ℝ] ℝ` of the model space `EG`, which is `𝔤` by definition: it is finite-dimensional, so
every linear form on it is continuous. -/
def momentMapCLM (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ) :
    C^∞⟮IF, F; 𝓘(ℝ, EG →L[ℝ] ℝ), EG →L[ℝ] ℝ⟯ where
  val v := LinearMap.toContinuousLinearMap (μ v)
  property := contMDiff_toContinuousLinearMap_of_contMDiff_apply hμs

@[simp]
theorem momentMapCLM_apply (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ) (v : F) (ξ : EG) :
    momentMapCLM μ hμs v ξ = μ v ξ :=
  (rfl)

variable [IsManifold IF ∞ F] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- The **pairing** `⟨μ, A⟩` of a map `μ : F → 𝔤*` with smooth components and a `𝔤`-valued
one-form `A` on the total space of `P`: the real one-form on `P × F` whose value at `(x, v)` on a
tangent vector `(a, b)` is `μ(v)(A_x a)` (`momentPairing_apply`). It is the paired wedge, along
the evaluation of `EG →L[ℝ] ℝ` on `EG`, of the zero-form `(x, v) ↦ μ(v)` with the pull-back of `A`
along the first projection. -/
def momentPairing (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    SmoothForm ((IB.prod IG).prod IF) (ManifoldTotalSpace G P × F) ℝ 1 :=
  SmoothForm.wedgeWith (ContinuousLinearMap.id ℝ (EG →L[ℝ] ℝ))
    (SmoothForm.mpullback Prod.snd contMDiff_snd (SmoothForm.ofFunction (momentMapCLM μ hμs)))
    (SmoothForm.mpullback Prod.fst contMDiff_fst A)

theorem momentPairing_def (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    momentPairing μ hμs A =
      SmoothForm.wedgeWith (ContinuousLinearMap.id ℝ (EG →L[ℝ] ℝ))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (SmoothForm.ofFunction (momentMapCLM μ hμs)))
        (SmoothForm.mpullback Prod.fst contMDiff_fst A) :=
  (rfl)

/-- The pairing `⟨μ, A⟩` at `(x, v)` on a tangent vector `(a, b)` is `μ(v)(A_x a)`. -/
theorem momentPairing_apply (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (p : ManifoldTotalSpace G P × F) (w : TangentSpace ((IB.prod IG).prod IF) p) :
    (momentPairing μ hμs A).val p ![w] = μ p.2 (A.val p.1 ![w.1]) := by
  rw [momentPairing_def, SmoothForm.wedgeWith_flip, SmoothForm.wedgeWith_apply_zero_right]
  simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, Fin.cast_refl, Function.comp_id, SmoothForm.mpullback_apply_one,
    TauCeti.mfderiv_fst_apply]
  -- In a single call `mpullback_apply` would fire first and leave `mpullback_apply_one` unused.
  simp only [SmoothForm.mpullback_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    momentMapCLM_apply]

/-- The exterior derivative of the pairing, `d ⟨μ, A⟩ = ⟨dμ ∧ A⟩ + ⟨μ, dA⟩`, on two tangent
vectors `w₁ = (a₁, b₁)` and `w₂ = (a₂, b₂)` at `(x, v)`:
`dμ(b₁)(A_x a₂) - dμ(b₂)(A_x a₁) + μ(v)(dA_x(a₁, a₂))`, where `dμ(b)(ξ)` is the derivative along
`b` of the component `μ_ξ`. -/
theorem mextDerivₗ_momentPairing_apply (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (p : ManifoldTotalSpace G P × F) (w₁ w₂ : TangentSpace ((IB.prod IG).prod IF) p) :
    (mextDerivₗ ((IB.prod IG).prod IF) 1 (momentPairing μ hμs A)).val p ![w₁, w₂] =
      mvfderiv IF (fun v ↦ μ v (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₂).1])) p.2
          (Manifold.tangentSpaceProdEquiv p w₁).2 -
        mvfderiv IF (fun v ↦ μ v (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₁).1])) p.2
          (Manifold.tangentSpaceProdEquiv p w₂).2 +
        μ p.2 (mextDeriv A.val p.1
          ![(Manifold.tangentSpaceProdEquiv p w₁).1, (Manifold.tangentSpaceProdEquiv p w₂).1]) := by
  have h₁ (w : TangentSpace ((IB.prod IG).prod IF) p) :
      (fun i ↦ (Manifold.tangentSpaceProdEquiv p (![w] i)).1) =
        ![(Manifold.tangentSpaceProdEquiv p w).1] :=
    (FinVec.etaExpand_eq _).symm
  have h₂ : (fun i ↦ (Manifold.tangentSpaceProdEquiv p (![w₁, w₂] i)).1) =
      ![(Manifold.tangentSpaceProdEquiv p w₁).1, (Manifold.tangentSpaceProdEquiv p w₂).1] :=
    (FinVec.etaExpand_eq _).symm
  have hd : MDifferentiableAt IF 𝓘(ℝ, EG →L[ℝ] ℝ) (momentMapCLM μ hμs) p.2 :=
    (momentMapCLM μ hμs).contMDiff.mdifferentiableAt (by simp)
  rw [momentPairing_def, mextDerivₗ_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_zero_one_apply, ← mextDerivₗ_apply, ← mextDerivₗ_apply,
    SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mpullback]
  simp only [ContinuousLinearMap.id_apply, SmoothForm.mpullback_fst_apply,
    SmoothForm.mpullback_snd_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    mextDeriv_ofFunction, RoughForm.ofFunction_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero, h₁, h₂]
  rw [← mvfderiv_clm_apply_const hd, ← mvfderiv_clm_apply_const hd]
  simp only [momentMapCLM_apply]

/-- The exterior derivative `d ⟨μ, A⟩` vanishes at a point `(x, v)` where `μ` vanishes to second
order: where `μ(v) = 0` and the derivative at `v` of every component `μ_ξ` is zero. -/
theorem mextDerivₗ_momentPairing_apply_eq_zero (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) {p : ManifoldTotalSpace G P × F}
    (hμ : μ p.2 = 0) (hdμ : ∀ ξ, mvfderiv IF (fun v ↦ μ v ξ) p.2 = 0)
    (w₁ w₂ : TangentSpace ((IB.prod IG).prod IF) p) :
    (mextDerivₗ ((IB.prod IG).prod IF) 1 (momentPairing μ hμs A)).val p ![w₁, w₂] = 0 := by
  rw [mextDerivₗ_momentPairing_apply, hdμ (A.val p.1 _), hdμ (A.val p.1 _)]
  simp only [zero_apply, sub_self, zero_add]
  exact (DFunLike.congr_fun hμ _).trans (LinearMap.zero_apply _)

/-- **Naturality of the pairing in the fibre**: pulling `⟨μ, A⟩` back along `id × g`, for a
smooth map `g : F' → F`, gives the pairing `⟨μ ∘ g, A⟩` on `P × F'`. -/
theorem mpullback_prodMap_id_momentPairing {EF' HF' F' : Type*} [NormedAddCommGroup EF']
    [NormedSpace ℝ EF'] [TopologicalSpace HF'] {IF' : ModelWithCorners ℝ EF' HF'}
    [TopologicalSpace F'] [ChartedSpace HF' F'] [IsManifold IF' ∞ F'] {g : F' → F}
    (hg : ContMDiff IF' IF ∞ g) (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    SmoothForm.mpullback (Prod.map id g) (contMDiff_id.prodMap hg) (momentPairing μ hμs A) =
      momentPairing (μ ∘ g) (fun ξ ↦ (hμs ξ).comp hg) A := by
  refine SmoothBundleForm.ext_eval₁ fun p w ↦ ?_
  rw [SmoothForm.mpullback_apply_one, momentPairing_apply, momentPairing_apply,
    mfderiv_prodMap_apply_fst (hg.mdifferentiableAt (by simp))]
  -- The derivative of `id` is the identity, but `ContinuousLinearMap.id_apply` cannot be
  -- rewritten here: its domain is the model space, the tangent space only by definition.
  exact congrArg (fun a ↦ μ (g p.2) (A.val p.1 ![a])) (DFunLike.congr_fun mfderiv_id w.1)

/-! ### Weinstein's form -/

/-- **Weinstein's form** `σ + d ⟨μ, A⟩` on `P × F`, for a two-form `σ` on `F`, a map `μ : F → 𝔤*`
with smooth components and a `𝔤`-valued one-form `A` on the total space of `P`; here `σ` stands
for its pull-back along the projection to `F`. -/
def weinsteinForm (σ : SmoothTwoForm IF F) (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    SmoothForm ((IB.prod IG).prod IF) (ManifoldTotalSpace G P × F) ℝ 2 :=
  SmoothForm.mpullback Prod.snd contMDiff_snd σ +
    mextDerivₗ ((IB.prod IG).prod IF) 1 (momentPairing μ hμs A)

theorem weinsteinForm_def (σ : SmoothTwoForm IF F)
    (μ : F → Module.Dual ℝ (GroupLieAlgebra IG G))
    (hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    weinsteinForm σ μ hμs A =
      SmoothForm.mpullback Prod.snd contMDiff_snd σ +
        mextDerivₗ ((IB.prod IG).prod IF) 1 (momentPairing μ hμs A) :=
  (rfl)

/-- **Weinstein's form in terms of the curvature.** For a moment map `μ` of an action of `G` on
`F`, in the sign convention where `-μ` is a moment map in Tau Ceti's sense, Weinstein's form at
`(x, v)` on two tangent vectors `(a₁, b₁)` and `(a₂, b₂)` is
`σ_v(b₁ + X_{A a₁}(v), b₂ + X_{A a₂}(v)) + μ(v)(F_A(a₁, a₂))`, where `X_ξ` is the fundamental
vector field of `ξ` on `F` and `F_A` the curvature of `A`. -/
theorem weinsteinForm_apply [CompleteSpace EF] [MulAction G F] [ContMDiffSMul IG IF ∞ G F]
    {σ : SmoothTwoForm IF F} {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v) {hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ}
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (p : ManifoldTotalSpace G P × F) (w₁ w₂ : TangentSpace ((IB.prod IG).prod IF) p) :
    (weinsteinForm σ μ hμs A).val p ![w₁, w₂] =
      σ.val p.2 ![(Manifold.tangentSpaceProdEquiv p w₁).2 +
            fundamentalVectorField (I := IG) (G := G) IF
              (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₁).1]) p.2,
          (Manifold.tangentSpaceProdEquiv p w₂).2 +
            fundamentalVectorField (I := IG) (G := G) IF
              (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₂).1]) p.2] +
        μ p.2 ((gaugeCurvature (GroupLieAlgebra.bracketL IG G) A).val p.1
          ![(Manifold.tangentSpaceProdEquiv p w₁).1, (Manifold.tangentSpaceProdEquiv p w₂).1]) := by
  -- Infinitesimal equivariance: `σ(X_ξ, X_η) = -μ(⁅ξ, η⁆)`.
  have hc := hμ.eval₂_fundamentalVectorField p.2
    (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₁).1])
    (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₂).1])
  simp only [LinearMap.neg_apply] at hc
  rw [weinsteinForm_def, SmoothBundleForm.add_apply, ContinuousAlternatingMap.add_apply,
    mextDerivₗ_momentPairing_apply,
    gaugeCurvature_val _ (fun a b ↦ GroupLieAlgebra.bracketL_swap b a)]
  -- `μ p.2` is linear on `𝔤`, not on the model space `EG` where the values of `A` lie: split the
  -- sum through `momentMapCLM`, which is linear on `EG`.
  simp only [← momentMapCLM_apply μ hμs]
  rw [map_add]
  simp only [momentMapCLM_apply]
  rw [hμ.toIsMomentMap.mvfderiv_apply_of_neg (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₂).1]),
    hμ.toIsMomentMap.mvfderiv_apply_of_neg (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₁).1]),
    GroupLieAlgebra.bracketL_apply (I := IG) (G := G)
      (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₁).1])
      (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₂).1]),
    tangentSpaceCastModel_apply, tangentSpaceCastModel_symm_apply, tangentSpaceCastModel_symm_apply,
    InfinitesimalAction.fundamental_apply (I' := IF) (M := F)
      (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₁).1]),
    InfinitesimalAction.fundamental_apply (I' := IF) (M := F)
      (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₂).1]),
    ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    SmoothForm.eval₂_mpullback_snd, SmoothBundleForm.eval₂_add_left,
    SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_add_right, hc,
    SmoothBundleForm.eval₂_swap σ p.2 (fundamentalVectorField (I := IG) (G := G) IF
      (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₁).1]) p.2)
      (Manifold.tangentSpaceProdEquiv p w₂).2,
    SmoothBundleForm.eval₂_swap σ p.2 (fundamentalVectorField (I := IG) (G := G) IF
      (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₂).1]) p.2)
      (Manifold.tangentSpaceProdEquiv p w₁).2]
  ring

/-- **Weinstein's form is closed** when `σ` is. -/
theorem isClosed_weinsteinForm {σ : SmoothTwoForm IF F} (hσ : σ.IsClosed)
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} {hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ}
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    (weinsteinForm σ μ hμs A).IsClosed :=
  (hσ.mpullback Prod.snd contMDiff_snd).add (SmoothForm.isClosed_mextDerivₗ _)

/-- **Weinstein's form vanishes along a zero of the moment map**: at a point `v₀` of `F` where
`μ` vanishes, the pull-back of Weinstein's form along `x ↦ (x, v₀)` is zero. -/
theorem mpullback_prodMk_weinsteinForm_eq_zero {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} {hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ}
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) {v₀ : F} (hμ₀ : μ v₀ = 0) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ (x, v₀))
        (contMDiff_id.prodMk contMDiff_const) (weinsteinForm σ μ hμs A) = 0 := by
  -- The map to `F` is constant, so `σ` pulls back to zero; the pairing pulls back to `μ v₀ ∘ A`.
  have h0 : SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ (x, v₀))
      (contMDiff_id.prodMk contMDiff_const) (momentPairing μ hμs A) = 0 := by
    refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply_one, momentPairing_apply, hμ₀]
    -- The values of `A` lie in the model space `EG`, which is the Lie algebra by definition.
    exact LinearMap.zero_apply (_ : GroupLieAlgebra IG G)
  rw [weinsteinForm_def, map_add, SmoothForm.mpullback_prodMk_left_mpullback_snd,
    ← SmoothForm.mextDerivₗ_mpullback, h0, map_zero, add_zero]

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [MulAction G F]
  [ContMDiffSMul IG IF ∞ G F]

/-- The pairing `⟨μ, A⟩` is invariant under the diagonal action `(x, v) ↦ (x · g, g⁻¹ • v)` of
`G` on `P × F`, when `A` is equivariant as connection forms are and `μ` is coadjoint-equivariant:
the factor `Ad(g⁻¹)` that the action puts on `A` cancels the factor `Ad(g)` it puts on `μ`. -/
theorem mpullback_smul_momentPairing
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} {hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ}
    (hμG : ∀ (g : G) (v : F) (ξ : GroupLieAlgebra IG G),
      μ (g⁻¹ • v) ξ = μ v (adjointContinuousLinearMap g ξ))
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : ∀ g : G, SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ op g • x)
      (contMDiff_const_smul (op g)) A =
        SmoothForm.mapCoeff (F := EG) (G := EG) (adjointContinuousLinearMap (I := IG) g⁻¹) A)
    (g : G) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace G P × F ↦ (op g • x.1, g⁻¹ • x.2))
      (AssociatedBundle.contMDiff_op_smul_inv_smul g) (momentPairing μ hμs A) =
      momentPairing μ hμs A := by
  have h1 : SmoothForm.mpullback (fun x : ManifoldTotalSpace G P × F ↦ (op g • x.1, g⁻¹ • x.2))
      (AssociatedBundle.contMDiff_op_smul_inv_smul (IB := IB) (IG := IG) (IF := IF) g)
      (SmoothForm.mpullback Prod.fst contMDiff_fst A) =
      SmoothForm.mpullback Prod.fst contMDiff_fst
        (SmoothForm.mapCoeff (F := EG) (G := EG) (adjointContinuousLinearMap (I := IG) g⁻¹) A) := by
    rw [← hA g]
    exact SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _ (by rfl) A
  have h2 : SmoothForm.mpullback (fun x : ManifoldTotalSpace G P × F ↦ (op g • x.1, g⁻¹ • x.2))
      (AssociatedBundle.contMDiff_op_smul_inv_smul (IB := IB) (IG := IG) (IF := IF) g)
      (SmoothForm.mpullback Prod.snd contMDiff_snd
        (SmoothForm.ofFunction (I := IF) (momentMapCLM μ hμs))) =
      SmoothForm.mpullback Prod.snd contMDiff_snd
        (SmoothForm.mpullback (fun v : F ↦ g⁻¹ • v)
          (ContMDiffSMul.contMDiff_const_smul (I := IG) (M := F) g⁻¹)
          (SmoothForm.ofFunction (momentMapCLM μ hμs))) :=
    SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _ (by rfl) _
  rw [momentPairing_def]
  -- The pull-back of the wedge is stated in degree `0 + 1`, which is `1` only by unfolding.
  refine (SmoothForm.mpullback_wedgeWith (k := 0) (l := 1)
    (ContinuousLinearMap.id ℝ (EG →L[ℝ] ℝ)) _
    (AssociatedBundle.contMDiff_op_smul_inv_smul (IB := IB) (IG := IG) (IF := IF) (P := P)
      (F := F) g) _ _).trans ?_
  rw [h1, h2]
  refine SmoothBundleForm.ext fun p w ↦ ?_
  rw [SmoothForm.wedgeWith_flip, SmoothForm.wedgeWith_apply_zero_right,
    SmoothForm.wedgeWith_flip, SmoothForm.wedgeWith_apply_zero_right]
  -- `Ad(g⁻¹)` is a map of `GroupLieAlgebra IG G`, read on `EG`; `simp` does not unify it with the
  -- coefficient map of the general lemmas, so they are instantiated first.
  have hL := SmoothForm.coe_mapCoeff (F := EG) (G := EG)
    (adjointContinuousLinearMap (I := IG) g⁻¹) A
  have hL' := RoughForm.mapCoeff_apply (F := EG) (G := EG)
    (adjointContinuousLinearMap (I := IG) g⁻¹) A.val
  simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, SmoothForm.mpullback_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, hL, hL', momentMapCLM_apply]
  -- The factor `Ad(g)` on `μ` cancels the factor `Ad(g⁻¹)` on `A`.
  refine (hμG g p.2 _).trans ?_
  exact congrArg (μ p.2) (adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g _)

/-- **Weinstein's form is invariant** under the diagonal action `(x, v) ↦ (x · g, g⁻¹ • v)` of `G`
on `P × F`, for a connection form `A`, a two-form `σ` invariant under `G` and an equivariant moment
map `μ` (in the sign convention where `-μ` is a moment map in Tau Ceti's sense). -/
theorem mpullback_smul_weinsteinForm [CompleteSpace EF] {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ}
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (g : G) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace G P × F ↦ (op g • x.1, g⁻¹ • x.2))
      (AssociatedBundle.contMDiff_op_smul_inv_smul g) (weinsteinForm σ μ hμs A) =
      weinsteinForm σ μ hμs A := by
  have hμG (g : G) (v : F) (ξ : GroupLieAlgebra IG G) :
      μ (g⁻¹ • v) ξ = μ v (adjointContinuousLinearMap g ξ) := by
    simpa using congrArg (· ξ) (hμ.apply_smul g⁻¹ v)
  have hσ : SmoothForm.mpullback (fun x : ManifoldTotalSpace G P × F ↦ (op g • x.1, g⁻¹ • x.2))
      (AssociatedBundle.contMDiff_op_smul_inv_smul (IB := IB) (IG := IG) (IF := IF) g)
      (SmoothForm.mpullback Prod.snd contMDiff_snd σ) =
      SmoothForm.mpullback Prod.snd contMDiff_snd
        (SmoothForm.mpullback (fun v : F ↦ g⁻¹ • v)
          (ContMDiffSMul.contMDiff_const_smul (I := IG) (M := F) g⁻¹) σ) :=
    SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _ (by rfl) σ
  rw [weinsteinForm_def, map_add, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_smul_momentPairing hμG hA.mpullback_op_smul g, hσ, hσG g⁻¹]

variable [IB.Boundaryless] [IG.Boundaryless]

/-- **Weinstein's form is horizontal**: for a connection form `A` and a moment map `μ` (in the sign
convention where `-μ` is a moment map in Tau Ceti's sense), Weinstein's form at `(x, v)` vanishes
as soon as one of its arguments is `(x ξ, -X_ξ(v))`, the fundamental vector of `ξ` for the
diagonal action. This is the second hypothesis of the descent theorem
`TauCeti.AssociatedBundle.existsUnique_mpullback_chartedMk_eq`. -/
theorem weinsteinForm_apply_eq_zero_of_fundamental [CompleteSpace EF] {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    {hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ}
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (p : ManifoldTotalSpace G P × F)
    (w : Fin 2 → TangentSpace ((IB.prod IG).prod IF) p) (j : Fin 2) (ξ : GroupLieAlgebra IG G)
    (hw : w j =
      (rightFundamentalVectorField (IB.prod IG) ξ p.1, -fundamentalVectorField IF ξ p.2)) :
    (weinsteinForm σ μ hμs A).val p w = 0 := by
  -- With the fundamental vector first: `b + X_{A a}` vanishes on it, and so does the curvature.
  have key (w₀ w' : TangentSpace ((IB.prod IG).prod IF) p)
      (h : w₀ = (rightFundamentalVectorField (IB.prod IG) ξ p.1,
        -fundamentalVectorField IF ξ p.2)) :
      (weinsteinForm σ μ hμs A).val p ![w₀, w'] = 0 := by
    have h' : Manifold.tangentSpaceProdEquiv p w₀ =
        (rightFundamentalVectorField (IB.prod IG) ξ p.1, -fundamentalVectorField IF ξ p.2) := by
      rw [Manifold.tangentSpaceProdEquiv_apply]
      exact h
    rw [weinsteinForm_apply hμ, h', hA.apply_rightFundamentalVectorField, neg_add_cancel,
      hA.gaugeCurvature_apply_rightFundamentalVectorField_eq_zero
        GroupLieAlgebra.bracketL_apply_eq_lie, ← momentMapCLM_apply μ hμs, map_zero, add_zero]
    exact (σ.val p.2).map_coord_zero 0 rfl
  have hw01 : w = ![w 0, w 1] := (FinVec.etaExpand_eq _).symm
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [hw01]
    exact key _ _ hw
  · rw [hw01, ContinuousAlternatingMap.apply_vecCons_swap, key _ _ hw, neg_zero]

variable [ContinuousSMul G F] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF] [IF.Boundaryless]
  [ContMDiffFiberBundle ∞ F (AssociatedBundle G P F) IB IF] [CompleteSpace EF]

/-! ### The descended form on `P ×_G F` -/

/-- The **associated form** on `P ×_G F`: the unique smooth two-form whose pull-back along the
quotient map `(x, v) ↦ [x, v]` is Weinstein's form `σ + d ⟨μ, A⟩`
(`mpullback_chartedMk_associatedForm`, `eq_associatedForm_iff`), for a connection form `A`, a
two-form `σ` invariant under `G` and an equivariant moment map `μ` (in the sign convention where
`-μ` is a moment map in Tau Ceti's sense). It is the descent of Weinstein's form, which is
invariant and horizontal. -/
def associatedForm (σ : SmoothTwoForm IF F) {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) :
    SmoothForm (IB.prod IF) (ManifoldTotalSpace F (AssociatedBundle G P F)) ℝ 2 :=
  SmoothForm.descendedForm (AssociatedBundle.isSubmersion_chartedMk ENat.LEInfty.out)
    AssociatedBundle.surjective_chartedMk
    (weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg A)
    (AssociatedBundle.isBasic_chartedMk (mpullback_smul_weinsteinForm hμ hσG hA)
      (weinsteinForm_apply_eq_zero_of_fundamental hμ hA))

theorem associatedForm_def (σ : SmoothTwoForm IF F)
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) :
    associatedForm σ hμ hσG hA =
      SmoothForm.descendedForm (AssociatedBundle.isSubmersion_chartedMk ENat.LEInfty.out)
        AssociatedBundle.surjective_chartedMk
        (weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg A)
        (AssociatedBundle.isBasic_chartedMk (mpullback_smul_weinsteinForm hμ hσG hA)
          (weinsteinForm_apply_eq_zero_of_fundamental hμ hA)) :=
  (rfl)

/-- The pull-back of the associated form along the quotient map `(x, v) ↦ [x, v]` is Weinstein's
form `σ + d ⟨μ, A⟩`. -/
@[simp]
theorem mpullback_chartedMk_associatedForm {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) :
    SmoothForm.mpullback (AssociatedBundle.chartedMk G F P)
      (AssociatedBundle.contMDiff_chartedMk ∞ IB IG IF) (associatedForm σ hμ hσG hA) =
      weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg A :=
  SmoothForm.mpullback_descendedForm

/-- The associated form is the only smooth two-form on `P ×_G F` whose pull-back along the
quotient map `(x, v) ↦ [x, v]` is Weinstein's form `σ + d ⟨μ, A⟩`. -/
theorem eq_associatedForm_iff {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A)
    {τ : SmoothForm (IB.prod IF) (ManifoldTotalSpace F (AssociatedBundle G P F)) ℝ 2} :
    τ = associatedForm σ hμ hσG hA ↔
      SmoothForm.mpullback (AssociatedBundle.chartedMk G F P)
        (AssociatedBundle.contMDiff_chartedMk ∞ IB IG IF) τ =
        weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg A :=
  SmoothForm.eq_descendedForm_iff

/-- The associated form is **closed** when `σ` is: its pull-back, Weinstein's form, is closed, and
the quotient map is a surjective submersion. -/
theorem isClosed_associatedForm {σ : SmoothTwoForm IF F} (hσ : σ.IsClosed)
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) :
    (associatedForm σ hμ hσG hA).IsClosed :=
  SmoothForm.isClosed_descendedForm_iff.2 (isClosed_weinsteinForm hσ A)

/-- The associated form **restricts to `σ` on the fibres**: for every point `x` of the total space
of `P`, its pull-back along the inclusion `v ↦ [x, v]` of `F` onto a fibre of `P ×_G F` is `σ`. -/
@[simp]
theorem mpullback_associatedForm_fiber {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P) :
    SmoothForm.mpullback (fun v : F ↦ AssociatedBundle.chartedMk G F P (x, v))
      (AssociatedBundle.contMDiff_chartedMk_right ∞ IB IG IF x) (associatedForm σ hμ hσG hA) =
      σ := by
  have h := SmoothForm.mpullback_mpullback (fun v : F ↦ (x, v)) (AssociatedBundle.chartedMk G F P)
    (contMDiff_const.prodMk contMDiff_id) (AssociatedBundle.contMDiff_chartedMk ∞ IB IG IF)
    (associatedForm σ hμ hσG hA)
  rw [mpullback_chartedMk_associatedForm] at h
  refine h.symm.trans ?_
  refine SmoothBundleForm.ext_eval₂ fun v a b ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
  rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair, weinsteinForm_apply hμ,
    Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_right,
    Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_right, (A.val x).map_coord_zero 0 rfl,
    ((gaugeCurvature (GroupLieAlgebra.bracketL IG G) A).val x).map_coord_zero
      0 rfl]
  -- The zero of the model space `EG` is the zero of the Lie algebra.
  rw [show fundamentalVectorField (I := IG) (G := G) IF (0 : EG) = 0 from
    fundamentalVectorField_zero]
  -- `μ v` vanishes at the zero of `𝔤`; the zero here is that of `EG`, on which `momentMapCLM` is
  -- linear.
  rw [← momentMapCLM_apply μ hμ.toIsMomentMap.contMDiff_of_neg, map_zero]
  simp

/-! ### The associated form along the atlas fibres and along fixed-point sections -/

/-- The associated form **restricts to `σ` on the fibres of the atlas**
`TauCeti.ManifoldTotalSpace.mapFiberAtlas`: its pull-back along the fibre inclusion of each chart,
over each point of the chart's base set, is `σ`. That inclusion is `v ↦ [p, g⁻¹ • v]` for a point
`p` over that point and its coordinate `g` in the chart of `P`, and `σ` is invariant. -/
theorem restrictsTo_associatedForm {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) :
    (ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).RestrictsTo σ
      (associatedForm σ hμ hσG hA) := by
  refine MapFiber.Atlas.restrictsTo_iff.2 fun b b' hb' ↦ ?_
  obtain ⟨⟨_, p⟩, rfl⟩ := FiberBundle.surjective_proj G P b'
  set g := (trivializationAt G P b ⟨_, p⟩).2
  set x := ManifoldTotalSpace.homeomorph G P ⟨_, p⟩
  have hg := ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IF) (n := ∞) (M := F) g⁻¹
  have hx := AssociatedBundle.contMDiff_chartedMk_right ∞ IB IG IF (F := F) x
  -- The fibre inclusion is `v ↦ [p, g⁻¹ • v]`.
  have hc : ⇑(((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
        b).fiberInclusionMap hb') =
      (fun v : F ↦ AssociatedBundle.chartedMk G F P (x, v)) ∘ fun v : F ↦ g⁻¹ • v :=
    funext (AssociatedBundle.fiberInclusionMap_trivAt_mapFiberAtlas_apply hb' p)
  rw [hc, ← SmoothForm.mpullback_eq_iff (hx.comp hg), ← SmoothForm.mpullback_mpullback _ _ hg hx,
    mpullback_associatedForm_fiber, hσG]

/-- The associated form **along a fixed point**, read on `P`: for a point `v₀` of `F` fixed by `G`,
the pull-back of the associated form along `x ↦ [x, v₀]` is `μ(v₀)(F_A)`, the curvature `F_A` of
`A` paired with `μ(v₀)`. The fundamental vector fields vanish at `v₀`, so only the curvature term
of Weinstein's form is left (`weinsteinForm_apply`). -/
theorem mpullback_chartedMk_left_associatedForm {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) {v₀ : F} (hv₀ : ∀ g : G, g • v₀ = v₀) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ AssociatedBundle.chartedMk G F P (x, v₀))
        (AssociatedBundle.contMDiff_chartedMk_left ∞ IB IF v₀) (associatedForm σ hμ hσG hA) =
      SmoothForm.mapCoeff (momentMapCLM μ hμ.toIsMomentMap.contMDiff_of_neg v₀)
        (gaugeCurvature (GroupLieAlgebra.bracketL IG G) A) := by
  have h := SmoothForm.mpullback_mpullback (fun x : ManifoldTotalSpace G P ↦ (x, v₀))
    (AssociatedBundle.chartedMk G F P) (contMDiff_id.prodMk contMDiff_const)
    (AssociatedBundle.contMDiff_chartedMk ∞ IB IG IF) (associatedForm σ hμ hσG hA)
  rw [mpullback_chartedMk_associatedForm] at h
  refine h.symm.trans ?_
  refine SmoothBundleForm.ext_eval₂ fun x a b ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback,
    TauCeti.mpullback_apply_pair, weinsteinForm_apply hμ,
    Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_left,
    Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_left]
  -- The fundamental vector fields vanish at the fixed point `v₀`. The values of `A` lie in the
  -- model space `EG`, which is the Lie algebra by definition.
  have hX (ξ : EG) : fundamentalVectorField (I := IG) (G := G) IF ξ v₀ = 0 :=
    fundamentalVectorField_eq_zero_of_forall_smul_eq hv₀ ξ
  dsimp only
  rw [hX, hX, add_zero, (σ.val v₀).map_coord_zero 0 rfl, zero_add, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, momentMapCLM_apply]

/-- The associated form **along the section through a fixed point**: for a point `v₀` of `F`
fixed by `G`, the pull-back of the associated form along the section `b ↦ [p, v₀]`
(`TauCeti.AssociatedBundle.fixedPointSection`), pulled back further to the total space of
`P`, is `μ(v₀)(F_A)`, the curvature `F_A` of `A` paired with `μ(v₀)`. -/
theorem mpullback_proj_mpullback_fixedPointSection_associatedForm {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) {v₀ : F} (hv₀ : ∀ g : G, g • v₀ = v₀) :
    SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ G P IB IG)
        (ManifoldTotalSpace.projContMDiffMap ∞ G P IB IG).contMDiff
        (SmoothForm.mpullback (fun b ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
            ⟨b, AssociatedBundle.fixedPointSection (P := P) ⟨_, hv₀⟩ b⟩)
          (AssociatedBundle.contMDiff_homeomorph_fixedPointSection ∞ IB IF hv₀)
          (associatedForm σ hμ hσG hA)) =
      SmoothForm.mapCoeff (momentMapCLM μ hμ.toIsMomentMap.contMDiff_of_neg v₀)
        (gaugeCurvature (GroupLieAlgebra.bracketL IG G) A) := by
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ (contMDiff_id.prodMk contMDiff_const)
    (AssociatedBundle.contMDiff_chartedMk ∞ IB IG IF)
    (AssociatedBundle.fixedPointSection_comp_projContMDiffMap hv₀),
    SmoothForm.mpullback_mpullback]
  exact mpullback_chartedMk_left_associatedForm hμ hσG hA hv₀

/-- **Weinstein's construction.** Let `P` be a smooth principal `G`-bundle with a connection form
`A`, and let `G` act on a manifold `F` preserving a closed two-form `σ`, with an equivariant moment
map `μ` (in the sign convention `⟨dμ, ξ⟩ = -ι_{X_ξ} σ`, so that `-μ` is a moment map in Tau Ceti's
sense). Then there is a closed two-form `τ` on the associated bundle `P ×_G F` whose pull-back along
the quotient map `(x, v) ↦ [x, v]` is Weinstein's form `σ + d ⟨μ, A⟩`, and whose pull-back along
each fibre inclusion `v ↦ [x, v]` is `σ`; and Weinstein's form at `(x, v)` on `(a₁, b₁)` and
`(a₂, b₂)` is `σ_v(b₁ + X_{A a₁}(v), b₂ + X_{A a₂}(v)) + μ(v)(F_A(a₁, a₂))`, where `X_ξ` is the
fundamental vector field of `ξ` on `F` and `F_A` the curvature of `A`.

Milestone: *Weinstein's universal construction for associated symplectic fibrations*. -/
theorem exists_isClosed_mpullback_eq_weinsteinForm {σ : SmoothTwoForm IF F} (hσ : σ.IsClosed)
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {hμs : ∀ ξ, ContMDiff IF 𝓘(ℝ) ∞ fun v ↦ μ v ξ}
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) :
    ∃ τ : SmoothForm (IB.prod IF) (ManifoldTotalSpace F (AssociatedBundle G P F)) ℝ 2,
      τ.IsClosed ∧
      SmoothForm.mpullback (AssociatedBundle.chartedMk G F P)
        (AssociatedBundle.contMDiff_chartedMk ∞ IB IG IF) τ = weinsteinForm σ μ hμs A ∧
      (∀ x : ManifoldTotalSpace G P,
        SmoothForm.mpullback (fun v : F ↦ AssociatedBundle.chartedMk G F P (x, v))
          (AssociatedBundle.contMDiff_chartedMk_right ∞ IB IG IF x) τ = σ) ∧
      ∀ (p : ManifoldTotalSpace G P × F) (w₁ w₂ : TangentSpace ((IB.prod IG).prod IF) p),
        (weinsteinForm σ μ hμs A).val p ![w₁, w₂] =
          σ.val p.2 ![(Manifold.tangentSpaceProdEquiv p w₁).2 +
                fundamentalVectorField (I := IG) (G := G) IF
                  (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₁).1])
                  p.2,
              (Manifold.tangentSpaceProdEquiv p w₂).2 +
                fundamentalVectorField (I := IG) (G := G) IF
                  (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w₂).1])
                  p.2] +
            μ p.2 ((gaugeCurvature (GroupLieAlgebra.bracketL IG G) A).val p.1
              ![(Manifold.tangentSpaceProdEquiv p w₁).1,
                (Manifold.tangentSpaceProdEquiv p w₂).1]) :=
  ⟨associatedForm σ hμ hσG hA, isClosed_associatedForm hσ hμ hσG hA,
    mpullback_chartedMk_associatedForm hμ hσG hA, mpullback_associatedForm_fiber hμ hσG hA,
    weinsteinForm_apply hμ A⟩

/-! ### The associated form through the charts of the atlas -/

/-- **The associated form through a chart of the atlas.** Let `e` be the chart at `b` of the atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` of `P ×_G F`, and `s` the preferred local section of
`P` at `b` (`TauCeti.PrincipalBundle.preferredSection`). At a point `y = (b', u)` with `b'`
in the base set of `e`, the associated form at `e⁻¹ y` on the images of `(a₁, w₁)` and
`(a₂, w₂)` under the derivative of `e⁻¹` is Weinstein's form at `(s b', u)` on
`(ds a₁, w₁)` and `(ds a₂, w₂)`: near `y`, `e⁻¹` is `(b'', v) ↦ [s b'', v]`
(`TauCeti.AssociatedBundle.trivAt_mapFiberAtlas_symm_apply`). -/
theorem associatedForm_trivAt_symm_apply {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) [∀ b, Nonempty (P b)] {b : B} {y : B × F}
    (hy : y.1 ∈ (trivializationAt G P b).baseSet)
    (v₁ v₂ : TangentSpace IB y.1 × TangentSpace IF y.2) :
    (associatedForm σ hμ hσG hA).val
        (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
          b).toOpenPartialHomeomorph.symm y)
        ![mfderiv (IB.prod IF) (IB.prod IF)
            ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
              b).toOpenPartialHomeomorph.symm y
            ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) y).symm v₁),
          mfderiv (IB.prod IF) (IB.prod IF)
            ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
              b).toOpenPartialHomeomorph.symm y
            ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) y).symm v₂)] =
      (weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg A).val
        (preferredSection G P b y.1, y.2)
        ![(Manifold.tangentSpaceProdEquiv (I := IB.prod IG) (J := IF)
            (preferredSection G P b y.1, y.2)).symm
            (mfderiv IB (IB.prod IG) (preferredSection G P b) y.1 v₁.1, v₁.2),
          (Manifold.tangentSpaceProdEquiv (I := IB.prod IG) (J := IF)
            (preferredSection G P b y.1, y.2)).symm
            (mfderiv IB (IB.prod IG) (preferredSection G P b) y.1 v₂.1, v₂.2)] := by
  rw [AssociatedBundle.mfderiv_trivAt_mapFiberAtlas_symm_apply (n := ∞) (IG := IG) (by simp) hy,
    AssociatedBundle.mfderiv_trivAt_mapFiberAtlas_symm_apply (n := ∞) (IG := IG) (by simp) hy,
    show _ = AssociatedBundle.chartedMk G F P (preferredSection G P b y.1, y.2) from
      AssociatedBundle.trivAt_mapFiberAtlas_symm_apply hy y.2,
    ← mpullback_chartedMk_associatedForm hμ hσG hA, SmoothForm.coe_mpullback,
    TauCeti.mpullback_apply_pair]

/-- **The associated form through the derivative of a chart.** Let `e` be the chart at `b` of the
atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas` of `P ×_G F`, which is differentiable with a
differentiable inverse (`TauCeti.ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas`), `x` a
point of its source with `e x = (b', u)`, and `D` the derivative of
`e` at `x`, a linear isomorphism onto `T_{b'} B × T_u F`. The associated form at `x` on
`D⁻¹ (a₁, w₁)` and `D⁻¹ (a₂, w₂)` is Weinstein's form at `(s b', u)` on `(ds a₁, w₁)` and
`(ds a₂, w₂)`, for the preferred local section `s` of `P` at `b`
(`TauCeti.PrincipalBundle.preferredSection`). -/
theorem associatedForm_apply_mfderiv_symm {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra IG G)} (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) [∀ b, Nonempty (P b)] {b : B}
    {x : ManifoldTotalSpace F (AssociatedBundle G P F)}
    (hx : x ∈ ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).source)
    (v₁ v₂ : TangentSpace IB (((ManifoldTotalSpace.mapFiberAtlas F
        (AssociatedBundle G P F)).trivAt b) x).1 ×
      TangentSpace IF (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
        b) x).2) :
    (associatedForm σ hμ hσG hA).val x
        ![((ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas (n := ∞) (by simp) b).mfderiv
            hx).symm ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) _).symm v₁),
          ((ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas (n := ∞) (by simp) b).mfderiv
            hx).symm ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) _).symm v₂)] =
      (weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg A).val
        (preferredSection G P b (((ManifoldTotalSpace.mapFiberAtlas F
            (AssociatedBundle G P F)).trivAt b) x).1,
          (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b) x).2)
        ![(Manifold.tangentSpaceProdEquiv (I := IB.prod IG) (J := IF) _).symm
            (mfderiv IB (IB.prod IG) (preferredSection G P b) _ v₁.1, v₁.2),
          (Manifold.tangentSpaceProdEquiv (I := IB.prod IG) (J := IF) _).symm
            (mfderiv IB (IB.prod IG) (preferredSection G P b) _ v₂.1, v₂.2)] := by
  have hb' : (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b) x).1 ∈
      (trivializationAt G P b).baseSet := by
    exact AssociatedBundle.mem_target_trivAt_mapFiberAtlas_iff.1
      (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).map_source hx)
  have h := associatedForm_trivAt_symm_apply hμ hσG hA hb' v₁ v₂
  have hxx : ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
      b).toOpenPartialHomeomorph.symm
        (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b) x) = x :=
    ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).left_inv hx
  rw [hxx] at h
  rw [OpenPartialHomeomorph.MDifferentiable.coe_mfderiv_symm]
  exact h

end SymplecticGeometry

/-! ### Circle bundles -/

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless] [TopologicalSpace B]
  [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless] [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [MulAction Circle F] [ContinuousSMul Circle F]
  [ContMDiffSMul (𝓡 1) IF ∞ Circle F]
  [ContMDiffFiberBundle ∞ F (AssociatedBundle Circle P F) IB IF]

/-- **The associated form along a fixed-point section of a circle bundle.** For a circle
connection form `α` on a principal `Circle`-bundle and a point `v₀` of `F` fixed by `Circle`, the
pull-back of the associated form of `α ξ₀`, for `ξ₀ = circleLieGenerator`, along the section
`b ↦ [p, v₀]` is `μ(v₀)(ξ₀)` times the curvature `hα.curvature` of `α` on the base. -/
theorem IsCircleConnectionForm.mpullback_fixedPointSection_associatedForm
    {σ : SmoothTwoForm IF F} {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : Circle, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) {v₀ : F} (hv₀ : ∀ g : Circle, g • v₀ = v₀) :
    SmoothForm.mpullback (fun b ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle Circle P F)
          ⟨b, AssociatedBundle.fixedPointSection (G := Circle) (P := P) ⟨_, hv₀⟩ b⟩)
        (AssociatedBundle.contMDiff_homeomorph_fixedPointSection ∞ IB IF hv₀)
        (associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα)) =
      μ v₀ circleLieGenerator • hα.curvature := by
  refine ManifoldTotalSpace.mpullback_projContMDiffMap_injective Circle P IB (𝓡 1) ?_
  rw [mpullback_proj_mpullback_fixedPointSection_associatedForm, hα.gaugeCurvature_mapCoeff,
    map_smul]
  refine SmoothBundleForm.ext fun x w ↦ ?_
  simp only [ManifoldTotalSpace.coe_projContMDiffMap, SmoothForm.coe_mapCoeff,
    SmoothForm.coe_mpullback, RoughForm.mapCoeff_mapCoeff, RoughForm.mapCoeff_apply,
    mpullback_apply, ContinuousLinearMap.comp_apply, momentMapCLM_apply,
    SmoothBundleForm.smul_apply, ContinuousAlternatingMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  -- `toSpanSingleton ℝ ξ₀ c` is `c • ξ₀` for the scalar action of the model space
  -- `EuclideanSpace ℝ (Fin 1)`, seen through the synonym `GroupLieAlgebra`, so `simp` does not
  -- apply `map_smul` to it.
  exact ((μ v₀).map_smul _ circleLieGenerator).trans (mul_comm _ _)

omit [FiniteDimensional ℝ EB] [IF.Boundaryless] [ContinuousSMul Circle F]
  [ContMDiffFiberBundle ∞ F (AssociatedBundle Circle P F) IB IF] in
/-- **Weinstein's form for a circle connection.** Let `α` be a circle connection form on a
principal `Circle`-bundle `P`, and `ξ₀ = circleLieGenerator`. At `p = (x, v)`, Weinstein's form
of `α ξ₀` is `σ_v` pulled back by the linear map `T : (a, b) ↦ b + α(a) X_{ξ₀}(v)` to the
tangent space of `F`, plus `μ(v)(ξ₀)` times the curvature `hα.curvature` of `α`, pulled back to
`P × F`. -/
theorem IsCircleConnectionForm.weinsteinForm_apply {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (p : ManifoldTotalSpace Circle P × F) :
    (weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg (SmoothForm.mapCoeff
        (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1))
          circleLieGenerator) α)).val p =
      (σ.val p.2).compContinuousLinearMap
          ((ContinuousLinearMap.snd ℝ _ _).comp
              (Manifold.tangentSpaceProdEquiv (I := IB.prod (𝓡 1)) (J := IF)
                p).toContinuousLinearMap +
            (ContinuousLinearMap.toSpanSingleton ℝ
              (fundamentalVectorField (I := 𝓡 1) (G := Circle) IF circleLieGenerator p.2)).comp
              (((ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm (α.val p.1)).comp
                ((ContinuousLinearMap.fst ℝ _ _).comp
                  (Manifold.tangentSpaceProdEquiv (I := IB.prod (𝓡 1)) (J := IF)
                    p).toContinuousLinearMap))) +
        μ p.2 circleLieGenerator •
          (SmoothForm.mpullback Prod.fst contMDiff_fst
            (SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
              (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff
              hα.curvature)).val p := by
  refine ContinuousAlternatingMap.ext_fin_two fun w₁ w₂ ↦ ?_
  rw [SymplecticGeometry.weinsteinForm_apply hμ, hα.gaugeCurvature_mapCoeff]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Matrix.comp_vec2,
    SmoothForm.mpullback_fst_apply]
  congr 1
  · -- The two arguments of `σ_v`.
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.vec_single_eq_const, smul_circleLieGeneratorModel,
      fundamentalVectorField_smul]
  · -- The curvature term.
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, toSpanSingleton_circleLieGenerator_apply,
      smul_circleLieGeneratorModel,
      (μ p.2).map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    congr 2
    ext i
    fin_cases i <;> simp

/-- **The associated form of a circle bundle through a chart of the atlas.** Let `α` be a circle
connection form on a principal `Circle`-bundle `P`, `ξ₀ = circleLieGenerator`, `e` the chart at
`b` of the atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas` of `P ×_{S¹} F`, and `s` the preferred
local section of `P` at `b`. At `y = (b', u)` with `b'` in the base set of `e`, the associated
form at `e⁻¹ y` on the images of `(a₁, w₁)` and `(a₂, w₂)` under the derivative of `e⁻¹` is

  `σ_u (w₁ + λ(a₁) X, w₂ + λ(a₂) X) + μ(u)(ξ₀) F_α(a₁, a₂)`,

where `X = X_{ξ₀}(u)` is the fundamental vector field of `ξ₀` at `u`, `λ(a) = α_{s b'}(ds a)`, and
`F_α = hα.curvature` is the curvature of `α` on the base, evaluated at `b'`. -/
theorem IsCircleConnectionForm.associatedForm_trivAt_symm_apply
    {σ : SmoothTwoForm IF F} {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : Circle, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) {b : B} {y : B × F}
    (hy : y.1 ∈ (trivializationAt Circle P b).baseSet)
    (v₁ v₂ : TangentSpace IB y.1 × TangentSpace IF y.2) :
    (associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα)).val
        (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt
          b).toOpenPartialHomeomorph.symm y)
        ![mfderiv (IB.prod IF) (IB.prod IF)
            ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt
              b).toOpenPartialHomeomorph.symm y
            ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) y).symm v₁),
          mfderiv (IB.prod IF) (IB.prod IF)
            ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt
              b).toOpenPartialHomeomorph.symm y
            ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) y).symm v₂)] =
      σ.val y.2
          ![v₁.2 + α.val (preferredSection Circle P b y.1)
                ![mfderiv IB (IB.prod (𝓡 1)) (preferredSection Circle P b) y.1 v₁.1] •
              fundamentalVectorField (I := 𝓡 1) (G := Circle) IF circleLieGenerator y.2,
            v₂.2 + α.val (preferredSection Circle P b y.1)
                ![mfderiv IB (IB.prod (𝓡 1)) (preferredSection Circle P b) y.1 v₂.1] •
              fundamentalVectorField (I := 𝓡 1) (G := Circle) IF circleLieGenerator y.2] +
        μ y.2 circleLieGenerator * hα.curvature.val y.1 ![v₁.1, v₂.1] := by
  have hs :=
    mdifferentiableAt_preferredSection_of_mem_baseSet (IB := IB) (IG := 𝓡 1) (n := ∞) (by simp) hy
  rw [SymplecticGeometry.associatedForm_trivAt_symm_apply hμ hσG _ hy, hα.weinsteinForm_apply hμ]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Matrix.comp_vec2,
    SmoothForm.mpullback_fst_apply, smul_eq_mul]
  congr 1
  · -- The two arguments of `σ_u`.
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.vec_single_eq_const]
  · -- The curvature term: the derivative of the projection after `ds` is the identity.
    -- Tau Ceti's lemmas on sections are stated for `fun y ↦ homeomorph ⟨y, τ y⟩`.
    have hsec : preferredSection Circle P b =ᶠ[𝓝 y.1] fun y ↦
        ManifoldTotalSpace.homeomorph Circle P ⟨y, PrincipalBundle.localSection Circle P b y⟩ :=
      .of_eq (PrincipalBundle.preferredSection_eq_homeomorph_mk_localSection Circle P b)
    replace hs := hs.congr_of_eventuallyEq hsec.symm
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply, hsec.mfderiv_eq, hsec.eq_of_nhds]
    congr 1
    refine (congrArg (hα.curvature.val _) ?_).trans (congrArg
      (fun z : B ↦ hα.curvature.val z ![v₁.1, v₂.1])
      (congrFun (ManifoldTotalSpace.projContMDiffMap_comp_homeomorph_mk (n := ∞) (IB := IB)
        (IF := 𝓡 1) (PrincipalBundle.localSection Circle P b)) y.1))
    funext i
    rw [ManifoldTotalSpace.coe_projContMDiffMap]
    -- What is left is `v = v`, its two sides typed in the tangent spaces at `π (s b')` and at
    -- `b'`, which are both the model space `EB`.
    fin_cases i <;> simp [ManifoldTotalSpace.mfderiv_proj_mfderiv_section_apply hs] <;> rfl

/-- **The associated form of a circle bundle through the derivative of a chart.** Let `α` be a
circle connection form on a principal `Circle`-bundle `P`, `ξ₀ = circleLieGenerator`, `e` the chart
at `b` of the atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas` of `P ×_{S¹} F`, `x` a point of its
source with `e x = (b', u)`, `D` the derivative of `e` at `x`, and `s` the preferred local section
of `P` at `b`. The associated form at `x` on `D⁻¹ (a₁, w₁)` and `D⁻¹ (a₂, w₂)` is

  `σ_u (w₁ + λ(a₁) X, w₂ + λ(a₂) X) + μ(u)(ξ₀) F_α(a₁, a₂)`,

where `X = X_{ξ₀}(u)`, `λ(a) = α_{s b'}(ds a)`, and `F_α = hα.curvature` is evaluated at `b'`. -/
theorem IsCircleConnectionForm.associatedForm_apply_mfderiv_symm
    {σ : SmoothTwoForm IF F} {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : Circle, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) {b : B}
    {x : ManifoldTotalSpace F (AssociatedBundle Circle P F)}
    (hx : x ∈ ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt b).source)
    (v₁ v₂ : TangentSpace IB (((ManifoldTotalSpace.mapFiberAtlas F
        (AssociatedBundle Circle P F)).trivAt b) x).1 ×
      TangentSpace IF (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt
        b) x).2) :
    (associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα)).val x
        ![((ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas (n := ∞) (by simp) b).mfderiv
            hx).symm ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) _).symm v₁),
          ((ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas (n := ∞) (by simp) b).mfderiv
            hx).symm ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) _).symm v₂)] =
      σ.val (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt b) x).2
          ![v₁.2 + α.val (preferredSection Circle P b _)
              ![mfderiv IB (IB.prod (𝓡 1)) (preferredSection Circle P b) _ v₁.1] •
            fundamentalVectorField (I := 𝓡 1) (G := Circle) IF circleLieGenerator _,
          v₂.2 + α.val (preferredSection Circle P b _)
              ![mfderiv IB (IB.prod (𝓡 1)) (preferredSection Circle P b) _ v₂.1] •
            fundamentalVectorField (I := 𝓡 1) (G := Circle) IF circleLieGenerator _] +
        μ (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt b) x).2
            circleLieGenerator *
          hα.curvature.val
            (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt b) x).1
            ![v₁.1, v₂.1] := by
  have hb' : (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt b) x).1 ∈
      (trivializationAt Circle P b).baseSet :=
    AssociatedBundle.mem_target_trivAt_mapFiberAtlas_iff.1
      (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt b).map_source hx)
  have h := hα.associatedForm_trivAt_symm_apply hμ hσG hb' v₁ v₂
  have hxx : ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt
      b).toOpenPartialHomeomorph.symm
        (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt b) x) = x :=
    ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).trivAt b).left_inv hx
  rw [hxx] at h
  rw [OpenPartialHomeomorph.MDifferentiable.coe_mfderiv_symm]
  exact h

/-! ### The square of the associated form of a circle bundle -/

/-- The component `v ↦ μ(v)(ξ₀)` of a moment map `μ` of `Circle` along `ξ₀ = circleLieGenerator`,
as a smooth function on `F`. -/
def circleMomentFunction {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v) : C^∞⟮IF, F; ℝ⟯ :=
  ⟨fun v ↦ μ v circleLieGenerator, hμ.toIsMomentMap.contMDiff_of_neg circleLieGenerator⟩

omit [IF.Boundaryless] [ContinuousSMul Circle F] in
@[simp]
theorem circleMomentFunction_apply {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v) (v : F) :
    circleMomentFunction hμ v = μ v circleLieGenerator :=
  (rfl)

omit [IF.Boundaryless] [ContinuousSMul Circle F] in
/-- The component of an equivariant moment map of `Circle` is invariant: the coadjoint action of
a commutative group is trivial. -/
theorem circleMomentFunction_smul {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v) (g : Circle) (v : F) :
    circleMomentFunction hμ (g • v) = circleMomentFunction hμ v := by
  simp [neg_inj.1 (hμ.apply_smul_eq_of_isMulCommutative g v)]

variable (IB P) in
/-- The function `μ̃` on `P ×_G F` induced by the component `v ↦ μ(v)(ξ₀)` of an equivariant
moment map of `Circle`, `ξ₀` being `circleLieGenerator`: its value at `[x, v]` is `μ(v)(ξ₀)`
(`associatedMomentFunction_chartedMk`). -/
def associatedMomentFunction {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v) :
    C^∞⟮IB.prod IF, ManifoldTotalSpace F (AssociatedBundle Circle P F); ℝ⟯ :=
  AssociatedBundle.descendMap Circle P ((circleMomentFunction hμ).comp
      (ContMDiffMap.snd (I := IB.prod (𝓡 1)) (M := ManifoldTotalSpace Circle P)))
    (AssociatedBundle.factorsThrough_comp_snd_chartedMk _ (circleMomentFunction_smul hμ))

omit [ContMDiffFiberBundle ∞ F (AssociatedBundle Circle P F) IB IF] in
theorem associatedMomentFunction_def {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v) :
    associatedMomentFunction IB P hμ =
      AssociatedBundle.descendMap Circle P ((circleMomentFunction hμ).comp
          (ContMDiffMap.snd (I := IB.prod (𝓡 1)) (M := ManifoldTotalSpace Circle P)))
        (AssociatedBundle.factorsThrough_comp_snd_chartedMk _ (circleMomentFunction_smul hμ)) :=
  (rfl)

omit [ContMDiffFiberBundle ∞ F (AssociatedBundle Circle P F) IB IF] in
/-- The function `μ̃`, composed with the quotient map `P × F → P ×_G F`, is `(x, v) ↦ μ(v)(ξ₀)`. -/
@[simp]
theorem associatedMomentFunction_comp_chartedMk {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v) :
    (associatedMomentFunction IB P hμ).comp
        ⟨AssociatedBundle.chartedMk Circle F P,
          AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) IF⟩ =
      (circleMomentFunction hμ).comp ContMDiffMap.snd := by
  rw [associatedMomentFunction_def, AssociatedBundle.descendMap_comp]

omit [ContMDiffFiberBundle ∞ F (AssociatedBundle Circle P F) IB IF] in
/-- The function `μ̃` takes the value `μ(v)(ξ₀)` at `[x, v]`. -/
@[simp]
theorem associatedMomentFunction_chartedMk {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v) (x : ManifoldTotalSpace Circle P × F) :
    associatedMomentFunction IB P hμ (AssociatedBundle.chartedMk Circle F P x) =
      μ x.2 circleLieGenerator := by
  rw [associatedMomentFunction_def, AssociatedBundle.descendMap_chartedMk, ContMDiffMap.comp_apply,
    ContMDiffMap.snd_apply, circleMomentFunction_apply]

/-- The product of the associated form with `μ̃` **restricts on the fibres** of the atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` to `σ` times the function `v ↦ μ(v)(ξ₀)`, which is
invariant, as `σ` is. -/
theorem restrictsTo_funSMulₗ_associatedForm {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : Circle, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    (ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)).RestrictsTo
      (SmoothForm.funSMulₗ (circleMomentFunction hμ) σ)
      (SmoothForm.funSMulₗ (associatedMomentFunction IB P hμ) (associatedForm σ hμ hσG hA)) := by
  have hatlas := ManifoldTotalSpace.isContMDiff_mapFiberAtlas (n := ∞) (IB := IB) (IF := IF)
    (F := F) (E := AssociatedBundle Circle P F)
  refine MapFiber.Atlas.restrictsTo_iff.2 fun b b' hb' ↦ (SmoothForm.mpullback_eq_iff
    (((ManifoldTotalSpace.mapFiberAtlas F _).trivAt b).contMDiff_fiberInclusionMap
      (hatlas.contMDiffOn_trivAt_symm b) hb')).1 ?_
  rw [SmoothForm.mpullback_funSMulₗ,
    (restrictsTo_associatedForm hμ hσG hA).mpullback_fiberInclusionMap_eq hatlas hb']
  -- `μ̃` at `[p, g⁻¹ • v]` is `μ(g⁻¹ • v)(ξ₀) = μ(v)(ξ₀)`.
  obtain ⟨⟨_, p⟩, rfl⟩ := FiberBundle.surjective_proj Circle P b'
  congr 2
  exact ContMDiffMap.ext fun v ↦ (ContMDiffMap.comp_apply _ _ _).trans
    ((congrArg _ (AssociatedBundle.fiberInclusionMap_trivAt_mapFiberAtlas_apply hb' p v)).trans
      ((associatedMomentFunction_chartedMk hμ _).trans
        ((circleMomentFunction_apply hμ _).symm.trans (circleMomentFunction_smul hμ _ v))))

omit [IF.Boundaryless] [ContinuousSMul Circle F]
  [ContMDiffFiberBundle ∞ F (AssociatedBundle Circle P F) IB IF] in
/-- **The square of Weinstein's form for a circle connection.** Let `α` be a circle connection
form on a principal `Circle`-bundle `P` over `B`, and `W` Weinstein's form on `P × F` for `α ξ₀`,
`ξ₀` being `circleLieGenerator`. If `B` and `F` have dimension at most `3`, then
`W ∧ W = 2 (μ_{ξ₀} W) ∧ F_α`, where `μ_{ξ₀}` is the function `(x, v) ↦ μ(v)(ξ₀)` and `F_α` is the
curvature `hα.curvature` of `α`, pulled back to `P × F`. -/
theorem IsCircleConnectionForm.wedge_weinsteinForm_self {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (hB : Module.finrank ℝ EB < 4)
    (hF : Module.finrank ℝ EF < 4) :
    SmoothForm.wedge
        (weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg (SmoothForm.mapCoeff
          (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1))
            circleLieGenerator) α))
        (weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg (SmoothForm.mapCoeff
          (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1))
            circleLieGenerator) α)) =
      (2 : ℝ) • SmoothForm.wedge
        (SmoothForm.funSMulₗ ((circleMomentFunction hμ).comp ContMDiffMap.snd)
          (weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg (SmoothForm.mapCoeff
            (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1))
              circleLieGenerator) α)))
        (SmoothForm.mpullback Prod.fst contMDiff_fst
          (SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
            (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff
            hα.curvature)) := by
  set W := weinsteinForm σ μ hμ.toIsMomentMap.contMDiff_of_neg (SmoothForm.mapCoeff
    (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator) α)
  set K := SmoothForm.mpullback (Prod.fst (β := F)) (contMDiff_fst (I := IB.prod (𝓡 1)) (J := IF))
    (SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff hα.curvature)
  set m := (circleMomentFunction hμ).comp
    (ContMDiffMap.snd (I := IB.prod (𝓡 1)) (M := ManifoldTotalSpace Circle P) (I' := IF))
  -- `F_α ∧ F_α` is a `4`-form on `B`, of dimension at most `3`.
  have hKK : SmoothForm.wedge K K = 0 := by
    rw [← SmoothForm.mpullback_wedge, ← SmoothForm.mpullback_wedge,
      SmoothForm.eq_zero_of_finrank_lt (by omega) (SmoothForm.wedge hα.curvature hα.curvature),
      map_zero, map_zero]
  -- `W - m K` is `σ` pulled back pointwise to the tangent space of `F`, of dimension at most `3`,
  -- so its square vanishes.
  have haa : SmoothForm.wedge (W - SmoothForm.funSMulₗ m K) (W - SmoothForm.funSMulₗ m K) = 0 := by
    refine SmoothBundleForm.ext fun p v ↦ ?_
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      SmoothBundleForm.sub_apply, hα.weinsteinForm_apply hμ]
    simp only [SmoothForm.coe_funSMulₗ, K, m, ContMDiffMap.comp_apply, ContMDiffMap.snd_apply,
      circleMomentFunction_apply, add_sub_cancel_right]
    rw [← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
      ContinuousAlternatingMap.eq_zero_of_finrank_lt
        (ContinuousAlternatingMap.pairedWedge _ _ (σ.val p.2) (σ.val p.2)) (by simpa using hF)]
    simp
  rw [show W = (W - SmoothForm.funSMulₗ m K) + SmoothForm.funSMulₗ m K from
    (sub_add_cancel _ _).symm]
  simp only [map_add, LinearMap.add_apply, SmoothForm.wedge_funSMulₗ_left,
    SmoothForm.wedge_funSMulₗ_right, haa, hKK, map_zero, zero_add, add_zero,
    SmoothForm.wedge_comm_of_even even_two K (W - SmoothForm.funSMulₗ m K)]
  rw [two_smul]

/-- **The square of the associated form of a circle bundle.** Let `α` be a circle connection form
on a principal `Circle`-bundle `P` over `B`, and let `Θ` be the associated form on `P ×_G F` of
`α ξ₀`, `ξ₀` being `circleLieGenerator`. If `B` and `F` have dimension at most `3`, then
`Θ ∧ Θ = 2 (μ̃ Θ) ∧ π^* F_α`, where `μ̃` is the function `[x, v] ↦ μ(v)(ξ₀)`, `π` the projection
of `P ×_G F` and `F_α` the curvature `hα.curvature` of `α` on `B`. -/
theorem IsCircleConnectionForm.wedge_associatedForm_self {σ : SmoothTwoForm IF F}
    {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : Circle, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (hB : Module.finrank ℝ EB < 4)
    (hF : Module.finrank ℝ EF < 4) :
    SmoothForm.wedge (associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα))
        (associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα)) =
      (2 : ℝ) • SmoothForm.wedge
        (SmoothForm.funSMulₗ (associatedMomentFunction IB P hμ)
          (associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα)))
        (SmoothForm.mpullback
          (ManifoldTotalSpace.projContMDiffMap ∞ F (AssociatedBundle Circle P F) IB IF)
          (ManifoldTotalSpace.projContMDiffMap ∞ F (AssociatedBundle Circle P F) IB IF).contMDiff
          hα.curvature) := by
  have hq := AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) IF (G := Circle) (F := F) (P := P)
  have hsub := AssociatedBundle.isSubmersion_chartedMk (n := ∞) (IB := IB) (IG := 𝓡 1)
    (IF := IF) (G := Circle) (F := F) (P := P) ENat.LEInfty.out
  -- Pull back to `P × F`, where the associated form is Weinstein's form.
  refine SmoothForm.mpullback_injective_of_surjective hq AssociatedBundle.surjective_chartedMk
    (fun x ↦ hsub.surjective_mfderiv (by simp) x) ?_
  rw [map_smul, SmoothForm.mpullback_wedge, SmoothForm.mpullback_wedge,
    SmoothForm.mpullback_funSMulₗ, mpullback_chartedMk_associatedForm,
    associatedMomentFunction_comp_chartedMk,
    SmoothForm.mpullback_mpullback_of_comp_eq _ _ contMDiff_fst
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff
      (funext fun x ↦ by simp)]
  exact hα.wedge_weinsteinForm_self hμ hB hF

end SymplecticGeometry

end
