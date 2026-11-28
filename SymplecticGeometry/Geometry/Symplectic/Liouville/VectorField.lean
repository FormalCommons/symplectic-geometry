/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.VectorField
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Analysis.ODE.Linear
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.DeRham.ConvexPrimitive
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Liouville vector fields: pullback, linearization at a zero, linear fields, local differences

Let `Φ : M' → M` be a smooth map, `σ` a smooth two-form on `M` and `X` a Liouville vector field
of `σ`. If a vector field `Y` on `M'` is `Φ`-related to `X`, that is `dΦ_x (Y x) = X (Φ x)` for
every `x`, then `Y` is a Liouville vector field of `Φ^* σ`
(`TauCeti.IsLiouvilleVectorField.mpullback`). The form need not be closed, the differential of
`Φ` need not be invertible, and the models are arbitrary models with corners, so this applies
for instance to the inclusion of a regular sublevel set, a manifold with boundary, into the
ambient manifold.

The proof applies the naturality of the Lie derivative along related fields,
`TauCeti.mpullback_mlieDerivForm_of_related`: `Φ^* (L_X σ) = L_Y (Φ^* σ)`.

At a zero `p` of a Liouville vector field `Z` of a two-form `σ`, the condition `L_Z σ = σ`, read
at `p`, says that the linearization `A` of `Z` (Tau Ceti's `TauCeti.sectionLinearization`)
satisfies `σ_p (A u, v) + σ_p (u, A v) = σ_p (u, v)`
(`TauCeti.IsLiouvilleVectorField.apply_sectionLinearization_add`). The Lie derivative at a zero
of the field involves only the derivative of the field (`TauCeti.mlieDerivForm_apply_of_eq_zero`),
so no regularity of `Z` or `σ` is needed. Along the flow of `A` the form `σ_p` then grows like
`e ^ t`, so it vanishes on the stable subspace of `A`
(`TauCeti.IsLiouvilleVectorField.apply_eq_zero_of_mem_stableSubspace`, by
`ContinuousLinearMap.apply_eq_zero_of_mem_stableSubspace`).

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
by Tau Ceti's `TauCeti.isLiouvilleVectorField_iff_mextDeriv_interior_eq`.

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
primitives of `σ`, so `ι_{X' - X} σ` is closed, and Tau Ceti's local primitives of closed
`1`-forms, `TauCeti.exists_contMDiff_isPrimitiveOn`, write it near `p` as `dg`; the function
`K` is `g - g p`. In the convention of `TauCeti.SmoothTwoForm.IsHamiltonianVectorField`,
`σ (X' - X, ·) = dK`. The same holds when `X'` is only defined on an open set `U`, seen as a
manifold, with `K` smooth on `U`
(`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens`): restrict `X` to `U`, where
it is a Liouville field of the restriction of `σ`
(`TauCeti.IsLiouvilleVectorField.mpullback_subtypeVal`), and apply the first statement there.
Where `X'` and `X` agree at `p`, as when both vanish there, `p` is a critical point of `K`
(`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens_of_eq`).

The same holds along a disc instead of at a point
(`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens_of_eq_image_closedBall`).
Let `ι : F → N` be a smooth embedding of a finite-dimensional normed space whose disc
`Δ = ι '' closedBall 0 1` lies in `U`, with `X' = X` at the points of `Δ` and on an open set `O`.
Then `K` can be taken smooth near `Δ`, with `K` and `dK` zero along `Δ`, and `K` zero near
`Δ ∩ O`. The closed form `ι_{X' - X} σ` on `U` vanishes along `Δ`, so its pullback to a ball
`B` of radius `r' > 1` that `ι` maps into `U` is `dh` with `h` zero on the closed unit ball
(`TauCeti.exists_mextDeriv_ofFunction_eq_of_convex_of_eq_zero`). The relative Poincaré lemma
along the embedding `B → U`, `TauCeti.SmoothEmbedding.exists_mextDeriv_eq_and_mpullback_eq`,
extends `h` to a primitive `K` of `ι_{X' - X} σ` near `Δ`. On `O` the form vanishes, so `K` is
locally constant there (Tau Ceti's `MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero`),
and it vanishes near each point of `Δ ∩ O`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.5
  (Liouville vector fields)
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.1, where Liouville fields are defined by `L_X ω = ω`. The identity at a zero is the
  derivative at `t = 0` of `e^t ω_p (v, w) = ω_p (e^{tA} v, e^{tA} w)`, the expansion of `ω_p`
  by the linearized flow in the proof of Proposition 11.9 (a). The radial field of
  Example 11.12 (1) and the field of Example 11.18 are linear Liouville fields. The local
  Hamiltonian of the difference of two Liouville fields is the first step of the proof of
  Lemma 12.9, and the fields `X + t • Z`, with `Z` Hamiltonian, are those of its cut-off step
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

section Linearization

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [I.Boundaryless] [IsManifold I 1 N]

/-- **The linearized Liouville identity.** Let `Z` be a Liouville vector field of a two-form `σ`
(`L_Z σ = σ`) on a boundaryless manifold, and let `p` be a zero of `Z`, with linearization `A`.
Then `σ_p (A u, v) + σ_p (u, A v) = σ_p (u, v)` for all tangent vectors `u`, `v` at `p`: the
Lie derivative at a zero of the field is read off its linearization. -/
theorem IsLiouvilleVectorField.apply_sectionLinearization_add {σ : RoughForm I N ℝ 2}
    {Z : (x : N) → TangentSpace I x} (hZ : IsLiouvilleVectorField σ Z) {p : N} (hp : Z p = 0)
    (u v : TangentSpace I p) :
    σ p ![sectionLinearization (F := E) I id Z p u, v] +
        σ p ![u, sectionLinearization (F := E) I id Z p v] = σ p ![u, v] := by
  conv_rhs => rw [← isLiouvilleVectorField_iff.1 hZ]
  rw [mlieDerivForm_apply_of_eq_zero hp, Fin.sum_univ_two,
    sectionLinearization_apply_eq_vectorFieldChartDerivative,
    sectionLinearization_apply_eq_vectorFieldChartDerivative]
  -- Each entry of the updated pairs is computed by `Function.update` on `Fin 2`; the entries are
  -- tangent vectors at `p`, which `simp` does not match against vectors of `E`.
  congr 2 <;> funext i <;> fin_cases i <;> rfl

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
  ext v
  refine (lieDerivForm_apply _ v).trans ?_
  rw [Fin.sum_univ_two]
  -- The form, read in the model space, is the constant map `u ↦ σ (u 0) (u 1)`.
  set W : V → V [⋀^Fin 2]→L[ℝ] ℝ := σ.constSmooth.val
  have h (y : V) (u : Fin 2 → V) : W y u = σ (u 0) (u 1) := by
    have hu : u = ![u 0, u 1] := (FinVec.etaExpand_eq u).symm
    rw [hu]
    exact (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (σ.constSmooth_apply y (u 0) (u 1))
  have hc : W = fun _ ↦ W x := funext fun y ↦ by ext u; rw [h, h]
  rw [hc]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, h]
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
  Subtype.ext <| by
    rw [mextDerivₗ_apply, SmoothTwoForm.coe_interiorₗ]
    exact (isLiouvilleVectorField_iff_mextDeriv_interior_eq σ.mdifferentiable
      (X.contMDiff.mdifferentiable (by simp)) ((SmoothForm.isClosed_def _).1 hσ)).1 hX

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
  have hcl : mextDeriv (β' - β).val = 0 := by
    rw [← mextDerivₗ_apply, map_sub, mextDerivₗ_interiorₗ hσ hX'σ, mextDerivₗ_interiorₗ hσ hXσ,
      sub_self, ZeroMemClass.coe_zero]
  obtain ⟨g, hg, V, hpV, hgV⟩ := exists_contMDiff_isPrimitiveOn le_top (β' - β).isSmoothForm hcl p
  have hK := hgV.add_const (-g p)
  refine ⟨V, hK.isOpen, hpV, fun y ↦ g y + -g p, hg.add contMDiff_const, add_neg_cancel _,
    fun x hx v ↦ ?_⟩
  rw [mvfderiv_apply_eq_mfderiv_apply, ← mextDeriv_ofFunction_apply, hK.mextDeriv_eq x hx]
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
  classical
  -- Restrict `X` to `U`, where it is a Liouville field of the restriction of `σ`.
  set Y := VectorField.mpullback I I (Subtype.val : U → N) X
  have hY : ContMDiff I I.tangent ∞ (T% Y) :=
    VectorField.contMDiff_mpullback_subtypeVal hX.contMDiffOn
  have hYσ := hXσ.mpullback_subtypeVal hX U
  obtain ⟨W, hW, hpW, g, hg, hgp, hgW⟩ :=
    exists_eval₂_sub_eq_mvfderiv (hσ.mpullback _ contMDiff_subtypeVal) hY hYσ hX' hX'σ ⟨p, hp⟩
  -- `K` is `g` on `U`, extended by `0`.
  set K : N → ℝ := fun x ↦ if hx : x ∈ U then g ⟨x, hx⟩ else 0
  have hK : K ∘ (Subtype.val : U → N) = g := funext fun y ↦ dite_eq_left y.property
  refine ⟨⟨Subtype.val '' W, U.isOpen.isOpenMap_subtypeVal W hW⟩,
    by rintro _ ⟨y, -, rfl⟩; exact y.property, ⟨⟨p, hp⟩, hpW, rfl⟩, K,
    contMDiff_subtype_iff.1 (by rwa [← hK] at hg), by simp [K, hp, hgp], ?_⟩
  rintro _ ⟨y, hyW, rfl⟩ v
  rw [← Manifold.mvfderiv_comp_subtype_val K y, hK]
  refine Eq.trans ?_ (hgW y hyW v)
  -- The tangent spaces of `U` at `y` and of `N` at `↑y` are both `E`, which `rw` does not see
  -- through, so the two sides are matched term by term.
  exact congrArg₂ (· - ·) (SmoothForm.eval₂_mpullback_subtypeVal σ y _ v).symm
    ((SmoothForm.eval₂_mpullback_subtypeVal σ y _ v).trans
      (congrArg (SmoothBundleForm.eval₂ σ (y : N) · v)
        (VectorField.mpullback_subtypeVal_apply X y))).symm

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
  classical
  -- Restrict `X` to `U`, where it is a Liouville field of the restriction of `σ`.
  set σU : SmoothTwoForm I U :=
    SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ
  set Y := VectorField.mpullback I I (Subtype.val : U → N) X
  have hY : ContMDiff I I.tangent ∞ (T% Y) :=
    VectorField.contMDiff_mpullback_subtypeVal hX.contMDiffOn
  have hYσ := hXσ.mpullback_subtypeVal hX U
  have hσU : σU.IsClosed := hσ.mpullback _ contMDiff_subtypeVal
  -- The closed one-form `ι_{X' - X} σ` on `U`.
  obtain ⟨θ, hθdef⟩ : ∃ θ : SmoothForm I U ℝ 1,
      θ = σU.interiorₗ ⟨X', hX'⟩ - σU.interiorₗ ⟨Y, hY⟩ := ⟨_, rfl⟩
  have hθ : θ.IsClosed := by
    have h1 := mextDerivₗ_interiorₗ hσU (X := ⟨X', hX'⟩) hX'σ
    have h2 := mextDerivₗ_interiorₗ hσU (X := ⟨Y, hY⟩) hYσ
    rw [SmoothForm.isClosed_def, ← mextDerivₗ_apply, hθdef, map_sub, h1, h2, sub_self,
      ZeroMemClass.coe_zero]
  have hθv (y : U) (v : TangentSpace I y) : θ.val y ![v] =
      SmoothBundleForm.eval₂ σ y (X' y) v - SmoothBundleForm.eval₂ σ y (X y) v := by
    have h : θ.val y ![v] =
        SmoothBundleForm.eval₂ σU y (X' y) v - SmoothBundleForm.eval₂ σU y (Y y) v := by
      rw [hθdef]
      simp [SmoothBundleForm.eval₂_apply, RoughForm.interior_apply]
    -- The tangent spaces of `U` at `y` and of `N` at `↑y` are both `E`, which `rw` does not see
    -- through, so the two sides are matched term by term.
    exact h.trans (congrArg₂ (· - ·) (SmoothForm.eval₂_mpullback_subtypeVal σ y _ v)
      ((SmoothForm.eval₂_mpullback_subtypeVal σ y _ v).trans
        (congrArg (SmoothBundleForm.eval₂ σ (y : N) · v)
          (VectorField.mpullback_subtypeVal_apply X y))))
  have hθ0 (y : U) (hy : X' y = X y) : θ.val y = 0 := by
    ext w
    rw [show w = ![w 0] from (FinVec.etaExpand_eq w).symm, hθv, hy, sub_self]
    exact (congrFun ContinuousAlternatingMap.coe_zero _).symm
  -- A ball `B` of radius `r' > 1` that `ι` maps into `U`.
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : F) 1).exists_thickening_subset_open
    (U.isOpen.preimage hι.contMDiff.continuous) (image_subset_iff.1 hΔ)
  rw [thickening_closedBall hδ zero_le_one] at hδU
  set B : Opens F := ⟨ball 0 (δ + 1), isOpen_ball⟩
  -- The restriction of `ι` to `B`, as a smooth embedding into `U`.
  let ι' : SmoothEmbedding 𝓘(ℝ, F) I ∞ B N :=
    (SmoothEmbedding.ofIsSmoothEmbedding ι hι).compLocalDiffeomorph (Subtype.val : B → F)
      isLocalDiffeomorph_subtype_val Topology.IsEmbedding.subtypeVal
  have hι' (z : B) : ι' z = ι z := by
    rw [SmoothEmbedding.compLocalDiffeomorph_apply, SmoothEmbedding.ofIsSmoothEmbedding_apply]
  have hBU (z : B) : ι' z ∈ U := hι' z ▸ hδU z.property
  let j := ι'.codRestrict U hBU
  have hj (z : B) : (j z : N) = ι z :=
    (SmoothEmbedding.val_codRestrict_apply ι' U hBU z).trans (hι' z)
  -- `θ` vanishes at the points of the disc, so its pullback to `B` is `dh` with `h = 0` there.
  have hB1 {z : F} (hz : z ∈ closedBall (0 : F) 1) : z ∈ B :=
    mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) (by linarith))
  have hjΔ (z : B) (hz : (z : F) ∈ closedBall 0 1) : X' (j z) = X (j z) := by
    have he : j z = ⟨ι z, hΔ ⟨z, hz, rfl⟩⟩ := Subtype.ext (hj z)
    rw [he]
    exact hXΔ (ι z) ⟨z, hz, rfl⟩
  obtain ⟨h, hh, hdh, hh0⟩ := exists_mextDeriv_ofFunction_eq_of_convex_of_eq_zero
    (convex_ball (0 : F) (δ + 1)) (convex_closedBall 0 1) (fun _ ↦ hB1)
    (hθ.mpullback _ j.contMDiff) fun z hz ↦ by
      rw [SmoothForm.coe_mpullback]
      ext w
      rw [mpullback_apply, hθ0 _ (hjΔ z hz)]
      simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  let β : SmoothForm 𝓘(ℝ, F) B ℝ 0 :=
    ⟨RoughForm.ofFunction _ h, (isSmoothForm_ofFunction_iff.2 hh).mem_smoothBundleForms⟩
  have hβ : mextDerivₗ 𝓘(ℝ, F) 0 β = SmoothForm.mpullback j j.contMDiff θ :=
    Subtype.ext ((mextDerivₗ_apply _ _ β).trans hdh)
  obtain ⟨W, hW, hjW, γ, hγs, hdγ, hγj⟩ := j.exists_mextDeriv_eq_and_mpullback_eq hθ hβ
  rw [RoughForm.eq_ofFunction γ] at hγs hdγ hγj
  -- `K` is the function of `γ` on `U`, extended by `0`.
  set KU : U → ℝ := fun y ↦ γ y 0
  set K : N → ℝ := fun x ↦ if hx : x ∈ U then KU ⟨x, hx⟩ else 0
  have hK : K ∘ (Subtype.val : U → N) = KU := funext fun y ↦ dite_eq_left y.property
  have hKU (y : U) (hy : y ∈ W) : ContMDiffAt I 𝓘(ℝ) ∞ KU y :=
    contMDiffAt_ofFunction_iff.1 (hγs y hy)
  let V : Opens N := ⟨Subtype.val '' W, U.isOpen.isOpenMap_subtypeVal W hW⟩
  have hVU : V ≤ U := by rintro _ ⟨y, -, rfl⟩; exact y.property
  have hΔV : ι '' closedBall 0 1 ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨j ⟨z, hB1 hz⟩, hjW ⟨_, rfl⟩, hj _⟩
  have hdK (x : N) (hx : x ∈ V) (v : TangentSpace I x) :
      SmoothBundleForm.eval₂ σ x (X' ⟨x, hVU hx⟩) v - SmoothBundleForm.eval₂ σ x (X x) v =
        mvfderiv I K x v := by
    obtain ⟨y, hyW, rfl⟩ := hx
    have h := congrArg (· ![v]) (hdγ y hyW)
    simp only [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply] at h
    rw [← Manifold.mvfderiv_comp_subtype_val K y, hK]
    exact (hθv y v).symm.trans h.symm
  have hKV : ContMDiffOn I 𝓘(ℝ) ∞ K V := by
    rintro _ ⟨y, hy, rfl⟩
    have h : ContMDiffAt I 𝓘(ℝ) ∞ (fun x : U ↦ K x) y := by
      rw [show (fun x : U ↦ K x) = KU from hK]; exact hKU y hy
    exact (contMDiffAt_subtype_iff.1 h).contMDiffWithinAt
  have hKΔ (x : N) (hx : x ∈ ι '' closedBall 0 1) : K x = 0 := by
    obtain ⟨z, hz, rfl⟩ := hx
    have h1 := congrFun hK (j ⟨z, hB1 hz⟩)
    have h2 := congrArg (fun φ ↦ φ ⟨z, hB1 hz⟩ 0) hγj
    simp only [mpullback_apply, RoughForm.ofFunction_apply] at h2
    rw [Function.comp_apply, hj] at h1
    rw [h1, h2]
    exact (RoughForm.ofFunction_apply h _ _).trans (hh0 _ hz)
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
