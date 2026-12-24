/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Symplectic.Manifold.StronglyNondegenerate

/-!
# Regularity of Hamiltonian vector fields, and Hamiltonians with zero vector field

For a nondegenerate two-form `σ` on a manifold modelled on a finite-dimensional space, every
Hamiltonian vector field `X` of a `C^(n+1)` function `f`, that is every `X` with `ι_X σ = df`, is a
`C^n` vector field, for `n ≤ ∞`
(`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_of_isHamiltonianVectorField`). Since `σ` is
nondegenerate, `X` is the Hamiltonian vector field `X_f`
(`TauCeti.SmoothTwoForm.IsNondegenerate.isHamiltonianVectorField_iff_eq`), whose regularity is
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_hamiltonianVectorField`.

For any two-form, the zero field is a Hamiltonian vector field of every locally constant function
(`TauCeti.SmoothTwoForm.isHamiltonianVectorField_zero_of_isLocallyConstant`). This follows from
Tau Ceti's `TauCeti.SmoothTwoForm.isHamiltonianVectorField_zero_iff`, by which the zero field is a
Hamiltonian vector field of `f` exactly when `df` vanishes everywhere, and from Tau Ceti's
`IsLocallyConstant.mvfderiv_eq_zero`, by which it does for a locally constant `f`; for constant
functions it is Tau Ceti's `TauCeti.SmoothTwoForm.isHamiltonianVectorField_const`, and the
Hamiltonian vector field of a constant function, being the zero section, is smooth
(`TauCeti.SmoothTwoForm.contMDiff_hamiltonianVectorField_const`). The
Hamiltonian vector field `X_f` vanishes off the topological support of `f`
(`TauCeti.SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport`), as Tau Ceti's
`TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport` says on a vector space.

A scalar moves from the form to the vector field: `X` is a Hamiltonian vector field of `f` for
`c • σ` exactly when `c • X` is one for `σ`
(`TauCeti.SmoothTwoForm.isHamiltonianVectorField_smul_iff`), for every real `c`, since both
conditions say `c σ(X, v) = df(v)`.

Adding to `σ` a two-form that pairs a Hamiltonian vector field with every tangent vector to zero
keeps it a Hamiltonian vector field of the same function
(`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.add_of_eval₂_eq_zero`).

Hamiltonian vector fields of differentiable functions sum over a finite set, with the Hamiltonians
summed (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.sum`), by induction from Tau Ceti's
`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.add`.

For a closed `σ`, a differentiable Hamiltonian vector field `X` of a `C²` function `f` preserves
`σ`: `L_X σ = 0` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mlieDerivForm_eq_zero`). By
Cartan's formula for closed forms, Tau Ceti's
`TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior`, `L_X σ = d(ι_X σ) = d(df) = 0`. For a
smooth field and a smooth function this also follows from Tau Ceti's
`TauCeti.SmoothTwoForm.mem_symplecticVectorFields_of_isHamiltonianVectorField` and
`TauCeti.SmoothTwoForm.mem_symplecticVectorFields_iff_mlieDerivForm_eq_zero`.

On a finite-dimensional Hausdorff manifold, the Hamiltonian vector field can be prescribed at a
point `x` where the flat map of `σ` is invertible, by a smooth Hamiltonian that vanishes at `x` and
is compactly supported in any given neighbourhood of `x`
(`TauCeti.SmoothTwoForm.exists_hasCompactSupport_hamiltonianVectorField_eq`). The Hamiltonian is
the one of Tau Ceti's `TauCeti.exists_contMDiff_hasCompactSupport_mvfderiv_eq` with differential
`σ_x(v, ·)` at `x`; this adapts the proof of Tau Ceti's parametric
`TauCeti.SmoothTwoForm.exists_contMDiff_hamiltonianVectorField_eq`, without the parameter.

By `contMDiffWithinAt_hamiltonianVectorField_uncurry_of_mvfderiv_of_isInvertible`,
in the namespace `TauCeti.SmoothTwoForm`, the Hamiltonian vector fields of a family
`H : N → M → ℝ` are `C^n` within a set `S ⊆ N × M` at a point `q` where the flat map of `σ` at
`q.2` is invertible, as soon as the differentials `(p, x) ↦ d(H p)_x` in the point of `M` are:
nothing more is asked of `H` in the parameter. The proof adapts that of Tau Ceti's
`TauCeti.SmoothTwoForm.contMDiffAt_hamiltonianVectorField_uncurry_of_isInvertible`: the
contraction inverse of `σ` is applied to the differentials. For a family that is jointly
`C^(n+1)` within `S' × M`, for any set `S'` of parameters, the differentials are jointly `C^n`
there (`ContMDiffWithinAt.contMDiffWithinAt_totalSpaceMk_mvfderiv_uncurry`), so the Hamiltonian
vector fields are jointly `C^n` within `S' × M`
(`TauCeti.SmoothTwoForm.contMDiffWithinAt_hamiltonianVectorField_uncurry_of_isInvertible`), and at
every point when `σ` is nondegenerate and `E` is finite-dimensional
(`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffWithinAt_hamiltonianVectorField_uncurry`).

The results extend Tau Ceti's file of the same path, in its namespace.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.1
  (a Hamiltonian vector field preserves the symplectic form)
-/

public section

open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {f : M → ℝ}

/-- The zero vector field is a Hamiltonian vector field of every locally constant function. -/
theorem isHamiltonianVectorField_zero_of_isLocallyConstant (hf : IsLocallyConstant f) :
    σ.IsHamiltonianVectorField f 0 :=
  isHamiltonianVectorField_zero_iff.2 hf.mvfderiv_eq_zero

/-- The Hamiltonian vector field of a constant function is a `C^n` section of the tangent bundle,
for every `n`: it is the zero section, by Tau Ceti's
`TauCeti.SmoothTwoForm.hamiltonianVectorField_const`, whose fibre part is `0` in every
trivialization. -/
theorem contMDiff_hamiltonianVectorField_const (σ : SmoothTwoForm I M) (c : ℝ)
    {n : WithTop ℕ∞} :
    ContMDiff I I.tangent n fun x : M ↦
      (⟨x, σ.hamiltonianVectorField (fun _ ↦ c) x⟩ : TangentBundle I M) := by
  intro x₀
  rw [hamiltonianVectorField_const, Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
  exact congrArg Prod.snd ((trivializationAt E (TangentSpace I) x₀).zeroSection ℝ hx)

/-- The Hamiltonian vector field vanishes off the topological support of the Hamiltonian. -/
theorem hamiltonianVectorField_eq_zero_of_notMem_tsupport {x : M} (hx : x ∉ tsupport f) :
    σ.hamiltonianVectorField f x = 0 :=
  hamiltonianVectorField_eq_zero_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)

/-- **Moving a scalar from the form to the vector field.** `X` is a Hamiltonian vector field of
`f` for `c • σ` exactly when `c • X` is one for `σ`. -/
theorem isHamiltonianVectorField_smul_iff {c : ℝ} {X : (x : M) → TangentSpace I x} :
    (c • σ).IsHamiltonianVectorField f X ↔ σ.IsHamiltonianVectorField f (c • X) := by
  simp only [isHamiltonianVectorField_iff, SmoothForm.eval₂_smul, Pi.smul_apply,
    SmoothBundleForm.eval₂_smul_left]

/-- If `X` is a Hamiltonian vector field of `f` for `σ` and the two-form `τ` pairs `X` with every
tangent vector to zero, then `X` is a Hamiltonian vector field of `f` for `σ + τ`. -/
theorem IsHamiltonianVectorField.add_of_eval₂_eq_zero {τ : SmoothTwoForm I M}
    {X : (x : M) → TangentSpace I x} (hX : σ.IsHamiltonianVectorField f X)
    (hτ : ∀ x v, SmoothBundleForm.eval₂ τ x (X x) v = 0) :
    (σ + τ).IsHamiltonianVectorField f X :=
  isHamiltonianVectorField_iff.2 fun x v ↦ by
    rw [SmoothBundleForm.eval₂_add, hτ, add_zero, isHamiltonianVectorField_iff.1 hX]

/-- **Hamiltonian vector fields sum.** If, for each `i ∈ s`, `X i` is a Hamiltonian vector field
of the differentiable function `f i`, then `∑ i ∈ s, X i` is a Hamiltonian vector field of
`∑ i ∈ s, f i`. -/
theorem IsHamiltonianVectorField.sum {ι : Type*} {s : Finset ι} {f : ι → M → ℝ}
    {X : ι → (x : M) → TangentSpace I x} (hX : ∀ i ∈ s, σ.IsHamiltonianVectorField (f i) (X i))
    (hf : ∀ i ∈ s, MDifferentiable I 𝓘(ℝ) (f i)) :
    σ.IsHamiltonianVectorField (∑ i ∈ s, f i) (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isHamiltonianVectorField_zero_iff.2 fun x ↦ by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (hX a (s.mem_insert_self a)).add (ih (fun i hi ↦ hX i (s.mem_insert_of_mem hi))
      fun i hi ↦ hf i (s.mem_insert_of_mem hi)) (hf a (s.mem_insert_self a))
      (MDifferentiable.sum fun i hi ↦ hf i (s.mem_insert_of_mem hi))

/-- **A Hamiltonian vector field preserves a closed form.** If `σ` is closed and `X` is a
differentiable Hamiltonian vector field of a `C²` function `f`, then `L_X σ = 0`. -/
theorem IsHamiltonianVectorField.mlieDerivForm_eq_zero {X : (x : M) → TangentSpace I x}
    (hX : σ.IsHamiltonianVectorField f X) (hσ : σ.IsClosed) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M))) :
    mlieDerivForm X σ.val = 0 := by
  rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior hXd hσ,
    isHamiltonianVectorField_iff_interior_eq.1 hX, mextDeriv_mextDeriv_ofFunction hf]

/-- **A compactly supported Hamiltonian with prescribed field at a point.** On a
finite-dimensional Hausdorff manifold, if the flat map of `σ` at `x` is invertible, then for every
tangent vector `v` at `x` and every neighbourhood `U` of `x` there is a smooth function `G`, zero at
`x` and compactly supported in `U`, whose Hamiltonian vector field at `x` is `v`. -/
theorem exists_hasCompactSupport_hamiltonianVectorField_eq [FiniteDimensional ℝ E] [T2Space M]
    {x : M} (hσ : (σ.flat x).IsInvertible) (v : TangentSpace I x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ U ∧ G x = 0 ∧
      σ.hamiltonianVectorField G x = v := by
  obtain ⟨G, hG, hGc, hGU, hG0, hGd⟩ :=
    exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x (0 : ℝ) (σ.flat x v) hU
  exact ⟨G, hG, hGc, hGU, hG0, by rw [hamiltonianVectorField_def, hGd, hσ.inverse_apply_self]⟩

/-- **Joint regularity of Hamiltonian vector fields of a family, from that of its differentials.**
On a Banach manifold, let `H : N → M → ℝ` be a family of functions whose differentials
`(p, x) ↦ d(H p)_x`, as a map into the bundle of linear maps `TangentSpace I x →L[ℝ] ℝ` lying over
the projection `N × M → M`, are `C^n` within a set `S ⊆ N × M` at `q`, and let the flat map of `σ`
at `q.2` be invertible. Then the Hamiltonian vector fields `(p, x) ↦ X_{H p}(x)` are `C^n` within
`S` at `q`, for `n ≤ ∞`. Nothing is asked of `H` beyond the regularity of its differentials in the
point of `M`. -/
theorem contMDiffWithinAt_hamiltonianVectorField_uncurry_of_mvfderiv_of_isInvertible
    [CompleteSpace E] {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {H : N → M → ℝ} {S : Set (N × M)} {q : N × M}
    (hσq : (σ.flat q.2).IsInvertible)
    (hH : ContMDiffWithinAt (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun q : N × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q.2 (mvfderiv I (H q.1) q.2)) S q) :
    ContMDiffWithinAt (J.prod I) I.tangent n
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M))
      S q := by
  refine (((((contMDiffAt_inverse_flat hσq).of_le hn).comp q
    contMDiffAt_snd).contMDiffWithinAt).clm_bundle_apply hH).congr (fun p _ ↦ ?_) ?_ <;>
  rw [hamiltonianVectorField_def]

/-- **Joint regularity of Hamiltonian vector fields of a family, within a set of parameters.**
On a Banach manifold, let `H : N → M → ℝ` be a family of Hamiltonians which is jointly `C^(n+1)`
within `S × M` at a point `q` with `q.1 ∈ S`, and let the flat map of `σ` at `q.2` be invertible.
Then the Hamiltonian vector fields `(p, x) ↦ X_{H p}(x)` are jointly `C^n` within `S × M` at `q`,
for `n ≤ ∞`. Only the point of `M` is differentiated, so `S` may be any set of parameters; for an
open `S` this is Tau Ceti's
`TauCeti.SmoothTwoForm.contMDiffAt_hamiltonianVectorField_uncurry_of_isInvertible`. -/
theorem contMDiffWithinAt_hamiltonianVectorField_uncurry_of_isInvertible [CompleteSpace E]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {H : N → M → ℝ} {S : Set N} {q : N × M}
    (hσq : (σ.flat q.2).IsInvertible)
    (hH : ContMDiffWithinAt (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry H) (S ×ˢ Set.univ) q)
    (hq : q.1 ∈ S) :
    ContMDiffWithinAt (J.prod I) I.tangent n
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M))
      (S ×ˢ Set.univ) q :=
  contMDiffWithinAt_hamiltonianVectorField_uncurry_of_mvfderiv_of_isInvertible hn hσq
    (hH.contMDiffWithinAt_totalSpaceMk_mvfderiv_uncurry hq)

end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {f : M → ℝ} {X : (x : M) → TangentSpace I x}

/-- **Regularity of Hamiltonian vector fields.** For a nondegenerate two-form `σ` on a manifold
modelled on a finite-dimensional space, a Hamiltonian vector field of a `C^(n+1)` function is a
`C^n` vector field, for `n ≤ ∞`. -/
theorem contMDiff_of_isHamiltonianVectorField (h : σ.IsNondegenerate) {n : WithTop ℕ∞}
    (hn : n ≤ ∞) (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hX : σ.IsHamiltonianVectorField f X) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) := by
  obtain rfl := h.isHamiltonianVectorField_iff_eq.1 hX
  exact h.contMDiff_hamiltonianVectorField hn hf

/-- **Joint regularity of Hamiltonian vector fields of a family, within a set of parameters.**
Let `σ` be a nondegenerate two-form on `M`, whose model space is finite-dimensional, and let
`H : N → M → ℝ` be a family of Hamiltonians which is jointly `C^(n+1)` within `S × M` at a point
`q` with `q.1 ∈ S`. Then the Hamiltonian vector fields `(p, x) ↦ X_{H p}(x)` are jointly `C^n`
within `S × M` at `q`, for `n ≤ ∞`. Only the point of `M` is differentiated, so `S` may be any
set of parameters; for an open `S` this is Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffAt_hamiltonianVectorField_uncurry`. -/
theorem contMDiffWithinAt_hamiltonianVectorField_uncurry (h : σ.IsNondegenerate)
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {H : N → M → ℝ} {S : Set N} {q : N × M}
    (hH : ContMDiffWithinAt (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry H) (S ×ˢ Set.univ) q)
    (hq : q.1 ∈ S) :
    ContMDiffWithinAt (J.prod I) I.tangent n
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M))
      (S ×ˢ Set.univ) q :=
  contMDiffWithinAt_hamiltonianVectorField_uncurry_of_isInvertible hn (h.isInvertible_flat q.2)
    hH hq

end TauCeti.SmoothTwoForm.IsNondegenerate

end
