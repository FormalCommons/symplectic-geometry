/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import SymplecticGeometry.Analysis.Normed.Module.Multilinear.InsertSum

/-!
# Iterated derivatives for a connection on the model space

Let `E` and `F` be normed spaces over `𝕜`. A field `Γ : E → (E →L[𝕜] E →L[𝕜] E)` of
Christoffel symbols defines a connection `∇_u w = Dw(u) + Γ(u) w` on the tangent bundle of `E`,
and a field `A : E → (E →L[𝕜] F →L[𝕜] F)` defines a connection `∇_u f = Df(u) + A(u) f` on the
trivial bundle with fibre `F`. Their iterated covariant derivatives, read in these
trivializations, are the maps `iteratedConnectionFDeriv Γ A j f : E → (E [×j]→L[𝕜] F)` given by
`∇̂⁰ f = f` and

`∇̂ʲ⁺¹ f (z) (u₀, u) = D(∇̂ʲ f)(z)(u₀)(u) + A(z)(u₀)(∇̂ʲ f (z)(u))`
`  - ∑ᵢ ∇̂ʲ f (z)(u₁, …, Γ(z)(u₀)(uᵢ), …, uⱼ)`,

the evaluation rule of the connection induced on multilinear maps
(`iteratedConnectionFDeriv_succ_apply`). For `Γ = 0` and `A = 0` they are Mathlib's
`iteratedFDeriv` (`iteratedConnectionFDeriv_zero_zero`).

Tau Ceti's `TauCeti.SeibergWitten.iteratedCovariantDeriv`
(`TauCeti/Analysis/PDE/SeibergWitten/IteratedCovariantDeriv.lean`) is the case `𝕜 = ℝ`,
`F = ℂ`, `Γ = 0` and `A(z)(u) = i b(z)(u)` for a real one-form `b`. The library needs the
general one: in a chart of a manifold the Levi-Civita connection has nonzero Christoffel symbols,
the fibre may be any space (the bundle of linear maps carrying `∂̄ s`, for instance), and `Γ` is
only defined on a ball, so the regularity results below are local.

The connection and the Christoffel terms of the recursion are continuous bilinear maps of the
field and of the previous derivative (`iteratedConnectionFDeriv.connectionTerm`, of norm at most
`1`, and `iteratedConnectionFDeriv.christoffelTerm`, of norm at most `j` at order `j`), so that
the Leibniz rule for bilinear maps bounds their derivatives. The Christoffel term is built from
`ContinuousMultilinearMap.insertSum`. The norm bounds are stated with Tau Ceti's shortcuts
`TauCeti.instNormedAddCommGroupBilinOp` and `TauCeti.instNormedSpaceBilinOp`, which instance
search needs on these spaces of bilinear maps; files that use the bounds switch them on with
`attribute [local instance]`.

## Main definitions

* `SymplecticGeometry.iteratedConnectionFDeriv Γ A j f`: the `j`-th iterated derivative of `f`
  for the connections given by `Γ` and `A`.
* `SymplecticGeometry.iteratedConnectionFDeriv.connectionTerm` and
  `SymplecticGeometry.iteratedConnectionFDeriv.christoffelTerm`: the two lower order terms of the
  recursion, as continuous bilinear maps.
* `SymplecticGeometry.homConnectionField Γ A`: the field `B ↦ A ∘ B - B ∘ Γ` of the connection
  that `Γ` and `A` induce on the trivial bundle with fibre `E →L[𝕜] F`, with its regularity
  lemmas `SymplecticGeometry.contDiffOn_homConnectionField` and its variants.

## Main results

* `SymplecticGeometry.iteratedConnectionFDeriv_succ_apply`: the recursion, evaluated.
* `SymplecticGeometry.iteratedConnectionFDeriv_succ_eq` and
  `SymplecticGeometry.fderiv_iteratedConnectionFDeriv`: the recursion as an equality of
  functions, and solved for the derivative of `∇̂ʲ f`.
* `SymplecticGeometry.iteratedConnectionFDeriv.norm_connectionTerm_le` and
  `SymplecticGeometry.iteratedConnectionFDeriv.norm_christoffelTerm_le`: the norm bounds.
* `SymplecticGeometry.contDiffAt_iteratedConnectionFDeriv` and
  `SymplecticGeometry.contDiffOn_iteratedConnectionFDeriv`: if `f` is `C^(j + m)` and `Γ`, `A`
  are `C^(j + m - 1)` near a point (on an open set), then `∇̂ʲ f` is `Cᵐ` near it (on it).
* `SymplecticGeometry.iteratedConnectionFDeriv_clm_apply` and
  `SymplecticGeometry.iteratedConnectionFDeriv_clm_apply_eventuallyEq`: a field
  `g : E → (F →L[𝕜] F')` that carries `d + A` to `d + A'` carries `∇̂ʲ f` to the iterated
  derivative of `y ↦ g(y)(f(y))` for `A'`: a change of trivialization of the fibre. For a
  constant `g = L`, an equivalence, `A'` is the conjugate `L A L⁻¹`
  (`SymplecticGeometry.iteratedConnectionFDeriv_conjContinuousAlgEquiv_apply`).
* `SymplecticGeometry.iteratedConnectionFDeriv_succ_sub_iteratedFDeriv_eventuallyEq` and
  `SymplecticGeometry.jetNormAt_iteratedConnectionFDeriv_succ_sub_iteratedFDeriv_le`: the
  recursion for `∇̂ʲ f - Dʲ f`, and the bound of the jet norms it gives.
* `SymplecticGeometry.exists_jetNormAt_iteratedConnectionFDeriv_sub_iteratedFDeriv_le`: if `f` is
  `C^r` and `Γ`, `A` are `C^(r-1)` at `z` with `(r-1)`-jet norms at most `B`, the `m`-jet norm of
  `∇̂ʲ f - Dʲ f` at `z` is at most a constant times the `(j + m - 1)`-jet norm of `f`, for
  `j + m ≤ r`, and its case `m = 0`,
  `SymplecticGeometry.norm_iteratedConnectionFDeriv_sub_iteratedFDeriv_le`.
* `SymplecticGeometry.exists_sum_norm_iteratedConnectionFDeriv_le_jetNormAt` and
  `SymplecticGeometry.exists_jetNormAt_le_sum_norm_iteratedConnectionFDeriv`: under the same
  hypotheses, `∑_{j ≤ r} ‖∇̂ʲ f (z)‖` and the `r`-jet norm of `f` at `z` bound each other.
  The constants depend only on `r` and `B`.

The definition and the regularity proofs follow Tau Ceti's `iteratedCovariantDeriv`,
`iteratedCovariantDeriv_succ_eq`, `fderiv_iteratedCovariantDeriv` and
`contDiff_iteratedCovariantDeriv`, with the Christoffel term added and the global smoothness
replaced by smoothness at a point or on an open set.

The proof of `iteratedConnectionFDeriv_clm_apply_eventuallyEq` follows the induction of Tau
Ceti's `TauCeti.SeibergWitten.iteratedCovariantDeriv_sub_phaseForm_mul`, which is the global
case `Γ = 0`, `F = F' = ℂ`, with `g` the multiplication by a circle-valued function; here the
identity holds near a point, so the induction carries it on a neighbourhood.

The comparison with the jet norm adapts the proof of Tau Ceti's
`TauCeti.SeibergWitten.exists_norm_iteratedFDeriv_le_of_norm_iteratedCovariantDeriv_le`, which
is one direction of it in the case `Γ = 0`, `F = ℂ`, `A = i b`: by induction on the order, the
recursion is differentiated and the derivatives of the two bilinear terms are bounded by the
Leibniz rule, here through the library's `jetNormAt_bilinear_le`. Here the induction bounds the
jet norms of the difference `∇̂ʲ f - Dʲ f` rather than those of `Dʲ f`, which gives both
directions at once, since the system is triangular with identity diagonal.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer (2018), Chapter 4: connections on tensor bundles and total covariant derivatives.
  Lee puts the new direction of differentiation in the last slot; here, as in Mathlib's
  `iteratedFDeriv`, it is the first. Operator norms do not see the order of the slots.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped Topology
open ContinuousMultilinearMap (insertSum insertSum_apply norm_insertSum_le)

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator norm group structure on `(E [×j]→L[𝕜] F) →L[𝕜] (E [×k]→L[𝕜] F)`, the
codomain of the bilinear maps below. Instance synthesis does not find it at the default depth
when it occurs as the codomain of a further continuous linear map, as in Tau Ceti's file on
`TauCeti.SeibergWitten.iteratedCovariantDeriv`, so it is provided as a private local instance
for the proofs of this file. -/
private local instance normedAddCommGroupCodomain (j k : ℕ) :
    NormedAddCommGroup ((E [×j]→L[𝕜] F) →L[𝕜] (E [×k]→L[𝕜] F)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The normed space structure on the same space, provided locally for the same reason. -/
private local instance normedSpaceCodomain (j k : ℕ) :
    NormedSpace 𝕜 ((E [×j]→L[𝕜] F) →L[𝕜] (E [×k]→L[𝕜] F)) :=
  ContinuousLinearMap.toNormedSpace

namespace iteratedConnectionFDeriv

variable (𝕜 E F) in
/-- The connection term `(a, T) ↦ ((u₀, u) ↦ a(u₀)(T(u)))` of the recursion, as a continuous
bilinear map. -/
def connectionTerm (j : ℕ) :
    (E →L[𝕜] F →L[𝕜] F) →L[𝕜] (E [×j]→L[𝕜] F) →L[𝕜] (E [×(j + 1)]→L[𝕜] F) :=
  compL 𝕜 (E [×j]→L[𝕜] F) _ _
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E)
        F).symm.toLinearIsometry.toContinuousLinearMap
    ∘L ((compL 𝕜 E (F →L[𝕜] F) (E [×j]→L[𝕜] F)) ∘L
      (compContinuousMultilinearMapL 𝕜 (fun _ : Fin j ↦ E) F F).flip).flip

@[simp]
theorem connectionTerm_apply (j : ℕ) (a : E →L[𝕜] F →L[𝕜] F) (T : E [×j]→L[𝕜] F)
    (u : Fin (j + 1) → E) :
    connectionTerm 𝕜 E F j a T u = a (u 0) (T (Fin.tail u)) :=
  (rfl)

variable (𝕜 E F) in
/-- The Christoffel term `(γ, T) ↦ ((u₀, u) ↦ ∑ᵢ T(u₁, …, γ(u₀)(uᵢ), …, uⱼ))` of the recursion,
as a continuous bilinear map. -/
def christoffelTerm (j : ℕ) :
    (E →L[𝕜] E →L[𝕜] E) →L[𝕜] (E [×j]→L[𝕜] F) →L[𝕜] (E [×(j + 1)]→L[𝕜] F) :=
  compL 𝕜 (E [×j]→L[𝕜] F) _ _
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E)
        F).symm.toLinearIsometry.toContinuousLinearMap
    ∘L ((compL 𝕜 E (E →L[𝕜] E) (E [×j]→L[𝕜] F)) ∘L (insertSum 𝕜 E F (Fin j)).flip).flip

@[simp]
theorem christoffelTerm_apply (j : ℕ) (γ : E →L[𝕜] E →L[𝕜] E) (T : E [×j]→L[𝕜] F)
    (u : Fin (j + 1) → E) :
    christoffelTerm 𝕜 E F j γ T u =
      ∑ i, T (Function.update (Fin.tail u) i (γ (u 0) (Fin.tail u i))) :=
  insertSum_apply _ T _

/-- The Christoffel term is `insertSum` of `γ(u₀)`, evaluated on the tail. -/
theorem christoffelTerm_apply_eq_insertSum (j : ℕ) (γ : E →L[𝕜] E →L[𝕜] E)
    (T : E [×j]→L[𝕜] F) (u : Fin (j + 1) → E) :
    christoffelTerm 𝕜 E F j γ T u = insertSum 𝕜 E F (Fin j) (γ (u 0)) T (Fin.tail u) :=
  (rfl)

/-! ### Norm bounds

The norms of the two terms live on spaces of continuous bilinear maps, where instance search
needs Tau Ceti's shortcuts. Files that use these bounds switch the shortcuts on with
`attribute [local instance]`, as this section does.
-/

section NormBounds

attribute [local instance] TauCeti.instNormedAddCommGroupBilinOp TauCeti.instNormedSpaceBilinOp

/-- The connection term has norm at most `1`. -/
theorem norm_connectionTerm_le (j : ℕ) : ‖connectionTerm 𝕜 E F j‖ ≤ 1 := by
  refine opNorm_le_bound₂ _ zero_le_one fun a T ↦ ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
  calc ‖connectionTerm 𝕜 E F j a T u‖ ≤ ‖a (u 0)‖ * ‖T (Fin.tail u)‖ := le_opNorm _ _
    _ ≤ (‖a‖ * ‖u 0‖) * (‖T‖ * ∏ i, ‖Fin.tail u i‖) := by
      gcongr
      exacts [le_opNorm _ _, T.le_opNorm _]
    _ = 1 * ‖a‖ * ‖T‖ * ∏ i, ‖u i‖ := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.tail]
      ring

/-- The Christoffel term at order `j` has norm at most `j`. -/
theorem norm_christoffelTerm_le (j : ℕ) : ‖christoffelTerm 𝕜 E F j‖ ≤ j := by
  refine opNorm_le_bound₂ _ (Nat.cast_nonneg j) fun γ T ↦ ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
  rw [christoffelTerm_apply_eq_insertSum]
  calc ‖insertSum 𝕜 E F (Fin j) (γ (u 0)) T (Fin.tail u)‖
      ≤ ‖insertSum 𝕜 E F (Fin j) (γ (u 0)) T‖ * ∏ i, ‖Fin.tail u i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (j * (‖γ‖ * ‖u 0‖) * ‖T‖) * ∏ i, ‖Fin.tail u i‖ := by
      gcongr
      refine (le_opNorm₂ _ _ _).trans ?_
      gcongr
      exacts [norm_insertSum_le.trans_eq (by simp), le_opNorm _ _]
    _ = j * ‖γ‖ * ‖T‖ * ∏ i, ‖u i‖ := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.tail]
      ring

end NormBounds

end iteratedConnectionFDeriv

open iteratedConnectionFDeriv

/-- The iterated derivatives `∇̂ʲ f : E → (E [×j]→L[𝕜] F)` of `f : E → F` for the connection
`∇_u w = Dw(u) + Γ(u) w` on `E` and the connection `∇_u f = Df(u) + A(u) f` on the trivial bundle
with fibre `F`: `∇̂⁰ f = f`, and `∇̂ʲ⁺¹ f (z) (u₀, u)` is
`D(∇̂ʲ f)(z)(u₀)(u) + A(z)(u₀)(∇̂ʲ f (z)(u)) - ∑ᵢ ∇̂ʲ f (z)(u₁, …, Γ(z)(u₀)(uᵢ), …, uⱼ)`
(`iteratedConnectionFDeriv_succ_apply`). -/
def iteratedConnectionFDeriv (Γ : E → E →L[𝕜] E →L[𝕜] E) (A : E → E →L[𝕜] F →L[𝕜] F) :
    (j : ℕ) → (E → F) → E → (E [×j]→L[𝕜] F)
  | 0, f => fun z ↦ (continuousMultilinearCurryFin0 𝕜 E F).symm (f z)
  | j + 1, f => fun z ↦
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) F).symm
          (fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f) z) +
        connectionTerm 𝕜 E F j (A z) (iteratedConnectionFDeriv Γ A j f z) -
        christoffelTerm 𝕜 E F j (Γ z) (iteratedConnectionFDeriv Γ A j f z)

variable {Γ : E → E →L[𝕜] E →L[𝕜] E} {A : E → E →L[𝕜] F →L[𝕜] F} {f : E → F} {z : E}

/-- The zeroth iterated derivative is the function, read as a `0`-multilinear map. -/
theorem iteratedConnectionFDeriv_zero :
    iteratedConnectionFDeriv Γ A 0 f = (continuousMultilinearCurryFin0 𝕜 E F).symm ∘ f :=
  (rfl)

@[simp]
theorem iteratedConnectionFDeriv_zero_apply (u : Fin 0 → E) :
    iteratedConnectionFDeriv Γ A 0 f z u = f z :=
  (rfl)

@[simp]
theorem norm_iteratedConnectionFDeriv_zero : ‖iteratedConnectionFDeriv Γ A 0 f z‖ = ‖f z‖ := by
  rw [iteratedConnectionFDeriv_zero, Function.comp_apply, LinearIsometryEquiv.norm_map]

/-- The recursion for the iterated derivatives, as an equality of functions: `∇̂ʲ⁺¹ f` is the
derivative of `∇̂ʲ f`, uncurried, plus the connection term, minus the Christoffel term. -/
theorem iteratedConnectionFDeriv_succ_eq (j : ℕ) :
    iteratedConnectionFDeriv Γ A (j + 1) f =
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) F).symm ∘
          fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f) +
        (fun y ↦ connectionTerm 𝕜 E F j (A y) (iteratedConnectionFDeriv Γ A j f y)) -
        fun y ↦ christoffelTerm 𝕜 E F j (Γ y) (iteratedConnectionFDeriv Γ A j f y) :=
  (rfl)

/-- The recursion for the iterated derivatives, evaluated. -/
theorem iteratedConnectionFDeriv_succ_apply (j : ℕ) (u : Fin (j + 1) → E) :
    iteratedConnectionFDeriv Γ A (j + 1) f z u =
      fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f) z (u 0) (Fin.tail u) +
        A z (u 0) (iteratedConnectionFDeriv Γ A j f z (Fin.tail u)) -
        ∑ i, iteratedConnectionFDeriv Γ A j f z
          (Function.update (Fin.tail u) i (Γ z (u 0) (Fin.tail u i))) := by
  rw [iteratedConnectionFDeriv_succ_eq]
  simp

/-- The derivative of `∇̂ʲ f` is `∇̂ʲ⁺¹ f` minus the connection term plus the Christoffel term,
curried in the first variable. -/
theorem fderiv_iteratedConnectionFDeriv (j : ℕ) :
    fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f) =
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) F) ∘
        (iteratedConnectionFDeriv Γ A (j + 1) f -
          (fun y ↦ connectionTerm 𝕜 E F j (A y) (iteratedConnectionFDeriv Γ A j f y)) +
          fun y ↦ christoffelTerm 𝕜 E F j (Γ y) (iteratedConnectionFDeriv Γ A j f y)) := by
  have key : ∀ a c g : E [×(j + 1)]→L[𝕜] F, a + c - g - c + g = a := fun _ _ _ ↦ by abel
  rw [iteratedConnectionFDeriv_succ_eq]
  funext y
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, key,
    LinearIsometryEquiv.apply_symm_apply]

/-- The iterated derivatives near `z` depend only on the germ of `f` at `z`. -/
theorem _root_.Filter.EventuallyEq.iteratedConnectionFDeriv {g : E → F} (h : f =ᶠ[𝓝 z] g)
    (j : ℕ) : iteratedConnectionFDeriv Γ A j f =ᶠ[𝓝 z] iteratedConnectionFDeriv Γ A j g := by
  induction j with
  | zero => exact h.fun_comp _
  | succ j ih =>
    filter_upwards [ih.eventuallyEq_nhds, ih.fderiv (𝕜 := 𝕜)] with y hy hy'
    rw [iteratedConnectionFDeriv_succ_eq, iteratedConnectionFDeriv_succ_eq]
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, hy', hy.eq_of_nhds]

/-- For the trivial connections `Γ = 0` and `A = 0`, the iterated derivatives are Mathlib's
`iteratedFDeriv`. -/
@[simp]
theorem iteratedConnectionFDeriv_zero_zero (j : ℕ) :
    iteratedConnectionFDeriv (0 : E → E →L[𝕜] E →L[𝕜] E) (0 : E → E →L[𝕜] F →L[𝕜] F) j f =
      iteratedFDeriv 𝕜 j f := by
  induction j with
  | zero =>
    funext y
    ext u
    simp
  | succ j ih =>
    rw [iteratedConnectionFDeriv_succ_eq, ih, iteratedFDeriv_succ_eq_comp_left]
    funext y
    simp

/-- If `f` is `C^(j + m)` and `Γ`, `A` are `C^(j + m - 1)` near `z`, then `∇̂ʲ f` is `Cᵐ`
near `z`. -/
theorem contDiffAt_iteratedConnectionFDeriv {j m : ℕ} (hf : ContDiffAt 𝕜 (j + m : ℕ) f z)
    (hΓ : ContDiffAt 𝕜 (j + m - 1 : ℕ) Γ z) (hA : ContDiffAt 𝕜 (j + m - 1 : ℕ) A z) :
    ContDiffAt 𝕜 m (iteratedConnectionFDeriv Γ A j f) z := by
  induction j generalizing m with
  | zero =>
    rw [zero_add] at hf
    rw [iteratedConnectionFDeriv_zero]
    exact (continuousMultilinearCurryFin0 𝕜 E F).symm.contDiff.contDiffAt.comp z hf
  | succ j ih =>
    have h1 : ContDiffAt 𝕜 (m + 1 : ℕ) (iteratedConnectionFDeriv Γ A j f) z :=
      ih (by rwa [show j + (m + 1) = j + 1 + m by omega])
        (by rwa [show j + (m + 1) - 1 = j + 1 + m - 1 by omega])
        (by rwa [show j + (m + 1) - 1 = j + 1 + m - 1 by omega])
    have h2 : ContDiffAt 𝕜 m (fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f)) z :=
      h1.fderiv_right (by push_cast; exact le_rfl)
    have h1' : ContDiffAt 𝕜 m (iteratedConnectionFDeriv Γ A j f) z :=
      h1.of_le (by norm_cast; omega)
    have hΓ' : ContDiffAt 𝕜 m Γ z := hΓ.of_le (by norm_cast; omega)
    have hA' : ContDiffAt 𝕜 m A z := hA.of_le (by norm_cast; omega)
    have hc : ContDiffAt 𝕜 m
        (fun y ↦ connectionTerm 𝕜 E F j (A y) (iteratedConnectionFDeriv Γ A j f y)) z :=
      ((connectionTerm 𝕜 E F j).contDiff.contDiffAt.comp z hA').clm_apply h1'
    have hg : ContDiffAt 𝕜 m
        (fun y ↦ christoffelTerm 𝕜 E F j (Γ y) (iteratedConnectionFDeriv Γ A j f y)) z :=
      ((christoffelTerm 𝕜 E F j).contDiff.contDiffAt.comp z hΓ').clm_apply h1'
    have hd : ContDiffAt 𝕜 m
        ((continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) F).symm ∘
          fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f)) z :=
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E)
        F).symm.contDiff.contDiffAt.comp z h2
    rw [iteratedConnectionFDeriv_succ_eq]
    exact (hd.add hc).sub hg

/-- If `f` is `C^(j + m)` and `Γ`, `A` are `C^(j + m - 1)` on an open set `s`, then `∇̂ʲ f` is
`Cᵐ` on `s`. -/
theorem contDiffOn_iteratedConnectionFDeriv {s : Set E} (hs : IsOpen s) {j m : ℕ}
    (hf : ContDiffOn 𝕜 (j + m : ℕ) f s) (hΓ : ContDiffOn 𝕜 (j + m - 1 : ℕ) Γ s)
    (hA : ContDiffOn 𝕜 (j + m - 1 : ℕ) A s) :
    ContDiffOn 𝕜 m (iteratedConnectionFDeriv Γ A j f) s := fun _ hy ↦
  (contDiffAt_iteratedConnectionFDeriv (hf.contDiffAt (hs.mem_nhds hy))
    (hΓ.contDiffAt (hs.mem_nhds hy)) (hA.contDiffAt (hs.mem_nhds hy))).contDiffWithinAt


/-! ### Change of trivialization of the fibre

A field `g : E → (F →L[𝕜] F')` of linear maps between the fibres carries the connection
`d + A` on the trivial bundle with fibre `F` to the connection `d + A'` on the one with fibre
`F'` when `D'(g f) = g (D f)` for every section `f`, that is, when
`A'(y)(v)(g(y) w) + Dg(y)(v)(w) = g(y)(A(y)(v)(w))`. It then carries all the iterated
derivatives too: `∇̂'ʲ (g f) = g ∘ ∇̂ʲ f`. No inverse of `g` is needed.
-/

section ChangeOfTrivialization

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {A' : E → E →L[𝕜] F' →L[𝕜] F'} {g : E → F →L[𝕜] F'}

/-- If `g` carries the connection `d + A` to `d + A'` near `z`, `f` is `Cʲ` and `Γ`, `A` are
`C^(j - 1)` at `z`, and `g` is differentiable near `z`, then near `z` the iterated derivatives of
`y ↦ g(y)(f(y))` for `A'` are those of `f` for `A`, composed with `g`. -/
theorem iteratedConnectionFDeriv_clm_apply_eventuallyEq {j : ℕ}
    (hgA : ∀ᶠ y in 𝓝 z, ∀ v w, A' y v (g y w) + fderiv 𝕜 g y v w = g y (A y v w))
    (hf : ContDiffAt 𝕜 j f z) (hg : ∀ᶠ y in 𝓝 z, DifferentiableAt 𝕜 g y)
    (hΓ : ContDiffAt 𝕜 (j - 1 : ℕ) Γ z) (hA : ContDiffAt 𝕜 (j - 1 : ℕ) A z) :
    iteratedConnectionFDeriv Γ A' j (fun y ↦ g y (f y)) =ᶠ[𝓝 z]
      fun y ↦ (g y).compContinuousMultilinearMap (iteratedConnectionFDeriv Γ A j f y) := by
  induction j generalizing z with
  | zero => exact .of_forall fun y ↦ by ext u; simp
  | succ j ih =>
    filter_upwards [hgA.eventually_nhds, hgA, hf.eventually (by simp), hg.eventually_nhds, hg,
      hΓ.eventually (by simp), hA.eventually (by simp)] with y hgAy hgAy' hfy hgy hgd hΓy hAy
    simp only [add_tsub_cancel_right] at hΓy hAy
    have hN : DifferentiableAt 𝕜 (iteratedConnectionFDeriv Γ A j f) y :=
      (contDiffAt_iteratedConnectionFDeriv (m := 1) hfy (by simpa using hΓy)
        (by simpa using hAy)).differentiableAt one_ne_zero
    have h := ih hgAy (hfy.of_le (by norm_cast; omega)) hgy
      (hΓy.of_le (by norm_cast; omega)) (hAy.of_le (by norm_cast; omega))
    have hD : fderiv 𝕜 (fun y ↦ (g y).compContinuousMultilinearMap
        (iteratedConnectionFDeriv Γ A j f y)) y =
          (compContinuousMultilinearMapL 𝕜 (fun _ : Fin j ↦ E) F F').precompR E (g y)
              (fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f) y) +
            (compContinuousMultilinearMapL 𝕜 (fun _ : Fin j ↦ E) F F').precompL E
              (fderiv 𝕜 g y) (iteratedConnectionFDeriv Γ A j f y) :=
      (compContinuousMultilinearMapL 𝕜 (fun _ : Fin j ↦ E) F F').fderiv_of_bilinear hgd hN
    ext u
    rw [iteratedConnectionFDeriv_succ_apply, h.fderiv_eq, h.eq_of_nhds, hD]
    simp [iteratedConnectionFDeriv_succ_apply, ← hgAy' (u 0)]
    abel

/-- **Change of trivialization of the fibre.** If `g : E → (F →L[𝕜] F')` carries the connection
`d + A` to `d + A'` near `z`, that is, `A'(y)(v)(g(y) w) + Dg(y)(v)(w) = g(y)(A(y)(v)(w))`, and
`f` is `Cʲ`, `g` is differentiable near `z` and `Γ`, `A` are `C^(j - 1)` at `z`, then
`∇̂'ʲ (g f)(z) = g(z) ∘ ∇̂ʲ f (z)`. -/
theorem iteratedConnectionFDeriv_clm_apply {j : ℕ}
    (hgA : ∀ᶠ y in 𝓝 z, ∀ v w, A' y v (g y w) + fderiv 𝕜 g y v w = g y (A y v w))
    (hf : ContDiffAt 𝕜 j f z) (hg : ∀ᶠ y in 𝓝 z, DifferentiableAt 𝕜 g y)
    (hΓ : ContDiffAt 𝕜 (j - 1 : ℕ) Γ z) (hA : ContDiffAt 𝕜 (j - 1 : ℕ) A z) :
    iteratedConnectionFDeriv Γ A' j (fun y ↦ g y (f y)) z =
      (g z).compContinuousMultilinearMap (iteratedConnectionFDeriv Γ A j f z) :=
  (iteratedConnectionFDeriv_clm_apply_eventuallyEq hgA hf hg hΓ hA).eq_of_nhds

/-- **Constant change of trivialization.** For a continuous linear equivalence `L : F ≃L[𝕜] F'`,
if `f` is `Cʲ` and `Γ`, `A` are `C^(j - 1)` at `z`, then the iterated derivative at `z` of
`y ↦ L (f y)` for the conjugate field `L A L⁻¹` is `L ∘ ∇̂ʲ f (z)`. -/
theorem iteratedConnectionFDeriv_conjContinuousAlgEquiv_apply {j : ℕ} (L : F ≃L[𝕜] F')
    (hf : ContDiffAt 𝕜 j f z) (hΓ : ContDiffAt 𝕜 (j - 1 : ℕ) Γ z)
    (hA : ContDiffAt 𝕜 (j - 1 : ℕ) A z) :
    iteratedConnectionFDeriv Γ
        (fun y ↦ (L.conjContinuousAlgEquiv : (F →L[𝕜] F) →L[𝕜] F' →L[𝕜] F') ∘L A y) j
        (fun y ↦ L (f y)) z =
      (L : F →L[𝕜] F').compContinuousMultilinearMap (iteratedConnectionFDeriv Γ A j f z) :=
  iteratedConnectionFDeriv_clm_apply (g := fun _ ↦ (L : F →L[𝕜] F'))
    (.of_forall fun y v w ↦ by simp) hf (.of_forall fun _ ↦ differentiableAt_const _) hΓ hA

end ChangeOfTrivialization

/-! ### The connection field of a hom connection

On the trivial bundle with fibre `E →L[𝕜] F`, the fields `Γ` and `A` induce the connection
`∇_u B = DB(u) + A(u) ∘ B - B ∘ Γ(u)`, whose field is `homConnectionField Γ A`. Its regularity
lemmas are stated with Tau Ceti's shortcuts `TauCeti.instNormedAddCommGroupBilinOp` and
`TauCeti.instNormedSpaceBilinOp`, without which instance search finds no norm on the space of
its values; files that use them switch them on with `attribute [local instance]`.
-/

section HomConnectionField

/-- The **connection field of the hom connection** on the trivial bundle with fibre
`E →L[𝕜] F` formed by the fields `Γ` on `E` and `A` on `F`: it acts by
`homConnectionField Γ A y u B = A(y)(u) ∘ B - B ∘ Γ(y)(u)`
(`SymplecticGeometry.homConnectionField_apply`). -/
def homConnectionField (Γ : E → E →L[𝕜] E →L[𝕜] E) (A : E → E →L[𝕜] F →L[𝕜] F) (y : E) :
    E →L[𝕜] (E →L[𝕜] F) →L[𝕜] E →L[𝕜] F :=
  (compL 𝕜 E F F).comp (A y) - (compL 𝕜 E E F).flip.comp (Γ y)

theorem homConnectionField_def (Γ : E → E →L[𝕜] E →L[𝕜] E) (A : E → E →L[𝕜] F →L[𝕜] F)
    (y : E) :
    homConnectionField Γ A y = (compL 𝕜 E F F).comp (A y) - (compL 𝕜 E E F).flip.comp (Γ y) :=
  (rfl)

@[simp]
theorem homConnectionField_apply (Γ : E → E →L[𝕜] E →L[𝕜] E) (A : E → E →L[𝕜] F →L[𝕜] F)
    (y u : E) (B : E →L[𝕜] F) :
    homConnectionField Γ A y u B = A y u ∘L B - B ∘L Γ y u := by
  simp [homConnectionField_def]

attribute [local instance] TauCeti.instNormedAddCommGroupBilinOp TauCeti.instNormedSpaceBilinOp

variable {Γ : E → E →L[𝕜] E →L[𝕜] E} {A : E → E →L[𝕜] F →L[𝕜] F} {n : WithTop ℕ∞}
  {t : Set E} {y : E}

theorem contDiffWithinAt_homConnectionField (hΓ : ContDiffWithinAt 𝕜 n Γ t y)
    (hA : ContDiffWithinAt 𝕜 n A t y) :
    ContDiffWithinAt 𝕜 n (homConnectionField Γ A) t y := by
  rw [funext (homConnectionField_def Γ A)]
  -- The spaces are given explicitly: elaboration gets stuck on the codomains otherwise.
  exact (contDiffWithinAt_const.clm_comp (E := E) (F := F →L[𝕜] F)
      (G := (E →L[𝕜] F) →L[𝕜] E →L[𝕜] F) hA).sub
    (contDiffWithinAt_const.clm_comp (E := E) (F := E →L[𝕜] E)
      (G := (E →L[𝕜] F) →L[𝕜] E →L[𝕜] F) hΓ)

theorem contDiffAt_homConnectionField (hΓ : ContDiffAt 𝕜 n Γ y) (hA : ContDiffAt 𝕜 n A y) :
    ContDiffAt 𝕜 n (homConnectionField Γ A) y :=
  contDiffWithinAt_homConnectionField hΓ hA

theorem contDiffOn_homConnectionField (hΓ : ContDiffOn 𝕜 n Γ t) (hA : ContDiffOn 𝕜 n A t) :
    ContDiffOn 𝕜 n (homConnectionField Γ A) t :=
  fun y hy ↦ contDiffWithinAt_homConnectionField (hΓ y hy) (hA y hy)

theorem contDiff_homConnectionField (hΓ : ContDiff 𝕜 n Γ) (hA : ContDiff 𝕜 n A) :
    ContDiff 𝕜 n (homConnectionField Γ A) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_homConnectionField hΓ.contDiffAt hA.contDiffAt

/-- The `r`-jet norm of `homConnectionField Γ A` at `y` is at most the sum of the `r`-jet norms
of `A` and `Γ`, when both are `C^r` at `y`. -/
theorem jetNormAt_homConnectionField_le {r : ℕ} (hΓ : ContDiffAt 𝕜 r Γ y)
    (hA : ContDiffAt 𝕜 r A y) :
    jetNormAt 𝕜 r (homConnectionField Γ A) y ≤ jetNormAt 𝕜 r A y + jetNormAt 𝕜 r Γ y := by
  have h1 := jetNormAt_clm_comp_left_le (G := F →L[𝕜] F) (H := (E →L[𝕜] F) →L[𝕜] E →L[𝕜] F)
    (compL 𝕜 E F F) hA
  have h2 := jetNormAt_clm_comp_left_le (G := E →L[𝕜] E) (H := (E →L[𝕜] F) →L[𝕜] E →L[𝕜] F)
    (compL 𝕜 E E F).flip hΓ
  have hd := contDiffAt_const.clm_comp (E := E) (F := F →L[𝕜] F)
    (G := (E →L[𝕜] F) →L[𝕜] E →L[𝕜] F) (g := fun _ ↦ compL 𝕜 E F F) hA
  have he := contDiffAt_const.clm_comp (E := E) (F := E →L[𝕜] E)
    (G := (E →L[𝕜] F) →L[𝕜] E →L[𝕜] F) (g := fun _ ↦ (compL 𝕜 E E F).flip) hΓ
  rw [funext (homConnectionField_def Γ A)]
  have hc : ‖compL 𝕜 E F F‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun M ↦ opNorm_le_bound _ (by positivity) fun B ↦ by
      rw [compL_apply, one_mul]
      exact opNorm_comp_le M B
  have hc' : ‖(compL 𝕜 E E F).flip‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun γ ↦ opNorm_le_bound _ (by positivity) fun B ↦ by
      rw [flip_apply, compL_apply, one_mul, mul_comm]
      exact opNorm_comp_le B γ
  refine (jetNormAt_sub_le hd he).trans (add_le_add (h1.trans ?_) (h2.trans ?_)) <;>
    exact mul_le_of_le_one_left (jetNormAt_nonneg _ _ _) ‹_›

end HomConnectionField

/-! ### Comparison with the ordinary iterated derivatives

The difference `∇̂ʲ f - Dʲ f` involves only derivatives of `f` of order less than `j`. Its `m`-jet
norm at `z` is bounded by a constant times the `(j + m - 1)`-jet norm of `f`, by induction on `j`:
the recursion writes `∇̂ʲ⁺¹ f - Dʲ⁺¹ f` as the derivative of `∇̂ʲ f - Dʲ f` plus the two bilinear
terms, whose jet norms the Leibniz rule bounds. Since the system is triangular with identity
diagonal, the iterated derivatives and the jet norm then bound each other.
-/

section Comparison

attribute [local instance] TauCeti.instNormedAddCommGroupBilinOp TauCeti.instNormedSpaceBilinOp

/-- Near `z`, the recursion for the difference `∇̂ʲ⁺¹ f - Dʲ⁺¹ f`: it is the derivative of
`∇̂ʲ f - Dʲ f`, uncurried, plus the connection term, minus the Christoffel term, as soon as
`∇̂ʲ f` and `Dʲ f` are differentiable near `z`. -/
theorem iteratedConnectionFDeriv_succ_sub_iteratedFDeriv_eventuallyEq {j : ℕ}
    (hN : ∀ᶠ y in 𝓝 z, DifferentiableAt 𝕜 (iteratedConnectionFDeriv Γ A j f) y)
    (hP : ∀ᶠ y in 𝓝 z, DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 j f) y) :
    iteratedConnectionFDeriv Γ A (j + 1) f - iteratedFDeriv 𝕜 (j + 1) f =ᶠ[𝓝 z]
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) F).symm ∘
          fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f - iteratedFDeriv 𝕜 j f) +
        (fun y ↦ connectionTerm 𝕜 E F j (A y) (iteratedConnectionFDeriv Γ A j f y)) -
        fun y ↦ christoffelTerm 𝕜 E F j (Γ y) (iteratedConnectionFDeriv Γ A j f y) := by
  filter_upwards [hN, hP] with y hNy hPy
  rw [iteratedConnectionFDeriv_succ_eq, iteratedFDeriv_succ_eq_comp_left]
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, fderiv_sub hNy hPy,
    LinearIsometryEquiv.map_sub]
  abel

/-- One step of the comparison: if `f` is `C^(j + m + 1)` and `Γ`, `A` are `C^(j + m)` at `z`,
the `m`-jet norm of `∇̂ʲ⁺¹ f - Dʲ⁺¹ f` at `z` is at most the `(m + 1)`-jet norm of
`∇̂ʲ f - Dʲ f` plus `2 ^ m (‖A‖ + j ‖Γ‖) ‖∇̂ʲ f‖`, in `m`-jet norms at `z`. -/
theorem jetNormAt_iteratedConnectionFDeriv_succ_sub_iteratedFDeriv_le {j m : ℕ}
    (hf : ContDiffAt 𝕜 (j + m + 1 : ℕ) f z) (hΓ : ContDiffAt 𝕜 (j + m : ℕ) Γ z)
    (hA : ContDiffAt 𝕜 (j + m : ℕ) A z) :
    jetNormAt 𝕜 m (iteratedConnectionFDeriv Γ A (j + 1) f - iteratedFDeriv 𝕜 (j + 1) f) z ≤
      jetNormAt 𝕜 (m + 1) (iteratedConnectionFDeriv Γ A j f - iteratedFDeriv 𝕜 j f) z +
        2 ^ m * (jetNormAt 𝕜 m A z + j * jetNormAt 𝕜 m Γ z) *
          jetNormAt 𝕜 m (iteratedConnectionFDeriv Γ A j f) z := by
  have hN : ContDiffAt 𝕜 (m + 1 : ℕ) (iteratedConnectionFDeriv Γ A j f) z :=
    contDiffAt_iteratedConnectionFDeriv (by rwa [← add_assoc])
      (by rwa [show j + (m + 1) - 1 = j + m by omega])
      (by rwa [show j + (m + 1) - 1 = j + m by omega])
  have hP : ContDiffAt 𝕜 (m + 1 : ℕ) (iteratedFDeriv 𝕜 j f) z :=
    hf.iteratedFDeriv_right (by push_cast; exact le_of_eq (by ring))
  have hNm : ContDiffAt 𝕜 m (iteratedConnectionFDeriv Γ A j f) z := hN.of_le (by simp)
  have hΓm : ContDiffAt 𝕜 m Γ z := hΓ.of_le (by simp)
  have hAm : ContDiffAt 𝕜 m A z := hA.of_le (by simp)
  have hX : ContDiffAt 𝕜 m ((continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E)
      F).symm ∘ fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f - iteratedFDeriv 𝕜 j f)) z :=
    (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E)
      F).symm.contDiff.contDiffAt.comp z ((hN.sub hP).fderiv_right (by simp))
  have hY : ContDiffAt 𝕜 m
      (fun y ↦ connectionTerm 𝕜 E F j (A y) (iteratedConnectionFDeriv Γ A j f y)) z :=
    ((connectionTerm 𝕜 E F j).contDiff.contDiffAt.comp z hAm).clm_apply hNm
  have hZ : ContDiffAt 𝕜 m
      (fun y ↦ christoffelTerm 𝕜 E F j (Γ y) (iteratedConnectionFDeriv Γ A j f y)) z :=
    ((christoffelTerm 𝕜 E F j).contDiff.contDiffAt.comp z hΓm).clm_apply hNm
  have hXb : jetNormAt 𝕜 m ((continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E)
      F).symm ∘ fderiv 𝕜 (iteratedConnectionFDeriv Γ A j f - iteratedFDeriv 𝕜 j f)) z ≤
      jetNormAt 𝕜 (m + 1) (iteratedConnectionFDeriv Γ A j f - iteratedFDeriv 𝕜 j f) z :=
    (jetNormAt_linearIsometryEquiv_comp _ m _ z).trans_le (jetNormAt_fderiv_le m _ z)
  have hYb := (jetNormAt_bilinear_le _ hAm hNm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (norm_connectionTerm_le j)) (jetNormAt_nonneg _ _ _)) (jetNormAt_nonneg _ _ _))
  have hZb := (jetNormAt_bilinear_le _ hΓm hNm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_christoffelTerm_le j) (by positivity)) (jetNormAt_nonneg _ _ _))
      (jetNormAt_nonneg _ _ _))
  rw [jetNormAt_congr_of_eventuallyEq m
    (iteratedConnectionFDeriv_succ_sub_iteratedFDeriv_eventuallyEq
      ((hN.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp))
      ((hP.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)))]
  have := (jetNormAt_sub_le (f := _ + _) (hX.add hY) hZ).trans
    (add_le_add_left (jetNormAt_add_le hX hY) _)
  linarith

/-- If `f` is `C^r` at `z` and `Γ`, `A` are `C^(r-1)` at `z` with `(r-1)`-jet norms at most `B`,
then for `j + m ≤ r` the `m`-jet norm of `∇̂ʲ f - Dʲ f` at `z` is at most `C` times the
`(j + m - 1)`-jet norm of `f` at `z`, for a constant `C ≥ 0` depending only on `r`, `B` and
`j`. -/
theorem exists_jetNormAt_iteratedConnectionFDeriv_sub_iteratedFDeriv_le (r : ℕ) (B : ℝ)
    (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (Γ : E → E →L[𝕜] E →L[𝕜] E) (A : E → E →L[𝕜] F →L[𝕜] F) (f : E → F)
      (z : E) (m : ℕ), j + m ≤ r → ContDiffAt 𝕜 r f z → ContDiffAt 𝕜 (r - 1 : ℕ) Γ z →
      ContDiffAt 𝕜 (r - 1 : ℕ) A z → jetNormAt 𝕜 (r - 1) Γ z ≤ B →
      jetNormAt 𝕜 (r - 1) A z ≤ B →
      jetNormAt 𝕜 m (iteratedConnectionFDeriv Γ A j f - iteratedFDeriv 𝕜 j f) z ≤
        C * jetNormAt 𝕜 (j + m - 1) f z := by
  induction j with
  | zero =>
    refine ⟨0, le_rfl, fun Γ A f z m _ _ _ _ _ _ ↦ ?_⟩
    rw [iteratedConnectionFDeriv_zero, ← iteratedFDeriv_zero_eq_comp, sub_self,
      jetNormAt_zero_fun, zero_mul]
  | succ j ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C + 2 ^ r * (1 + j) * max B 0 * (C + 1), by positivity,
      fun Γ A f z m hjm hf hΓ hA hΓB hAB ↦ ?_⟩
    have hf' : ContDiffAt 𝕜 (j + m + 1 : ℕ) f z := hf.of_le (by exact_mod_cast (by omega))
    have hΓ' : ContDiffAt 𝕜 (j + m : ℕ) Γ z := hΓ.of_le (by exact_mod_cast (by omega))
    have hA' : ContDiffAt 𝕜 (j + m : ℕ) A z := hA.of_le (by exact_mod_cast (by omega))
    have hstep := jetNormAt_iteratedConnectionFDeriv_succ_sub_iteratedFDeriv_le hf' hΓ' hA'
    have h1 := hC Γ A f z (m + 1) (by omega) hf hΓ hA hΓB hAB
    have h2 := hC Γ A f z m (by omega) hf hΓ hA hΓB hAB
    rw [show j + (m + 1) - 1 = j + m by omega] at h1
    rw [show j + 1 + m - 1 = j + m by omega]
    set J := jetNormAt 𝕜 (j + m) f z
    -- the `m`-jet norm of `∇̂ʲ f`
    have hNb : jetNormAt 𝕜 m (iteratedConnectionFDeriv Γ A j f) z ≤ (C + 1) * J := by
      have hPm : ContDiffAt 𝕜 m (iteratedFDeriv 𝕜 j f) z :=
        hf'.iteratedFDeriv_right (by push_cast; exact le_of_eq_of_le (by ring) le_self_add)
      have hNm : ContDiffAt 𝕜 m (iteratedConnectionFDeriv Γ A j f) z :=
        contDiffAt_iteratedConnectionFDeriv (hf'.of_le (by simp))
          (hΓ'.of_le (by exact_mod_cast (by omega))) (hA'.of_le (by exact_mod_cast (by omega)))
      have h3 := jetNormAt_add_le (f := iteratedConnectionFDeriv Γ A j f - iteratedFDeriv 𝕜 j f)
        (hNm.sub hPm) hPm
      rw [sub_add_cancel] at h3
      have h4 : jetNormAt 𝕜 (j + m - 1) f z ≤ J := jetNormAt_mono f z (by omega)
      have h5 := jetNormAt_iteratedFDeriv_le (𝕜 := 𝕜) j m f z
      nlinarith
    have hAb : jetNormAt 𝕜 m A z ≤ max B 0 :=
      ((jetNormAt_mono A z (by omega)).trans hAB).trans (le_max_left _ _)
    have hΓb : jetNormAt 𝕜 m Γ z ≤ max B 0 :=
      ((jetNormAt_mono Γ z (by omega)).trans hΓB).trans (le_max_left _ _)
    have h2r : (2 : ℝ) ^ m ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have h6 : 2 ^ m * (jetNormAt 𝕜 m A z + j * jetNormAt 𝕜 m Γ z) ≤
        2 ^ r * (1 + j) * max B 0 := by
      have : jetNormAt 𝕜 m A z + j * jetNormAt 𝕜 m Γ z ≤ (1 + j) * max B 0 := by
        nlinarith [jetNormAt_nonneg (𝕜 := 𝕜) m Γ z, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      calc _ ≤ 2 ^ r * ((1 + j) * max B 0) :=
            mul_le_mul h2r this (add_nonneg (jetNormAt_nonneg _ _ _)
              (mul_nonneg (Nat.cast_nonneg j) (jetNormAt_nonneg _ _ _))) (by positivity)
        _ = _ := by ring
    have h7 := mul_le_mul h6 hNb (jetNormAt_nonneg _ _ _) (by positivity)
    nlinarith

/-- **Iterated derivatives for a connection differ from the ordinary ones by lower order
terms.** There is a constant `C`, depending only on `r` and `B`, such that for every `j ≤ r`, if
`f` is `C^r` at `z` and `Γ`, `A` are `C^(r-1)` at `z` with `(r-1)`-jet norms at most `B`, then
`‖∇̂ʲ f (z) - Dʲ f (z)‖` is at most `C` times the `(j - 1)`-jet norm of `f` at `z`. (For `j = 0`
the left side vanishes.) -/
theorem norm_iteratedConnectionFDeriv_sub_iteratedFDeriv_le (r : ℕ) (B : ℝ) :
    ∃ C, ∀ j ≤ r, ∀ (Γ : E → E →L[𝕜] E →L[𝕜] E) (A : E → E →L[𝕜] F →L[𝕜] F) (f : E → F)
      (z : E), ContDiffAt 𝕜 r f z → ContDiffAt 𝕜 (r - 1 : ℕ) Γ z →
      ContDiffAt 𝕜 (r - 1 : ℕ) A z → jetNormAt 𝕜 (r - 1) Γ z ≤ B →
      jetNormAt 𝕜 (r - 1) A z ≤ B →
      ‖iteratedConnectionFDeriv Γ A j f z - iteratedFDeriv 𝕜 j f z‖ ≤
        C * jetNormAt 𝕜 (j - 1) f z := by
  choose C hC0 hC using exists_jetNormAt_iteratedConnectionFDeriv_sub_iteratedFDeriv_le
    (𝕜 := 𝕜) (E := E) (F := F) r B
  refine ⟨∑ j ∈ Finset.range (r + 1), C j, fun j hj Γ A f z hf hΓ hA hΓB hAB ↦ ?_⟩
  have h := hC j Γ A f z 0 (by omega) hf hΓ hA hΓB hAB
  rw [jetNormAt_zero, Pi.sub_apply, add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ hC0 i) (Finset.mem_range_succ_iff.2 hj))
    (jetNormAt_nonneg _ _ _))

/-- **The iterated derivatives for a connection are bounded by the jet norm.** There is a
constant `C`, depending only on `r` and `B`, such that if `f` is `C^r` at `z` and `Γ`, `A` are
`C^(r-1)` at `z` with `(r-1)`-jet norms at most `B`, then `∑_{j ≤ r} ‖∇̂ʲ f (z)‖` is at most
`C` times the `r`-jet norm of `f` at `z`. -/
theorem exists_sum_norm_iteratedConnectionFDeriv_le_jetNormAt (r : ℕ) (B : ℝ) :
    ∃ C, ∀ (Γ : E → E →L[𝕜] E →L[𝕜] E) (A : E → E →L[𝕜] F →L[𝕜] F) (f : E → F) (z : E),
      ContDiffAt 𝕜 r f z → ContDiffAt 𝕜 (r - 1 : ℕ) Γ z → ContDiffAt 𝕜 (r - 1 : ℕ) A z →
      jetNormAt 𝕜 (r - 1) Γ z ≤ B → jetNormAt 𝕜 (r - 1) A z ≤ B →
      ∑ j ∈ Finset.range (r + 1), ‖iteratedConnectionFDeriv Γ A j f z‖ ≤
        C * jetNormAt 𝕜 r f z := by
  obtain ⟨C, hC⟩ := norm_iteratedConnectionFDeriv_sub_iteratedFDeriv_le (𝕜 := 𝕜) (E := E)
    (F := F) r B
  refine ⟨(r + 1) * (1 + max C 0), fun Γ A f z hf hΓ hA hΓB hAB ↦ ?_⟩
  calc ∑ j ∈ Finset.range (r + 1), ‖iteratedConnectionFDeriv Γ A j f z‖
      ≤ ∑ _j ∈ Finset.range (r + 1), (1 + max C 0) * jetNormAt 𝕜 r f z := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : j ≤ r := Finset.mem_range_succ_iff.1 hj
        have h1 := hC j hjr Γ A f z hf hΓ hA hΓB hAB
        have h2 : jetNormAt 𝕜 (j - 1) f z ≤ jetNormAt 𝕜 r f z := jetNormAt_mono f z (by omega)
        have h3 := norm_iteratedFDeriv_le_jetNormAt (𝕜 := 𝕜) hjr f z
        have h4 := norm_le_norm_add_norm_sub' (iteratedConnectionFDeriv Γ A j f z)
          (iteratedFDeriv 𝕜 j f z)
        have h5 : C * jetNormAt 𝕜 (j - 1) f z ≤ max C 0 * jetNormAt 𝕜 r f z :=
          mul_le_mul (le_max_left _ _) h2 (jetNormAt_nonneg _ _ _) (le_max_right _ _)
        linarith
    _ = (r + 1) * (1 + max C 0) * jetNormAt 𝕜 r f z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **The jet norm is bounded by the iterated derivatives for a connection.** There is a
constant `C`, depending only on `r` and `B`, such that if `f` is `C^r` at `z` and `Γ`, `A` are
`C^(r-1)` at `z` with `(r-1)`-jet norms at most `B`, then the `r`-jet norm of `f` at `z` is at
most `C` times `∑_{j ≤ r} ‖∇̂ʲ f (z)‖`. -/
theorem exists_jetNormAt_le_sum_norm_iteratedConnectionFDeriv (r : ℕ) (B : ℝ) :
    ∃ C, ∀ (Γ : E → E →L[𝕜] E →L[𝕜] E) (A : E → E →L[𝕜] F →L[𝕜] F) (f : E → F) (z : E),
      ContDiffAt 𝕜 r f z → ContDiffAt 𝕜 (r - 1 : ℕ) Γ z → ContDiffAt 𝕜 (r - 1 : ℕ) A z →
      jetNormAt 𝕜 (r - 1) Γ z ≤ B → jetNormAt 𝕜 (r - 1) A z ≤ B →
      jetNormAt 𝕜 r f z ≤
        C * ∑ j ∈ Finset.range (r + 1), ‖iteratedConnectionFDeriv Γ A j f z‖ := by
  obtain ⟨C, hC⟩ := norm_iteratedConnectionFDeriv_sub_iteratedFDeriv_le (𝕜 := 𝕜) (E := E)
    (F := F) r B
  set C₁ := max C 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  refine ⟨(2 + C₁) ^ r, fun Γ A f z hf hΓ hA hΓB hAB ↦ ?_⟩
  set S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), ‖iteratedConnectionFDeriv Γ A j f z‖
  -- the triangular system, solved order by order
  suffices h : ∀ k ≤ r, jetNormAt 𝕜 k f z ≤ (2 + C₁) ^ k * S k from h r le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simp [S, jetNormAt_zero]
  | succ k ih =>
    intro hk
    have hJk := ih (by omega)
    have hK : 1 ≤ (2 + C₁) ^ k := one_le_pow₀ (by linarith)
    set n := ‖iteratedConnectionFDeriv Γ A (k + 1) f z‖
    have hn : 0 ≤ n := norm_nonneg _
    have hD : ‖iteratedFDeriv 𝕜 (k + 1) f z‖ ≤ n + C₁ * jetNormAt 𝕜 k f z := by
      have h1 := hC (k + 1) hk Γ A f z hf hΓ hA hΓB hAB
      rw [Nat.add_sub_cancel] at h1
      have h2 := norm_le_norm_add_norm_sub' (iteratedFDeriv 𝕜 (k + 1) f z)
        (iteratedConnectionFDeriv Γ A (k + 1) f z)
      rw [norm_sub_rev] at h2
      have h3 : C * jetNormAt 𝕜 k f z ≤ C₁ * jetNormAt 𝕜 k f z :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNormAt_nonneg _ _ _)
      linarith
    have hJ : jetNormAt 𝕜 (k + 1) f z =
        jetNormAt 𝕜 k f z + ‖iteratedFDeriv 𝕜 (k + 1) f z‖ := by
      simp only [jetNormAt_def, Finset.sum_range_succ _ (k + 1)]
    have hSk : S (k + 1) = S k + n := Finset.sum_range_succ _ (k + 1)
    have h1 : (1 + C₁) * jetNormAt 𝕜 k f z ≤ (1 + C₁) * ((2 + C₁) ^ k * S k) :=
      mul_le_mul_of_nonneg_left hJk (by linarith)
    have h2 : n ≤ (2 + C₁) ^ k * n := le_mul_of_one_le_left hn hK
    have h3 : 0 ≤ (2 + C₁) ^ k * S k := by positivity
    have h4 : 0 ≤ (1 + C₁) * ((2 + C₁) ^ k * n) := by positivity
    rw [hJ, hSk, pow_succ]
    nlinarith

end Comparison

end SymplecticGeometry
