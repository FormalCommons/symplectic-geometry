/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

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
the Leibniz rule for bilinear maps bounds their derivatives.

## Main definitions

* `SymplecticGeometry.iteratedConnectionFDeriv Γ A j f`: the `j`-th iterated derivative of `f`
  for the connections given by `Γ` and `A`.
* `SymplecticGeometry.iteratedConnectionFDeriv.connectionTerm` and
  `SymplecticGeometry.iteratedConnectionFDeriv.christoffelTerm`: the two lower order terms of the
  recursion, as continuous bilinear maps.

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

The definition and the regularity proofs follow Tau Ceti's `iteratedCovariantDeriv`,
`iteratedCovariantDeriv_succ_eq`, `fderiv_iteratedCovariantDeriv` and
`contDiff_iteratedCovariantDeriv`, with the Christoffel term added and the global smoothness
replaced by smoothness at a point or on an open set.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer (2018), Chapter 4: connections on tensor bundles and total covariant derivatives.
-/

public section

noncomputable section

open ContinuousLinearMap

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator norm group structure on `(E [×j]→L[𝕜] F) →L[𝕜] (E [×k]→L[𝕜] F)`, the
codomain of the bilinear maps below. Instance synthesis does not find it at the default depth
when it occurs as the codomain of a further continuous linear map, as in Tau Ceti's file on
`TauCeti.SeibergWitten.iteratedCovariantDeriv`, so it is provided as a local instance. -/
local instance normedAddCommGroupCodomain (j k : ℕ) :
    NormedAddCommGroup ((E [×j]→L[𝕜] F) →L[𝕜] (E [×k]→L[𝕜] F)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The normed space structure on the same space, provided locally for the same reason. -/
local instance normedSpaceCodomain (j k : ℕ) :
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

variable (𝕜 E F) in
/-- The continuous linear map `g ↦ (T ↦ ∑ᵢ T(u₁, …, g(uᵢ), …, uⱼ))`, which inserts an
endomorphism of `E` in each slot of a multilinear map in turn and sums. -/
def insertSum (j : ℕ) : (E →L[𝕜] E) →L[𝕜] (E [×j]→L[𝕜] F) →L[𝕜] (E [×j]→L[𝕜] F) :=
  ∑ i : Fin j, (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear 𝕜
    (fun _ : Fin j ↦ E) (fun _ : Fin j ↦ E) F).toContinuousLinearMap (fun _ ↦ .id 𝕜 E) i

/-- `insertSum` inserts `g` in each slot in turn and sums. -/
@[simp]
theorem insertSum_apply (j : ℕ) (g : E →L[𝕜] E) (T : E [×j]→L[𝕜] F) (u : Fin j → E) :
    insertSum 𝕜 E F j g T u = ∑ i, T (Function.update u i (g (u i))) := by
  simp only [insertSum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear_apply_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext k
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simp [hk]

/-- `insertSum` at order `j` has norm at most `j`. -/
theorem norm_insertSum_le (j : ℕ) : ‖insertSum 𝕜 E F j‖ ≤ j := by
  refine opNorm_le_bound₂ _ (Nat.cast_nonneg j) fun g T ↦ ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
  rw [insertSum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖T (Function.update u i (g (u i)))‖
      ≤ ∑ _i : Fin j, ‖T‖ * (‖g‖ * ∏ k, ‖u k‖) := by
        refine Finset.sum_le_sum fun i _ ↦ (T.le_opNorm _).trans ?_
        have hu : ∏ k, ‖Function.update u i (g (u i)) k‖ =
            ‖g (u i)‖ * ∏ k ∈ Finset.univ.erase i, ‖u k‖ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        calc ‖T‖ * (‖g (u i)‖ * ∏ k ∈ Finset.univ.erase i, ‖u k‖)
            ≤ ‖T‖ * ((‖g‖ * ‖u i‖) * ∏ k ∈ Finset.univ.erase i, ‖u k‖) := by
              gcongr
              exact g.le_opNorm (u i)
          _ = _ := by ring
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

variable (𝕜 E F) in
/-- The Christoffel term `(γ, T) ↦ ((u₀, u) ↦ ∑ᵢ T(u₁, …, γ(u₀)(uᵢ), …, uⱼ))` of the recursion,
as a continuous bilinear map. -/
def christoffelTerm (j : ℕ) :
    (E →L[𝕜] E →L[𝕜] E) →L[𝕜] (E [×j]→L[𝕜] F) →L[𝕜] (E [×(j + 1)]→L[𝕜] F) :=
  compL 𝕜 (E [×j]→L[𝕜] F) _ _
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E)
        F).symm.toLinearIsometry.toContinuousLinearMap
    ∘L ((compL 𝕜 E (E →L[𝕜] E) (E [×j]→L[𝕜] F)) ∘L (insertSum 𝕜 E F j).flip).flip

@[simp]
theorem christoffelTerm_apply (j : ℕ) (γ : E →L[𝕜] E →L[𝕜] E) (T : E [×j]→L[𝕜] F)
    (u : Fin (j + 1) → E) :
    christoffelTerm 𝕜 E F j γ T u =
      ∑ i, T (Function.update (Fin.tail u) i (γ (u 0) (Fin.tail u i))) :=
  insertSum_apply j _ T _

/-- The Christoffel term is `insertSum` of `γ(u₀)`, evaluated on the tail. -/
theorem christoffelTerm_apply_eq_insertSum (j : ℕ) (γ : E →L[𝕜] E →L[𝕜] E)
    (T : E [×j]→L[𝕜] F) (u : Fin (j + 1) → E) :
    christoffelTerm 𝕜 E F j γ T u = insertSum 𝕜 E F j (γ (u 0)) T (Fin.tail u) :=
  (rfl)

/-- The Christoffel term at order `j` has norm at most `j`. -/
theorem norm_christoffelTerm_le (j : ℕ) : ‖christoffelTerm 𝕜 E F j‖ ≤ j := by
  refine opNorm_le_bound₂ _ (Nat.cast_nonneg j) fun γ T ↦ ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
  rw [christoffelTerm_apply_eq_insertSum]
  calc ‖insertSum 𝕜 E F j (γ (u 0)) T (Fin.tail u)‖
      ≤ ‖insertSum 𝕜 E F j (γ (u 0)) T‖ * ∏ i, ‖Fin.tail u i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (j * (‖γ‖ * ‖u 0‖) * ‖T‖) * ∏ i, ‖Fin.tail u i‖ := by
      gcongr
      refine (le_opNorm₂ _ _ _).trans ?_
      gcongr
      exacts [norm_insertSum_le j, le_opNorm _ _]
    _ = j * ‖γ‖ * ‖T‖ * ∏ i, ‖u i‖ := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.tail]
      ring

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

end SymplecticGeometry
