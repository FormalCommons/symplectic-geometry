/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.BirthDeath
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.CriticalValue
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Rescale
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Limit
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Recursion

/-!
# Stein structures on Weinstein manifolds

Every Weinstein structure `(ω, X, f)` on a Hausdorff manifold modelled on a finite-dimensional
complex space is Weinstein homotopic to a Weinstein structure `(ω', X', f')` that is a Stein
structure, for some almost complex structure `J'`, on the whole manifold. This is the
deduction of Theorem 13.9 of [CieliebakEliashberg2012] from the step across one critical level,
for a point as the parameter space.

The homotopy is the concatenation of five Weinstein homotopies, joined by
`SymplecticGeometry.IsWeinsteinHomotopy.trans` at matching regular barriers:

1. the removal of the birth–death points
   (`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse`), which makes the
   function Morse, with the form fixed;
2. the separation of the critical values
   (`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_injOn_criticalPoints`),
   with the form and the field fixed, both keeping one sequence `b` of regular values, so that
   the barrier of the first two pieces is constant;
3. the rescaling of the Liouville form by `exp ∘ f₀`
   (`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_rescale`), with the function
   fixed;
4. the record of the induction over sublevels
   (`SymplecticGeometry.IsWeinsteinStructure.nonempty_steinInduction`), whose pieces, each member
   rescaled by the exponential of its function, glue to a homotopy that ends at the rescaled limit
   (`SymplecticGeometry.SteinInduction.isWeinsteinHomotopy_infiniteConcat`), with a barrier from
   `b` to the limit levels `c'`;
5. the move of the limit function `f ∞` to `exp ∘ f ∞`, the form and the field fixed
   (`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_comp_of_tendsto`), with the
   barrier that moves `c'` along.

The end is the rescaled limit with the function `exp ∘ f ∞`, which is a Stein structure on the
whole manifold by `SymplecticGeometry.SteinInduction.isSteinStructureOn_top`.

This differs from Theorem 13.9 of [CieliebakEliashberg2012], whose homotopy keeps the given
function, up to an increasing reparametrization of its values. Here only piece 3, the rescaling,
is sure to hold the function fixed: pieces 1, 2 and 4 may change it, and the function `f ∞` that
piece 5 composes with `exp` need not be a reparametrization of `f`. A step of the induction keeps,
as a set, the sublevel `{g ≤ m}` of the function `g` it starts from at its own marked level `m`
(`SymplecticGeometry.SteinSublevelStep.preimage_Iic_ρ`), but there its end function need not be a
reparametrization of `g`.

The plan of the induction, by stages that are glued and whose limit is made complete by a
rescaling, follows the maintainer's addendum to the proposal on issue #14209 of this repository,
<https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>. The
rescaling by the exponential of the function is that of Remark 11.16 of
[CieliebakEliashberg2012].

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.exists_areWeinsteinHomotopic_isSteinStructureOn_top`:
  a Weinstein structure is Weinstein homotopic to one that is Stein on the whole manifold.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold

namespace SymplecticGeometry

open Set Filter TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

/-- **Stein structures on Weinstein manifolds.** Every Weinstein structure `(ω, X, f)` on a
Hausdorff manifold modelled on a finite-dimensional complex space is Weinstein homotopic to a
Weinstein structure `(ω', X', f')` that is a Stein structure on the whole manifold for some almost
complex structure `J'`. -/
theorem exists_areWeinsteinHomotopic_isSteinStructureOn_top [T2Space M]
    (hW : IsWeinsteinStructure ω X f) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (ω' : SmoothTwoForm 𝓘(ℝ, E) M)
      (X' : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f' : M → ℝ),
      IsWeinsteinStructure ω' X' f' ∧ AreWeinsteinHomotopic ω X f ω' X' f' ∧
        IsSteinStructureOn J' ω' X' f' ⊤ := by
  -- One sequence of regular values, kept by the first two homotopies.
  obtain ⟨b, hb, hb', -, hbreg⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_gt hW.isProperMap 0
  -- A Morse function, then distinct critical values.
  obtain ⟨X₁, F₁, hH₁, hX₁0, hF₁0, -, -, hreg₁, -, hmorse₁⟩ :=
    hW.exists_isWeinsteinHomotopy_isMorse hb hb' hbreg isOpen_univ (fun _ _ ↦ mem_univ _)
      one_pos
  obtain ⟨F₂, hH₂, hF₂0, -, -, hreg₂, -, hmorse₂, hinj⟩ :=
    (hH₁.isWeinsteinStructure 1).exists_isWeinsteinHomotopy_injOn_criticalPoints hb hb'
      (fun k ↦ hreg₁ k 1) isOpen_univ (subset_univ _) one_pos
  -- The induction over sublevels from the end `(ω, X₁ 1, F₂ 1)`.
  obtain ⟨S⟩ := (hH₂.isWeinsteinStructure 1).nonempty_steinInduction (hmorse₂ hmorse₁) hinj hb hb'
    fun j ↦ hreg₂ j 1
  -- The exponentials of the functions of the pieces and of the limit, as smooth functions.
  let h (k : ℕ) (t : unitInterval) : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨Real.exp ∘ S.f k t,
      Real.contDiff_exp.contMDiff.comp (S.isWeinsteinStructure k t).isGeneralizedMorse.contMDiff⟩
  have hh (k : ℕ) (t : unitInterval) : ⇑(h k t) = Real.exp ∘ S.f k t := rfl
  let h' : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨Real.exp ∘ S.limitFunction, Real.contDiff_exp.contMDiff.comp S.contMDiff_limitFunction⟩
  have hh' : ⇑h' = Real.exp ∘ S.limitFunction := rfl
  -- The rescaling of the start of the induction by `h 0 0`.
  have hW₀ := S.isWeinsteinStructure 0 0
  have hH₃ := hW₀.isWeinsteinHomotopy_rescale (X := S.X 0 0) (h := h 0 0)
    (fun x ↦ by rw [hh]; exact Real.exp_pos _) fun x ↦ hh 0 0 ▸
      (hW₀.isGradientLike.comp (hW₀.isGeneralizedMorse.contMDiff.mdifferentiable (by simp))
        (Real.contDiff_exp.of_le le_top) fun _ ↦ by simp [Real.exp_pos]).mvfderiv_apply_nonneg x
  -- The glued rescaled pieces, and their barrier.
  have hH₄ := S.isWeinsteinHomotopy_infiniteConcat hh hh'
  have hc₄ := S.isRegularBarrier_infiniteConcat
  -- The move from `f ∞` to `exp ∘ f ∞`, with the barrier moving the limit levels `c'`.
  have hWl := S.isWeinsteinStructure_rescale hh'
  obtain ⟨hH₅, hbar₅⟩ := hWl.isWeinsteinHomotopy_comp_of_tendsto Real.contDiff_exp
    (fun y ↦ by simpa using Real.exp_pos y) Real.tendsto_exp_atTop
  have hc₅ := hbar₅ S.c' (by simpa using hc₄.strictMono 1)
    (tendsto_atTop.2 fun C ↦ (hc₄.eventually_le C).mono fun j hj ↦ by simpa using hj 1)
    fun j ↦ by simpa using hc₄.isRegularValue j 1
  -- The constant barriers of the first three homotopies.
  have hc₁ := isRegularBarrier_const hb hb' hreg₁
  have hc₂ := isRegularBarrier_const hb hb' hreg₂
  have hc₃ := isRegularBarrier_const (f := fun _ : unitInterval ↦ S.f 0 0) hb hb'
    fun j _ ↦ S.f_zero_zero ▸ hreg₂ j 1
  -- The concatenation.
  have hH₁₂ := hH₁.trans hH₂ rfl rfl hF₂0.symm hc₁ hc₂ fun _ ↦ rfl
  have hc₁₂ := hc₁.trans hc₂ fun _ ↦ rfl
  have hH₁₃ := hH₁₂.trans hH₃ (by simp [S.ω_zero_zero]) (by simp [S.X_zero_zero])
    (by simp [S.f_zero_zero]) hc₁₂ hc₃ fun _ ↦ by simp
  have hc₁₃ := hc₁₂.trans hc₃ fun _ ↦ by simp
  have hH₁₄ := hH₁₃.trans hH₄ (by simp) (by simp [hh]) (by simp) hc₁₃ hc₄
    fun _ ↦ by simp [S.c_zero_zero]
  have hc₁₄ := hc₁₃.trans hc₄ fun _ ↦ by simp [S.c_zero_zero]
  have hhom := hH₁₄.areWeinsteinHomotopic_trans hH₅ (by simp) (by simp) (funext fun _ ↦ by simp)
    hc₁₄ hc₅ fun _ ↦ by simp
  refine ⟨S.limitJ, _, _, _, ?_, ?_, S.isSteinStructureOn_top hh'⟩
  · simpa [Function.comp_def] using hH₅.isWeinsteinStructure 1
  · simpa [hX₁0, hF₁0, Function.comp_def] using hhom

end IsWeinsteinStructure

end SymplecticGeometry

end
