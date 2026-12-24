/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold

/-!
# Generators of the Floer complex of a small Hamiltonian

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `f` a Morse function
on `M` and `H t = ε f` for a constant `ε > 0`. Under the library's sign convention the Hamiltonian
vector field of `H` is `X_{H_t} = ω.hamiltonianVectorField (-H_t)`, the field of Tau Ceti for the
function `ε (-f)`. This file reads Tau Ceti's results on small autonomous Hamiltonians for `-f`
and describes the generators of the Floer complex of `H` for small `ε`:

* **Nondegeneracy.** The time-one map of `X_{H_t}` fixes exactly the critical points of `f`,
  and each of them is a nondegenerate fixed point (Tau Ceti's
  `exists_pos_forall_fixedPoints_timeDependentFlowOf_smul_eq_criticalPoints` and
  `exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul`,
  in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, which rest on the linearization of the
  flow at a rest point).
* **Periodic orbits.** The `1`-periodic orbits of `X_{H_t}`, and also its contractible ones, are
  the constant loops at the critical points of `f` (Tau Ceti's
  `exists_pos_forall_periodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints` and
  `exists_pos_forall_contractiblePeriodicSolutions_hamiltonianVectorField_smul_eq_image`, in the
  same namespace).
* **Capped orbits.** Fix reference loops `R` and a free homotopy class `c` of loops. For every
  `ε ≠ 0`, a critical point `x` of `f` whose constant loop lies in `c` and a torus class `h`
  of `c` give the capped orbit `SymplecticGeometry.Floer.SmallHamiltonian.cappedOrbit` in
  `SymplecticGeometry.Floer.LoopCappedOrbit R H c`: the constant solution at `x`
  (`SymplecticGeometry.Floer.SmallHamiltonian.constSolution`), with a capping that goes to the
  class of the constant disc under
  `SymplecticGeometry.Floer.LoopCappedOrbit.toDiscCappedOrbit`, translated by `h`. This map is
  injective for every `ε ≠ 0`, and onto `LoopCappedOrbit R H c` for small `ε > 0`, since every
  solution whose loop lies in `c` is then a constant solution. So for small `ε > 0` the capped
  solutions of `c` are empty when `c` contains no constant loop, and, when `c` contains the
  constant loops at the points of a path component `M₀` of `M`, they are `Crit(f|_{M₀}) × Γ_c`,
  for the group `Γ_c = torusClasses c`, since the constant loops at two points lie in one class
  exactly when the points are joined by a path (`ZerothHomotopy.mk_const_eq_mk_const_iff`).
* **Grading.** For a symplectic `ω` and small `ε > 0`, the capped orbit of `(x, h)` has grading
  `ind_x(f) + 2 c₁(h)`, for `c₁ = chernHomologyHom`, from the normalization
  `SymplecticGeometry.Floer.DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`
  read through `SymplecticGeometry.Floer.LoopCappedOrbit.grading_toDiscCappedOrbit`, and the
  recapping law `SymplecticGeometry.Floer.LoopCappedOrbit.grading_vadd`. The bound `ε₀` does not
  depend on `R` or `c`.

The bijection with `Crit(f|_{M₀}) × Γ_c` and the grading of `(x, h)` adapt the proof of Tau Ceti's
`TauCeti.Floer.CappedOrbit.exists_pos_forall_encard_grading_eq_encard`
(`TauCeti/Geometry/Symplectic/Floer/Cap/ConstantOrbit.lean`) from orbit caps and the period group
to `SymplecticGeometry.Floer.LoopCappedOrbit` and torus classes: the same map, sending `(x, h)`
to the constant solution at `x` with the capping of the constant disc translated by `h`, the
same inverse through the orbit of a capped solution, the same injectivity argument (constant
solutions agreeing at time `0` are equal, and the action is free), and the same grading
computation from the recapping law and the normalization for constant orbits. Where Tau Ceti's
theorem counts the capped orbits of each grading on a path-connected `M`, the statements here
give the bijection itself.

For `ε ≠ 0` the critical points of `H t = ε f` are those of `f`, and their Morse indices for
`ε > 0` are the same, so the statements may be read with `H` in place of `f`. None of them needs
`M` to be connected.

## Main definitions

* `SymplecticGeometry.Floer.SmallHamiltonian.constOrbit`: the constant orbit at a critical point.
* `SymplecticGeometry.Floer.SmallHamiltonian.constSolution`: the constant solution at a critical
  point, as a solution of a class of loops.
* `SymplecticGeometry.Floer.SmallHamiltonian.cappedOrbit`: the capped orbit of a critical point and
  a torus class.

## Main results

In the namespace `SymplecticGeometry.Floer.SmallHamiltonian`:

* `exists_pos_forall_fixedPoints_eq_and_isNondegenerateFixedPt`: for small `ε > 0` the
  time-one map fixes exactly the critical points of `f`, nondegenerately.
* `exists_pos_forall_periodicSolutions_eq_image_criticalPoints`: for small `ε > 0` the
  (contractible) `1`-periodic orbits are the constant loops at the critical points.
* `exists_pos_forall_isEmpty`: for small `ε > 0` a class of loops without constant loops has no
  capped solutions.
* `cappedOrbit_injective`, `exists_pos_forall_bijective_cappedOrbit`: for small `ε > 0`, the
  capped solutions of a class `c` are the pairs of a critical point whose constant loop lies in
  `c` and a torus class of `c`.
* `exists_pos_forall_bijective_cappedOrbit_pathComponent`: for small `ε > 0`, the capped
  solutions of a class `c` that holds the constant loops at the points of a path component `M₀`
  are `Crit(f|_{M₀}) × Γ_c`.
* `exists_pos_forall_grading_cappedOrbit`: the capped orbit of `(x, h)` has grading
  `ind_x(f) + 2 c₁(h)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.5 (the Hamiltonian `ε H₀` of a Morse function
  `H₀`, its one-periodic orbits and their grading)
* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 and §3.2 (the periodic orbits of a free
  homotopy class capped by cylinders from a reference loop; a small autonomous Hamiltonian has
  only contractible one-periodic orbits)
-/

public section

noncomputable section

open AlgebraicTopology HomotopyGroup TauCeti TauCeti.Floer
open scoped Manifold

namespace SymplecticGeometry.Floer.SmallHamiltonian

section Orbits

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {f : M → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian vector fields `X_{H_t} = ω.hamiltonianVectorField (-H_t)` of `H t = ε f` are
Tau Ceti's fields of the autonomous Hamiltonian `ε (-f)`, to which Tau Ceti's results on small
autonomous Hamiltonians apply. -/
theorem hamiltonianVectorField_neg_eq {Ham : ℝ → M → ℝ} {ε : ℝ}
    (hHε : ∀ t, Ham t = ε • f) :
    (fun t ↦ ω.hamiltonianVectorField (-Ham t)) = fun _ ↦ ω.hamiltonianVectorField (ε • -f) :=
  funext fun t ↦ by rw [hHε, smul_neg]

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **Small multiples of a Morse function are nondegenerate.** Let `ω` be a nondegenerate two-form
on a compact boundaryless manifold `M` and `f` a Morse function. There is `ε₀ > 0` such that for
`0 < ε ≤ ε₀` and `H t = ε f`, the time-one map of `X_{H_t} = ω.hamiltonianVectorField (-H_t)`
fixes exactly the critical points of `f`, and each of them is a nondegenerate fixed point. -/
theorem exists_pos_forall_fixedPoints_eq_and_isNondegenerateFixedPt (hω : ω.IsNondegenerate)
    (hf : IsMorse I f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {Ham : ℝ → M → ℝ}, (∀ t, Ham t = ε • f) →
      Function.fixedPoints
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-Ham t)) 0 1) =
        criticalPoints I f ∧
      ∀ x ∈ Function.fixedPoints
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-Ham t)) 0 1),
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-Ham t)) 0 1) x := by
  obtain ⟨ε₁, hε₁, hfix⟩ :=
    hω.exists_pos_forall_fixedPoints_timeDependentFlowOf_smul_eq_criticalPoints
      (hf.neg.contMDiff.of_le (by simp))
  obtain ⟨ε₂, hε₂, hnd⟩ :=
    hω.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul
      hf.neg
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεle Ham hHε ↦ ?_⟩
  rw [hamiltonianVectorField_neg_eq hHε]
  exact ⟨by rw [hfix ε hε (hεle.trans (min_le_left _ _)), criticalPoints_neg],
    (hnd ε hε (hεle.trans (min_le_right _ _))).2⟩

/-- **The orbits of a small multiple of a function are its critical points.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M` and `f` a `C²` function. There is
`ε₀ > 0` such that for `0 < ε ≤ ε₀` and `H t = ε f`, the `1`-periodic orbits of
`X_{H_t} = ω.hamiltonianVectorField (-H_t)`, and also its contractible `1`-periodic orbits, are
exactly the constant loops at the critical points of `f`. -/
theorem exists_pos_forall_periodicSolutions_eq_image_criticalPoints (hω : ω.IsNondegenerate)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {Ham : ℝ → M → ℝ}, (∀ t, Ham t = ε • f) →
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-Ham t)) 1 =
          (fun x _ ↦ x) '' criticalPoints I f ∧
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-Ham t)) 1 =
          (fun x _ ↦ x) '' criticalPoints I f := by
  obtain ⟨ε₁, hε₁, hper⟩ :=
    hω.exists_pos_forall_periodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints
      hf.neg
  obtain ⟨ε₂, hε₂, hcon⟩ :=
    hω.exists_pos_forall_contractiblePeriodicSolutions_hamiltonianVectorField_smul_eq_image hf.neg
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεle Ham hHε ↦ ?_⟩
  rw [hamiltonianVectorField_neg_eq hHε, ← criticalPoints_neg]
  exact ⟨hper ε hε (hεle.trans (min_le_left _ _)), hcon ε hε (hεle.trans (min_le_right _ _))⟩

end Orbits

section CappedOrbit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {f : M → ℝ}
  {ε : ℝ} {Ham : ℝ → M → ℝ} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

/-- The **constant orbit** at a critical point `x` of `f`: for `ε ≠ 0` and `H t = ε f`, the constant
loop at `x` is a contractible `1`-periodic orbit of `X_{H_t} = ω.hamiltonianVectorField (-H_t)`. -/
def constOrbit (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : criticalPoints I f) :
    contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-Ham t)) 1 :=
  ⟨fun _ ↦ x, by
    rw [hamiltonianVectorField_neg_eq hHε]
    exact hω.const_mem_contractiblePeriodicSolutions_hamiltonianVectorField_smul hε
      (by rw [criticalPoints_neg]; exact x.property)⟩

/-- The constant orbit at `x` stays at `x`. -/
@[simp]
theorem constOrbit_apply (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : criticalPoints I f) (t : ℝ) : (constOrbit hω hε hHε x).val t = x :=
  (rfl)

/-- The **constant solution of a class of loops**: for `ε ≠ 0` and `H t = ε f`, the constant orbit
at a critical point `x` of `f` whose constant loop lies in the class `c`, as a `1`-periodic
solution of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` whose loop lies in `c`. -/
def constSolution (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : {x : criticalPoints I f //
      ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c}) :
    {y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-Ham t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop y) = c} :=
  ⟨Set.inclusion contractiblePeriodicSolutions_subset (constOrbit hω hε hHε x.val), by
    rw [periodicSolutionLoop_eq_const fun t ↦ by rw [Set.coe_inclusion, constOrbit_apply]]
    exact x.property⟩

/-- The constant solution at `x` stays at `x`. -/
@[simp]
theorem constSolution_apply (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : {x : criticalPoints I f //
      ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c}) (t : ℝ) :
    (constSolution hω hε hHε x).val.val t = x.val :=
  (rfl)

variable (R : ReferenceLoops I ω)

/-- The **capped orbit of a critical point `x` and a torus class `h`** of a class `c` of loops
that contains the constant loop at `x`: for `ε ≠ 0` and `H t = ε f`, the constant solution at
`x`, with a capping that goes to the class of the constant disc at `x` under
`SymplecticGeometry.Floer.LoopCappedOrbit.toDiscCappedOrbit` (one is chosen, by
`SymplecticGeometry.Floer.LoopCappedOrbit.exists_toDiscCappedOrbit_eq_const`), translated by
`h`. -/
def cappedOrbit (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : {x : criticalPoints I f //
      ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c})
    (h : torusClasses c) : LoopCappedOrbit R Ham c :=
  h +ᵥ ⟨constSolution hω hε hHε x,
    (LoopCappedOrbit.exists_toDiscCappedOrbit_eq_const
      (ZerothHomotopy.containsConst_iff.2 ⟨(x.val : M), x.property⟩)
      (constSolution hω hε hHε x)
      (fun t ↦ by rw [constSolution_apply, constSolution_apply])).choose⟩

/-- The capped orbit of `(x, h)` is the translate by `h` of the constant solution at `x` with
the chosen capping by the constant disc. -/
theorem cappedOrbit_def (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : {x : criticalPoints I f //
      ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c})
    (h : torusClasses c) :
    cappedOrbit R hω hε hHε x h =
      h +ᵥ ⟨constSolution hω hε hHε x,
        (LoopCappedOrbit.exists_toDiscCappedOrbit_eq_const
          (ZerothHomotopy.containsConst_iff.2 ⟨(x.val : M), x.property⟩)
          (constSolution hω hε hHε x)
          (fun t ↦ by rw [constSolution_apply, constSolution_apply])).choose⟩ :=
  (rfl)

/-- The solution of the capped orbit of `(x, h)` is the constant solution at `x`. -/
@[simp]
theorem cappedOrbit_fst (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : {x : criticalPoints I f //
      ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c})
    (h : torusClasses c) :
    (cappedOrbit R hω hε hHε x h).fst = constSolution hω hε hHε x := by
  rw [cappedOrbit_def, LoopCappedOrbit.vadd_fst]

/-- Translating the capped orbit of `(x, h)` by a torus class `h'` gives that of
`(x, h' + h)`. -/
@[simp]
theorem vadd_cappedOrbit (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : {x : criticalPoints I f //
      ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c})
    (h h' : torusClasses c) :
    h' +ᵥ cappedOrbit R hω hε hHε x h = cappedOrbit R hω hε hHε x (h' + h) := by
  rw [cappedOrbit_def, cappedOrbit_def, vadd_vadd]

/-- The capped orbit of `(x, 0)` goes to the constant solution at `x`, capped by the class of
the constant disc, under the comparison with the disc-capped orbits. -/
theorem toDiscCappedOrbit_cappedOrbit_zero (hω : ω.IsNondegenerate) (hε : ε ≠ 0)
    (hHε : ∀ t, Ham t = ε • f)
    (x : {x : criticalPoints I f //
      ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c}) :
    LoopCappedOrbit.toDiscCappedOrbit
        (ZerothHomotopy.containsConst_iff.2 ⟨(x.val : M), x.property⟩)
        (cappedOrbit R hω hε hHε x 0) =
      ⟨⟨(constSolution hω hε hHε x).val.val, mem_contractiblePeriodicSolutions_of_mk_eq
          (ZerothHomotopy.containsConst_iff.2 ⟨(x.val : M), x.property⟩)
          (constSolution hω hε hHε x).property⟩,
        DiscClass.const (fun t ↦ by rw [constSolution_apply, constSolution_apply])⟩ := by
  rw [cappedOrbit_def, zero_vadd]
  exact (LoopCappedOrbit.exists_toDiscCappedOrbit_eq_const _ _ _).choose_spec

/-- For `ε ≠ 0` and `H t = ε f`, distinct pairs of a critical point of `f` whose constant loop
lies in `c` and a torus class of `c` have distinct capped orbits. -/
theorem cappedOrbit_injective (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f) :
    Function.Injective fun p : {x : criticalPoints I f //
        ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c} ×
          torusClasses c ↦
      cappedOrbit R hω hε hHε p.1 p.2 := by
  rintro ⟨x, h⟩ ⟨y, h'⟩ hxy
  have hfst := congrArg LoopCappedOrbit.fst hxy
  simp only [cappedOrbit_fst] at hfst
  obtain rfl : x = y := Subtype.ext <| Subtype.ext <| by
    simpa only [constSolution_apply] using congrArg (fun γ ↦ γ.val.val 0) hfst
  simp only [cappedOrbit_def] at hxy
  exact Prod.ext rfl (IsCancelVAdd.right_cancel _ _ _ hxy)

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **The solutions of a small multiple of a function in a class of loops are constant.** Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M` and `f` a `C²` function. There
is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and `H t = ε f`, every `1`-periodic solution of
`X_{H_t} = ω.hamiltonianVectorField (-H_t)` whose loop lies in a class `c` is the constant
solution at a critical point of `f` whose constant loop lies in `c`. -/
theorem exists_pos_forall_exists_constSolution_eq (hω : ω.IsNondegenerate)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε (hε : 0 < ε), ε ≤ ε₀ → ∀ {Ham : ℝ → M → ℝ} (hHε : ∀ t, Ham t = ε • f)
      {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
      (y : {y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-Ham t)) 1 //
        ZerothHomotopy.mk (periodicSolutionLoop y) = c}),
      ∃ x, constSolution hω hε.ne' hHε x = y := by
  obtain ⟨ε₀, hε₀, hper⟩ := exists_pos_forall_periodicSolutions_eq_image_criticalPoints hω hf
  refine ⟨ε₀, hε₀, fun ε hε hεle Ham hHε c y ↦ ?_⟩
  obtain ⟨z, hz, hγ⟩ : y.val.val ∈ (fun x _ ↦ x) '' criticalPoints I f := by
    rw [← (hper ε hε hεle hHε).1]
    exact y.val.property
  have hloop := periodicSolutionLoop_eq_const (γ := y.val) fun t ↦ congrFun hγ.symm t
  exact ⟨⟨⟨z, hz⟩, hloop ▸ y.property⟩, Subtype.ext <| Subtype.ext <| funext fun t ↦ by
    rw [constSolution_apply, ← hγ]⟩

/-- **A small multiple of a function has no capped solutions in a class without constant
loops.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M` and `f` a `C²`
function. There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and `H t = ε f`, for any reference loops
`R`, the capped solutions `LoopCappedOrbit R H c` of a class `c` of loops that contains no constant
loop form an empty type. -/
theorem exists_pos_forall_isEmpty (hω : ω.IsNondegenerate) (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {Ham : ℝ → M → ℝ}, (∀ t, Ham t = ε • f) →
      ∀ (R : ReferenceLoops I ω) {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)},
        ¬c.ContainsConst → IsEmpty (LoopCappedOrbit R Ham c) := by
  obtain ⟨ε₀, hε₀, hconst⟩ := exists_pos_forall_exists_constSolution_eq hω hf
  refine ⟨ε₀, hε₀, fun ε hε hεle Ham hHε R c hc ↦ ⟨fun p ↦ hc ?_⟩⟩
  obtain ⟨x, -⟩ := hconst ε hε hεle hHε p.fst
  exact ZerothHomotopy.containsConst_iff.2 ⟨(x.val : M), x.property⟩

/-- **The capped solutions of a small multiple of a function in a class of constant loops.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M` and `f` a `C²` function.
There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and `H t = ε f`, for any reference loops `R` and any
class `c` of loops, the map sending a critical point `x` of `f` whose constant loop lies in `c`
and a torus class `h` of `c` to the capped orbit
`SymplecticGeometry.Floer.SmallHamiltonian.cappedOrbit` of `(x, h)` is a bijection onto the capped
solutions `LoopCappedOrbit R H c`. When `c` contains no constant loop, there are no such
critical points; `exists_pos_forall_bijective_cappedOrbit_pathComponent` describes them when `c`
is the class of a constant loop. -/
theorem exists_pos_forall_bijective_cappedOrbit (hω : ω.IsNondegenerate)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε (hε : 0 < ε), ε ≤ ε₀ → ∀ {Ham : ℝ → M → ℝ} (hHε : ∀ t, Ham t = ε • f)
      (R : ReferenceLoops I ω) (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)),
      Function.Bijective fun p : {x : criticalPoints I f //
          ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c} ×
            torusClasses c ↦
        cappedOrbit R hω hε.ne' hHε p.1 p.2 := by
  obtain ⟨ε₀, hε₀, hconst⟩ := exists_pos_forall_exists_constSolution_eq hω hf
  refine ⟨ε₀, hε₀, fun ε hε hεle Ham hHε R c ↦ ⟨cappedOrbit_injective R hω hε.ne' hHε, ?_⟩⟩
  intro p
  obtain ⟨x, hx⟩ := hconst ε hε hεle hHε p.fst
  obtain ⟨h, hh⟩ : AddAction.orbitRel (torusClasses c) (LoopCappedOrbit R Ham c) p
      (cappedOrbit R hω hε.ne' hHε x 0) :=
    LoopCappedOrbit.addOrbitRel_iff.2 (by rw [cappedOrbit_fst, hx])
  refine ⟨(x, h), ?_⟩
  rw [← hh]
  dsimp only
  rw [vadd_cappedOrbit, add_zero]

/-- **The capped solutions of a small multiple of a function in the class of constant loops of
a path component.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`
and `f` a `C²` function. There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and `H t = ε f`, for any
reference loops `R` and any point `m` of `M`, the map sending a critical point `x` of `f` in the
path component of `m` and a torus class `h` of the class `c` of the constant loop at `m` to the
capped orbit `SymplecticGeometry.Floer.SmallHamiltonian.cappedOrbit` of `(x, h)` is a bijection
onto the capped solutions `LoopCappedOrbit R H c`. -/
theorem exists_pos_forall_bijective_cappedOrbit_pathComponent (hω : ω.IsNondegenerate)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε (hε : 0 < ε), ε ≤ ε₀ → ∀ {Ham : ℝ → M → ℝ} (hHε : ∀ t, Ham t = ε • f)
      (R : ReferenceLoops I ω) (m : M),
      Function.Bijective fun p : {x : criticalPoints I f // (x : M) ∈ pathComponent m} ×
            torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) ↦
        cappedOrbit R hω hε.ne' hHε
          ⟨p.1.val, ZerothHomotopy.mk_const_eq_mk_const_iff.2
            (mem_pathComponent_iff.1 p.1.property).symm⟩
          p.2 := by
  obtain ⟨ε₀, hε₀, hbij⟩ := exists_pos_forall_bijective_cappedOrbit hω hf
  refine ⟨ε₀, hε₀, fun ε hε hεle Ham hHε R m ↦ ?_⟩
  let e : {x : criticalPoints I f // (x : M) ∈ pathComponent m} ≃
      {x : criticalPoints I f //
        ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) =
          ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_pathComponent_iff.trans
      ⟨fun h ↦ ZerothHomotopy.mk_const_eq_mk_const_iff.2 h.symm,
        fun h ↦ (ZerothHomotopy.mk_const_eq_mk_const_iff.1 h).symm⟩
  exact (hbij ε hε hεle hHε R _).comp (e.prodCongr (Equiv.refl _)).bijective

end CappedOrbit

section Grading

open Module

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {f : M → ℝ}
  [I.Boundaryless] [T2Space M] [CompactSpace M] (hω : ω.IsSymplectic)
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **The grading of the generators.** Let `ω` be a symplectic form on a compact boundaryless
manifold `M`, `G` a complex model of its tangent spaces, and `f` a Morse function. There is
`ε₀ > 0` such that for `0 < ε ≤ ε₀` and `H t = ε f`, for any reference loops `R` and any class `c`
of loops, the capped orbit of a critical point `x` of `f` whose constant loop lies in `c` and a
torus class `h` of `c` has grading `ind_x(f) + 2 c₁(h)`, for the Chern homomorphism
`c₁ = chernHomologyHom` of `ω` with the model `G`. -/
theorem exists_pos_forall_grading_cappedOrbit (hf : IsMorse I f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε (hε : 0 < ε), ε ≤ ε₀ →
      ∀ {Ham : ℝ → M → ℝ}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-Ham p.1) p.2⟩ : TangentBundle I M)))
        (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t)) (hHε : ∀ t, Ham t = ε • f)
        (R : ReferenceLoops I ω) {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
        (x : {x : criticalPoints I f //
          ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) (x : M)) = c})
        (h : torusClasses c),
          LoopCappedOrbit.grading hX hω hH
              (cappedOrbit R hω.isNondegenerate hε.ne' hHε x h) =
            manifoldMorseIndex I f x + 2 * hω.isNondegenerate.chernHomologyHom G
              (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  obtain ⟨ε₀, hε₀, hnorm⟩ := DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex
    hω (-hω.isNondegenerate.chernHomologyHom G)
    (fun y a ↦ by
      rw [AddMonoidHom.neg_apply, hω.isNondegenerate.chernHomologyHom_hurewiczIntHom G, neg_neg])
    hf
  refine ⟨ε₀, hε₀, fun ε hε hεle Ham hX hH hHε R c x h ↦ ?_⟩
  have hc : c.ContainsConst := ZerothHomotopy.containsConst_iff.2 ⟨(x.val : M), x.property⟩
  obtain ⟨_, -, hgr⟩ := hnorm ε hε hεle hX hH hHε
    ⟨(constSolution hω.isNondegenerate hε.ne' hHε x).val.val,
      mem_contractiblePeriodicSolutions_of_mk_eq hc
        (constSolution hω.isNondegenerate hε.ne' hHε x).property⟩
  rw [← add_zero h, ← vadd_cappedOrbit, LoopCappedOrbit.grading_vadd hX hω hH G,
    LoopCappedOrbit.grading_toDiscCappedOrbit hX hω hH G hc, toDiscCappedOrbit_cappedOrbit_zero,
    hgr, add_zero]
  simp only [constSolution_apply]

end Grading

end SymplecticGeometry.Floer.SmallHamiltonian

end
