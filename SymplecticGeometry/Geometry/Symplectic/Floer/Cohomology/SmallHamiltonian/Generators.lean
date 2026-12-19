/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Orbit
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
* **Capped orbits.** For every `ε ≠ 0`, a critical point `x` of `f` and a spherical class `h` give
  the capped orbit `SymplecticGeometry.Floer.SmallHamiltonian.cappedOrbit`: the constant loop at
  `x` (`SymplecticGeometry.Floer.SmallHamiltonian.constOrbit`), with the class of the constant disc
  translated by `h`. This map is injective for every `ε ≠ 0`, and onto the capped orbits
  `SymplecticGeometry.Floer.DiscCappedOrbit ω H` for small `ε > 0`: these are
  `Crit(f) × π`, for the group `π` of spherical classes.
* **Grading.** For a symplectic `ω` and small `ε > 0`, the capped orbit of `(x, h)` has grading
  `ind_x(f) + 2 c₁(h)`, from the normalization
  `SymplecticGeometry.Floer.DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`
  and the recapping law `SymplecticGeometry.Floer.DiscCappedOrbit.grading_vadd`.

The bijection with `Crit(f) × π` and the grading of `(x, h)` adapt the proof of Tau Ceti's
`TauCeti.Floer.CappedOrbit.exists_pos_forall_encard_grading_eq_encard`
(`TauCeti/Geometry/Symplectic/Floer/Cap/ConstantOrbit.lean`) from orbit caps and the period group
to `SymplecticGeometry.Floer.DiscCappedOrbit` and spherical classes: the same map, sending `(x, h)`
to the constant orbit at `x` with `h +ᵥ` the class of the constant disc, the same inverse
`q -ᵥ const`, the same injectivity argument (constant orbits agreeing at time `0` are equal, and
the translation cancels), and the same grading computation from the recapping law and the
normalization for constant orbits. Where Tau Ceti's theorem counts the capped orbits of each
grading on a path-connected `M`, the statements here give the bijection itself.

For `ε ≠ 0` the critical points of `H t = ε f` are those of `f`, and their Morse indices for
`ε > 0` are the same, so the statements may be read with `H` in place of `f`. None of them needs
`M` to be connected.

## Main definitions

* `SymplecticGeometry.Floer.SmallHamiltonian.constOrbit`: the constant orbit at a critical point.
* `SymplecticGeometry.Floer.SmallHamiltonian.cappedOrbit`: the capped orbit of a critical point and
  a spherical class.

## Main results

In the namespace `SymplecticGeometry.Floer.SmallHamiltonian`:

* `exists_pos_forall_fixedPoints_eq_and_isNondegenerateFixedPt`: for small `ε > 0` the
  time-one map fixes exactly the critical points of `f`, nondegenerately.
* `exists_pos_forall_periodicSolutions_eq_image_criticalPoints`: for small `ε > 0` the
  (contractible) `1`-periodic orbits are the constant loops at the critical points.
* `cappedOrbit_injective`, `exists_pos_forall_bijective_cappedOrbit`: the capped orbits are
  `Crit(f) × π` for small `ε > 0`.
* `exists_pos_forall_grading_cappedOrbit`: the capped orbit of `(x, h)` has grading
  `ind_x(f) + 2 c₁(h)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.5 (the Hamiltonian `ε H₀` of a Morse function
  `H₀`, its one-periodic orbits and their grading)
-/

public section

noncomputable section

open AlgebraicTopology HomotopyGroup TauCeti TauCeti.Floer
open scoped Manifold

namespace SymplecticGeometry.Floer.SmallHamiltonian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Orbits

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

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {f : M → ℝ}
  {ε : ℝ} {Ham : ℝ → M → ℝ}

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

/-- The **capped orbit of a critical point `x` and a spherical class `h`**: for `ε ≠ 0` and
`H t = ε f`, the constant orbit at `x`, with the disc class of the constant disc at `x` translated
by `h`. -/
def cappedOrbit (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : criticalPoints I f) (h : sphericalClasses M 1) : DiscCappedOrbit ω Ham :=
  ⟨constOrbit hω hε hHε x, h +ᵥ DiscClass.mk (isSmoothBasedCap_orbitLoop_const
    (fun t ↦ by rw [constOrbit_apply, constOrbit_apply])).homotopyClass⟩

/-- The capped orbit of `(x, h)` is the constant orbit at `x` with the class of the constant disc
translated by `h`. -/
theorem cappedOrbit_def (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : criticalPoints I f) (h : sphericalClasses M 1) :
    cappedOrbit hω hε hHε x h =
      ⟨constOrbit hω hε hHε x, h +ᵥ DiscClass.mk (isSmoothBasedCap_orbitLoop_const
        (fun t ↦ by rw [constOrbit_apply, constOrbit_apply])).homotopyClass⟩ :=
  (rfl)

/-- The orbit of the capped orbit of `(x, h)` is the constant orbit at `x`. -/
@[simp]
theorem cappedOrbit_fst (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : criticalPoints I f) (h : sphericalClasses M 1) :
    (cappedOrbit hω hε hHε x h).1 = constOrbit hω hε hHε x :=
  (rfl)

/-- The disc class of the capped orbit of `(x, h)` is the class of the constant disc at `x`
translated by `h`. -/
@[simp]
theorem cappedOrbit_snd (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : criticalPoints I f) (h : sphericalClasses M 1) :
    (cappedOrbit hω hε hHε x h).2 = h +ᵥ DiscClass.mk (isSmoothBasedCap_orbitLoop_const
      (fun t ↦ by rw [cappedOrbit_fst, constOrbit_apply, constOrbit_apply])).homotopyClass :=
  (rfl)

/-- Translating the capped orbit of `(x, h)` by a spherical class `h'` gives that of
`(x, h' + h)`. -/
@[simp]
theorem vadd_cappedOrbit (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f)
    (x : criticalPoints I f) (h h' : sphericalClasses M 1) :
    h' +ᵥ cappedOrbit hω hε hHε x h = cappedOrbit hω hε hHε x (h' + h) := by
  rw [cappedOrbit_def, cappedOrbit_def, Sigma.vadd_mk, vadd_vadd]

/-- For `ε ≠ 0` and `H t = ε f`, distinct pairs of a critical point of `f` and a spherical class
have distinct capped orbits. -/
theorem cappedOrbit_injective (hω : ω.IsNondegenerate) (hε : ε ≠ 0) (hHε : ∀ t, Ham t = ε • f) :
    Function.Injective fun p : criticalPoints I f × sphericalClasses M 1 ↦
      cappedOrbit hω hε hHε p.1 p.2 := by
  rintro ⟨x, h⟩ ⟨y, h'⟩ hxy
  simp only [cappedOrbit_def, Sigma.mk.injEq] at hxy
  obtain ⟨hc, hq⟩ := hxy
  obtain rfl : x = y := Subtype.ext <| by
    simpa only [constOrbit_apply] using congrArg (fun γ ↦ γ.val 0) hc
  rw [heq_eq_eq, vadd_right_cancel_iff] at hq
  rw [hq]

/-- **The capped orbits of a small multiple of a function are `Crit(f) × π`.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M` and `f` a `C²` function. There is
`ε₀ > 0` such that for `0 < ε ≤ ε₀` and `H t = ε f`, the map sending a critical point `x` of `f`
and a spherical class `h` to the capped orbit
`SymplecticGeometry.Floer.SmallHamiltonian.cappedOrbit` of `(x, h)` is a bijection onto the capped
orbits of `H`. -/
theorem exists_pos_forall_bijective_cappedOrbit [I.Boundaryless] [T2Space M] [CompactSpace M]
    (hω : ω.IsNondegenerate) (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε (hε : 0 < ε), ε ≤ ε₀ → ∀ {Ham : ℝ → M → ℝ} (hHε : ∀ t, Ham t = ε • f),
      Function.Bijective fun p : criticalPoints I f × sphericalClasses M 1 ↦
        cappedOrbit hω hε.ne' hHε p.1 p.2 := by
  obtain ⟨ε₀, hε₀, hper⟩ := exists_pos_forall_periodicSolutions_eq_image_criticalPoints hω hf
  refine ⟨ε₀, hε₀, fun ε hε hεle Ham hHε ↦ ⟨cappedOrbit_injective hω hε.ne' hHε, ?_⟩⟩
  rintro ⟨γ, q⟩
  obtain ⟨z, hz, hγ⟩ : γ.val ∈ (fun x _ ↦ x) '' criticalPoints I f := by
    rw [← (hper ε hε hεle hHε).2]
    exact γ.property
  obtain rfl : constOrbit hω hε.ne' hHε ⟨z, hz⟩ = γ := Subtype.ext hγ
  exact ⟨(⟨z, hz⟩, q -ᵥ DiscClass.mk (isSmoothBasedCap_orbitLoop_const
    (fun t ↦ by rw [constOrbit_apply, constOrbit_apply])).homotopyClass), by
      dsimp only
      rw [cappedOrbit_def, vsub_vadd]⟩

end CappedOrbit

section Grading

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {f : M → ℝ}
  [I.Boundaryless] [T2Space M] [CompactSpace M] (hω : ω.IsSymplectic)
  (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)
  (hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a)

/-- **The grading of the generators.** Let `ω` be a symplectic form on a compact boundaryless
manifold `M`, with first Chern number `chern` on spherical classes, and `f` a Morse function. There
is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and `H t = ε f`, the capped orbit of a critical point `x` of
`f` and a spherical class `h` has grading `ind_x(f) + 2 c₁(h)`. -/
theorem exists_pos_forall_grading_cappedOrbit (hf : IsMorse I f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε (hε : 0 < ε), ε ≤ ε₀ →
      ∀ {Ham : ℝ → M → ℝ}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-Ham p.1) p.2⟩ : TangentBundle I M)))
        (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t)) (hHε : ∀ t, Ham t = ε • f)
        (x : criticalPoints I f) (h : sphericalClasses M 1),
          DiscCappedOrbit.grading hX hω hH chern hc
              (cappedOrbit hω.isNondegenerate hε.ne' hHε x h) =
            manifoldMorseIndex I f x + 2 * chern h := by
  obtain ⟨ε₀, hε₀, hnorm⟩ :=
    DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex hω chern hc hf
  refine ⟨ε₀, hε₀, fun ε hε hεle Ham hX hH hHε x h ↦ ?_⟩
  obtain ⟨_, -, hgr⟩ := hnorm ε hε hεle hX hH hHε (constOrbit hω.isNondegenerate hε.ne' hHε x)
  rw [cappedOrbit_def, DiscCappedOrbit.grading_vadd, hgr, constOrbit_apply, add_comm]

end Grading

end SymplecticGeometry.Floer.SmallHamiltonian

end
