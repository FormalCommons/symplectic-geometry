/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder.FrameChange

/-!
# Loops of linear symplectic maps related through two homotopies

Let `(V, ω₀)` be a finite-dimensional symplectic vector space. Two loops `g` and `κ` of linear
symplectic maps of `V` have the same Maslov index when `g t ∘ a' (1, t) = a (1, t) ∘ κ t` for two
homotopies `a`, `a'` through loops of linear symplectic maps that agree at `s = 0`
(`TauCeti.SymplecticForm.maslovIndex_eq_of_mul_eq_mul`). This is the step of a change of frame
argument in which two frames are compared with frames of another kind along two cylinders that
start on a common loop.

The proof combines Tau Ceti's laws `TauCeti.SymplecticForm.maslovIndex_mul`,
`TauCeti.SymplecticForm.maslovIndex_congr` and
`TauCeti.SymplecticForm.maslovIndex_eq_of_homotopy`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the change of the
  Conley–Zehnder index with the trivialization).
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V}

/-- **Comparing two loops through homotopies of loops.** Let `a` and `a'` be homotopies through
loops of linear symplectic maps (`a (s, 0) = a (s, 1)`), equal at `s = 0`. If two loops `g` and
`κ` satisfy `g t ∘ a' (1, t) = a (1, t) ∘ κ t`, they have the same Maslov index. -/
theorem maslovIndex_eq_of_mul_eq_mul (a a' : C(unitInterval × unitInterval, V →L[ℝ] V))
    (ha : ∀ p u v, ω₀ (a p u) (a p v) = ω₀ u v) (ha' : ∀ p u v, ω₀ (a' p u) (a' p v) = ω₀ u v)
    (hper : ∀ s, a (s, 0) = a (s, 1)) (hper' : ∀ s, a' (s, 0) = a' (s, 1))
    (h₀ : ∀ t, a (0, t) = a' (0, t)) {A B : V →L[ℝ] V} (g : Path A A) (κ : Path B B)
    (hg : ∀ t u v, ω₀ (g t u) (g t v) = ω₀ u v) (hκ : ∀ t u v, ω₀ (κ t u) (κ t v) = ω₀ u v)
    (hmul : ∀ t, g t * a' (1, t) = a (1, t) * κ t) :
    ω₀.maslovIndex g hg = ω₀.maslovIndex κ hκ := by
  -- The loops `t ↦ a (s, t)` and `t ↦ a' (s, t)`.
  let α (s : unitInterval) : Path (a (s, 0)) (a (s, 0)) :=
    ⟨⟨fun t ↦ a (s, t), by fun_prop⟩, rfl, (hper s).symm⟩
  let α' (s : unitInterval) : Path (a' (s, 0)) (a' (s, 0)) :=
    ⟨⟨fun t ↦ a' (s, t), by fun_prop⟩, rfl, (hper' s).symm⟩
  have hα (s : unitInterval) : ∀ t u v, ω₀ (α s t u) (α s t v) = ω₀ u v := fun t ↦ ha (s, t)
  have hα' (s : unitInterval) : ∀ t u v, ω₀ (α' s t u) (α' s t v) = ω₀ u v := fun t ↦ ha' (s, t)
  have e₁ := ω₀.maslovIndex_mul g (α' 1) hg (hα' 1)
  have e₂ := ω₀.maslovIndex_mul (α 1) κ (hα 1) hκ
  have e₃ : ω₀.maslovIndex (g.mul (α' 1)) (ω₀.apply_path_mul_apply hg (hα' 1)) =
      ω₀.maslovIndex ((α 1).mul κ) (ω₀.apply_path_mul_apply (hα 1) hκ) :=
    ω₀.maslovIndex_congr _ _ _ hmul
  have h₁ : ω₀.maslovIndex (α 0) (hα 0) = ω₀.maslovIndex (α 1) (hα 1) :=
    ω₀.maslovIndex_eq_of_homotopy (α 0) (α 1) a ha (fun _ ↦ rfl) (fun _ ↦ rfl) hper
  have h₁' : ω₀.maslovIndex (α' 0) (hα' 0) = ω₀.maslovIndex (α' 1) (hα' 1) :=
    ω₀.maslovIndex_eq_of_homotopy (α' 0) (α' 1) a' ha' (fun _ ↦ rfl) (fun _ ↦ rfl) hper'
  have h₂ : ω₀.maslovIndex (α 0) (hα 0) = ω₀.maslovIndex (α' 0) (hα' 0) :=
    ω₀.maslovIndex_congr _ _ _ h₀
  omega

end TauCeti.SymplecticForm

end
