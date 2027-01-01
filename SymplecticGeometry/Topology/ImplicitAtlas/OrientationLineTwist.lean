/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.LineTwist

/-!
# The twists by the orientation lines of `E_(J∖I)` and of `E_I`

For an implicit atlas with obstruction spaces `E_α` and finite sets of indices `I` and `J`, the
comparisons of orientation sheaves between the regular loci `X_J^reg` and `X_I^reg` twist a sheaf
of `k`-modules by the orientation line of `E_(J∖I) = ∏_(α ∈ J∖I) E_α`: they apply the internal
hom `Hom(k ⊗ o(E_(J∖I)), -)` of `ModuleCat k` to it. This file gives that functor a notation, so
that both the slice comparisons of `SliceNormalOrientation/Basic.lean` and the comparisons of the
two steps of the split coordinate in `SplitSliceIso.lean`, which does not import that file, can
write it. It also gives a notation to the twist `Hom(k ⊗ o(E_I), -)` by the orientation line of
the whole space `E_I = ∏_(α ∈ I) E_α`, which the virtual orientation sheaf and its comparisons
apply.

## Notation

* `𝕆[k, E](I, J)`, scoped in `TauCeti.ImplicitAtlasWithBoundary`: the functor
  `Hom(k ⊗ o(E_(J∖I)), -)` on `ModuleCat k`.
* `𝕆ₑ[k, E] I`, scoped in `TauCeti.ImplicitAtlasWithBoundary`: the functor
  `Hom(k ⊗ o(E_I), -)` on `ModuleCat k`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.1
  (the orientation line of a real vector space) and 4.1.3 (the virtual orientation sheaf, whose
  compatibility with the footprint maps `ψ_IJ` uses this twist).
-/

public section

namespace TauCeti.ImplicitAtlasWithBoundary

/-- `𝕆ₑ[k, E] I` is the twist `Hom(k ⊗ o(E_I), -)` by the `k`-module `k ⊗ o(E_I)`, for the
orientation module `o(E_I)` of the whole space `E_I = ∏_(α ∈ I) E_α`. It twists the orientation
sheaf of the regular locus in the virtual orientation sheaf and in its comparisons. -/
-- `k` and `E` are arguments, since a notation that is not local cannot see the section variables
-- of the file that uses it. The ascription of `E` lets the expansion elaborate here, where `E`
-- has no type yet, so that `notation3` builds a delaborator for it. The expansion is the twist
-- `𝕆ᵥ[k] F` at the product `F = E_I`; it opens the scope `TauCeti` of that notation itself,
-- so that it elaborates where only this scope is open.
-- The expansion of `𝕆[k, E](I, J)` below is this one at `J \ I`; declared later, its delaborator
-- is tried first, so that `𝕆[k, E](I, J)` does not print as `𝕆ₑ[k, E] (J \ I)`.
scoped notation3:max "𝕆ₑ[" k ", " E "] " I:max =>
  (open scoped TauCeti in 𝕆ᵥ[k] ((α : (I : Finset _)) → (E : _ → Type _) α.val))

/-- `𝕆[k, E](I, J)` is the twist `Hom(k ⊗ o(E_(J∖I)), -)` by the `k`-module `k ⊗ o(E_(J∖I))`, for
the orientation module `o(E_(J∖I))` of `E_(J∖I) = ∏_(α ∈ J∖I) E_α`. It twists the pullback in
`regLocusSliceTwistedOrientationSheaf`, the slice comparisons built on that sheaf, and the
slice isomorphisms of the two steps of the split coordinate in `SplitSliceIso.lean`. -/
-- As for `𝕆ₑ[k, E] I`, `k` and `E` are arguments and `E` is ascribed a type. `I` and `J` are
-- written as a pair in parentheses, not side by side: `notation3` puts no space between two
-- juxtaposed arguments that print in parentheses, and takes no spacing hint there, so
-- `(I.map f) (J.map f)` would print run together.
scoped notation3:max "𝕆[" k ", " E "]" "(" I ", " J ")" =>
  (open scoped TauCeti in 𝕆ᵥ[k] ((α : (J \ I : Finset _)) → (E : _ → Type _) α.val))

/-! The notation prints back as written, also when its arguments print in parentheses. Inside
this namespace the scope `TauCeti` is open as well, so the delaborator of `𝕆ᵥ[k] F` is active
too; those of the two notations above take precedence over it. -/

/--
trace: E : ℕ → Type
inst✝¹ : (n : ℕ) → NormedAddCommGroup (E n)
inst✝ : (n : ℕ) → NormedSpace ℝ (E n)
I J : Finset ℕ
f : ℕ ↪ ℕ
⊢ ∃ F G, F = 𝕆[ℤ, E](Finset.map f I, Finset.map f J) ∧ G = 𝕆[ℤ, E](I, J)
-/
#guard_msgs in
example (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (I J : Finset ℕ) (f : ℕ ↪ ℕ) :
    ∃ F G, F = 𝕆[ℤ, E](I.map f, J.map f) ∧ G = 𝕆[ℤ, E](I, J) := by
  trace_state
  exact ⟨_, _, rfl, rfl⟩

/--
trace: E : ℕ → Type
inst✝¹ : (n : ℕ) → NormedAddCommGroup (E n)
inst✝ : (n : ℕ) → NormedSpace ℝ (E n)
I : Finset ℕ
f : ℕ ↪ ℕ
⊢ ∃ F G, F = 𝕆ₑ[ℤ, E] (Finset.map f I) ∧ G = 𝕆ₑ[ℤ, E] I
-/
#guard_msgs in
example (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (I : Finset ℕ) (f : ℕ ↪ ℕ) :
    ∃ F G, F = 𝕆ₑ[ℤ, E] (I.map f) ∧ G = 𝕆ₑ[ℤ, E] I := by
  trace_state
  exact ⟨_, _, rfl, rfl⟩

end TauCeti.ImplicitAtlasWithBoundary

/-! Where only the scope `TauCeti.ImplicitAtlasWithBoundary` is open, the notations elaborate and
print as inside it. -/

open scoped TauCeti.ImplicitAtlasWithBoundary in
/--
trace: E : ℕ → Type
inst✝¹ : (n : ℕ) → NormedAddCommGroup (E n)
inst✝ : (n : ℕ) → NormedSpace ℝ (E n)
I J : Finset ℕ
⊢ ∃ F G, F = 𝕆[ℤ, E](I, J) ∧ G = 𝕆ₑ[ℤ, E] I
-/
#guard_msgs in
example (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (I J : Finset ℕ) :
    ∃ F G, F = 𝕆[ℤ, E](I, J) ∧ G = 𝕆ₑ[ℤ, E] I := by
  trace_state
  exact ⟨_, _, rfl, rfl⟩
