/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

/-!
# Acyclic models: the inductive choice of preimages

The method of acyclic models [EilenbergMacLane1953Acyclic] builds chain maps and homotopies by
choosing, degree by degree, an element on each generator whose image under the differential is
prescribed by the elements chosen in the degree below. This file makes that choice once, in the
following abstract setting:

* index types `ι n`, one for each degree `n : ℕ` (the generators of degree `n`);
* for each `i : ι n`, types `X n i` and `Y n i` and a map `d n i : X n i → Y n i` (the
  differential of the target on the generator `i`);
* an element `x₀ i : X 0 i` for each `i : ι 0`;
* for each `n` and each choice `s : ∀ i : ι n, X n i` of elements in degree `n`, a prescribed right
  side `r n s i : Y (n + 1) i` for each `i : ι (n + 1)`.

`SymplecticGeometry.inductivePreimage d x₀ r` is `x₀` in degree `0`, and in degree `n + 1` it is
a preimage under `d (n + 1) i` of `r n s i`, `s` being the elements chosen in degree `n`, or an
arbitrary element where there is none (`Function.invFun`). Suppose that `r 0 x₀` consists of
images under `d`, and that for every family `e` of elements in all degrees, `r (n + 1) (e (n + 1))`
does as soon as `d (n + 1) i (e (n + 1) i) = r n (e n) i` for all `i`. Then the chosen elements
`h` satisfy `d (n + 1) i (h (n + 1) i) = r n (h n) i` in every degree
(`SymplecticGeometry.d_inductivePreimage_succ`).

The definition abstracts the recursions of the private `chainMapGen` and `homotopyGen` of Tau
Ceti's `TauCeti/Algebra/Homology/AcyclicModels.lean`, behind
`TauCeti.AcyclicModels.MultiModelPresentation.chainMap` and
`TauCeti.AcyclicModels.MultiModelPresentation.homotopy`, to arbitrary families of maps; its
proof follows theirs.

## Main definitions

* `SymplecticGeometry.inductivePreimage`: the elements chosen degree by degree.

## Main results

* `SymplecticGeometry.d_inductivePreimage_succ`: their images under `d`.

## References

* [S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953),
  189–199][EilenbergMacLane1953Acyclic]
-/

public section

noncomputable section

namespace SymplecticGeometry

universe u v w

variable {ι : ℕ → Type u} {X : (n : ℕ) → ι n → Type v} {Y : (n : ℕ) → ι n → Type w}
  [∀ n i, Nonempty (X n i)]
  (d : ∀ n i, X n i → Y n i) (x₀ : ∀ i : ι 0, X 0 i)
  (r : ∀ n, (∀ i : ι n, X n i) → ∀ i : ι (n + 1), Y (n + 1) i)

/-- **The inductive choice of preimages.** The elements chosen degree by degree: `x₀` in degree
`0`, and in degree `n + 1`, on `i : ι (n + 1)`, a preimage under `d (n + 1) i` of `r n s i`, where
`s` are the elements chosen in degree `n`, or an arbitrary element if there is none. -/
def inductivePreimage : (n : ℕ) → (i : ι n) → X n i
  | 0 => x₀
  | n + 1 => fun i => Function.invFun (d (n + 1) i) (r n (inductivePreimage n) i)

/-- `SymplecticGeometry.inductivePreimage` in degree `0` is the given element. -/
theorem inductivePreimage_zero : inductivePreimage d x₀ r 0 = x₀ :=
  (rfl)

/-- `SymplecticGeometry.inductivePreimage` in degree `n + 1`: a preimage under `d (n + 1) i` of
the right side prescribed by the elements of degree `n`, if there is one. -/
theorem inductivePreimage_succ (n : ℕ) (i : ι (n + 1)) :
    inductivePreimage d x₀ r (n + 1) i =
      Function.invFun (d (n + 1) i) (r n (inductivePreimage d x₀ r n) i) :=
  (rfl)

/-- **The images of the chosen elements.** Suppose that the right sides prescribed by `x₀` are
images under `d`, and that for every family `e` of elements in all degrees, the right sides
prescribed by `e (n + 1)` are images under `d` as soon as `e (n + 1)` satisfies the formula below
with respect to `e n`. Then in every degree `n + 1` the image under `d` of the chosen element on
`i` is the right side `r n (h n) i` prescribed by the elements `h n` chosen in degree `n`. -/
theorem d_inductivePreimage_succ
    (h₀ : ∀ i : ι 1, ∃ b, d 1 i b = r 0 x₀ i)
    (hsucc : ∀ n (e : ∀ m (i : ι m), X m i), (∀ i, d (n + 1) i (e (n + 1) i) = r n (e n) i) →
      ∀ i : ι (n + 2), ∃ b, d (n + 2) i b = r (n + 1) (e (n + 1)) i)
    (n : ℕ) (i : ι (n + 1)) :
    d (n + 1) i (inductivePreimage d x₀ r (n + 1) i) = r n (inductivePreimage d x₀ r n) i := by
  induction n with
  | zero =>
    rw [inductivePreimage_succ, inductivePreimage_zero]
    exact Function.invFun_eq (h₀ i)
  | succ n ih =>
    rw [inductivePreimage_succ]
    exact Function.invFun_eq (hsucc n _ ih i)

end SymplecticGeometry

end
