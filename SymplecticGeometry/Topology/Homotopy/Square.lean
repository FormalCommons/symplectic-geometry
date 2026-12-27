/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Homotopy.Homotopic.Homotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# A square of homotopies

Let `K : I × I × X → Y` be continuous. Read with its first coordinate fixed at `0` and at `1`, it
gives two homotopies `F` from `f₀` to `f₁` and `F'` from `g₀` to `g₁`; read with its second
coordinate fixed at `0` and at `1`, it gives two homotopies `C₀` from `f₀` to `g₀` and `C₁` from
`f₁` to `g₁`. Then `F` is homotopic relative to its ends, in the sense of Tau Ceti's
`ContinuousMap.Homotopy.Homotopic`, to the concatenation `C₀.trans (F'.trans C₁.symm)` that goes
around the other three sides of the square.

The proof composes `K` with a homotopy of paths in the square `I × I`, from its left side to the
path along its three other sides. Such a homotopy exists since `I × I` is convex, hence
contractible and simply connected (Mathlib's `Convex.contractibleSpace` and
`SimplyConnectedSpace.paths_homotopic`). This is the free version, with a parameter in `X`, of the
fact that a square in a space commutes in its fundamental groupoid.

## Main results

* `ContinuousMap.Homotopy.homotopic_trans_trans_symm_of_continuous`: a homotopy is homotopic
  relative to its ends to the concatenation along the three other sides of a square.
-/

public section

open unitInterval

namespace ContinuousMap.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ g₀ g₁ : C(X, Y)}

/-- The path in the square `I × I` from `(0, 0)` to `(0, 1)` along its three sides other than
`{0} × I`: along the bottom, up the right side, and back along the top. -/
private noncomputable def threeSides : Path ((0 : I), (0 : I)) ((0 : I), (1 : I)) :=
  ((Path.id).prod (Path.refl 0)).trans
    (((Path.refl 1).prod (Path.id)).trans ((Path.id).prod (Path.refl 1)).symm)

/-- **A square of homotopies.** For a continuous `K : I × I × X → Y` whose sides `K (0, ·, ·)`,
`K (1, ·, ·)`, `K (·, 0, ·)` and `K (·, 1, ·)` are the homotopies `F` from `f₀` to `f₁`, `F'` from
`g₀` to `g₁`, `C₀` from `f₀` to `g₀` and `C₁` from `f₁` to `g₁`, the homotopy `F` is homotopic
relative to its ends to `C₀.trans (F'.trans C₁.symm)`. -/
theorem homotopic_trans_trans_symm_of_continuous {F : Homotopy f₀ f₁} {F' : Homotopy g₀ g₁}
    {C₀ : Homotopy f₀ g₀} {C₁ : Homotopy f₁ g₁} (K : I × I × X → Y) (hK : Continuous K)
    (hF : ∀ t x, K (0, t, x) = F (t, x)) (hF' : ∀ t x, K (1, t, x) = F' (t, x))
    (hC₀ : ∀ r x, K (r, 0, x) = C₀ (r, x)) (hC₁ : ∀ r x, K (r, 1, x) = C₁ (r, x)) :
    F.Homotopic (C₀.trans (F'.trans C₁.symm)) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨Φ⟩ := SimplyConnectedSpace.paths_homotopic
    ((Path.refl (0 : I)).prod Path.id) threeSides
  refine Homotopic.of_continuous (fun p ↦ K ((Φ (p.2.1, p.1)).1, (Φ (p.2.1, p.1)).2, p.2.2))
    (hK.comp (by fun_prop)) (fun s x ↦ ?_) (fun s x ↦ ?_) (fun t x ↦ ?_) (fun t x ↦ ?_)
  · simp [hF]
  · simp [hF]
  · simp [hF]
  · simp only [Φ.apply_one, Path.coe_toContinuousMap]
    rw [threeSides, Path.trans_apply, trans_apply]
    split_ifs
    · simp [hC₀]
    rw [Path.trans_apply, trans_apply]
    split_ifs
    · simp [hF']
    · simp [hC₁]

end ContinuousMap.Homotopy

end
