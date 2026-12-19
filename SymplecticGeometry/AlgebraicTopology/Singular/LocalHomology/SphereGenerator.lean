/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.PointClass
import TauCeti.AlgebraicTopology.Singular.IntervalGenerator

/-!
# The standard generator of a sphere is a fundamental class, for any coefficients

Let `Sⁿ = TopCat.sphere n` and let `N` be a module over a ring `Λ`. Tau Ceti identifies the
reduced homology `H̃ₙ(Sⁿ; N)` with `N` (`TauCeti.reducedSingularHomologyTopCatSphereIso`). This
file shows that the image in `Hₙ(Sⁿ; N)` of a generator `g` of `N` is a fundamental class of `Sⁿ`
in the sense of `TauCeti.IsFundamentalClass`, in every degree `n`, including `n = 0`, where the
sphere is two points.

* For `n ≥ 1`, the local image at a point `x` is Tau Ceti's sphere class
  `TauCeti.diskBoundaryFundamentalClass N {x}ᶜ` applied to `g`, and that class is an isomorphism
  (`TauCeti.isIso_diskBoundaryFundamentalClass_compl_singleton`). This follows Tau Ceti's proofs
  of `TauCeti.isFundamentalClass_singularHomologyTopCatSphereGenerator` and of its local step
  `TauCeti.singularHomologyToLocalHomology_singularHomologyTopCatSphereGenerator`, which take the
  coefficients `ModuleCat.of k k` and the generator `1`.
* For `n = 0`, the class is `[-e₀] - [e₀]` with coefficient `g`
  (`TauCeti.reducedSingularHomologyTopCatSphereIso_zero_inv_ι`), whose local image at either pole
  is the class of that pole up to sign
  (`TauCeti.span_singularHomologyToLocalHomology_sub_singularHomology₀Section_eq_top`).

## Main results

* `TauCeti.singularHomologyToLocalHomology_reducedSingularHomologyTopCatSphereIso_inv`: for
  `n ≥ 1`, the local image of the class of `a ∈ N` is `TauCeti.diskBoundaryFundamentalClass`
  applied to `a`.
* `TauCeti.isFundamentalClass_reducedSingularHomologyTopCatSphereIso_inv`: the class of a
  generator of `N` is a fundamental class of `Sⁿ`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3 (fundamental classes).
-/

public section

noncomputable section

open CategoryTheory

universe w u

namespace TauCeti

variable {Λ : Type u} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- For `n ≥ 1`, the image of the class of `a ∈ N` in `Hₙ(Sⁿ; N)`, under the identification of
`N` with the reduced homology of the sphere, in the local homology `Hₙ(Sⁿ, Sⁿ ∖ {x}; N)` is the
sphere class `TauCeti.diskBoundaryFundamentalClass N {x}ᶜ` applied to `a`. -/
theorem singularHomologyToLocalHomology_reducedSingularHomologyTopCatSphereIso_inv (d : ℕ)
    (x : TopCat.sphere.{w} (d + 1)) (a : N) :
    singularHomologyToLocalHomology N x (d + 1)
        (((reducedSingularHomologyTopCatSphereIso N (d + 1)).inv ≫
          (reducedSingularHomologyι N (d + 1)).app (TopCat.sphere.{w} (d + 1))).hom a) =
      (diskBoundaryFundamentalClass N
        ({x}ᶜ : Set (TopCat.diskBoundary.{w} (d + 1 + 1)))).hom a := by
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ _ x _).trans ?_
  rw [diskBoundaryFundamentalClass_def]
  -- Both sides are the same composite, with the homology of the sphere presented as the homology
  -- of its singular simplicial set on the left.
  rfl

/-- **The standard generator of a sphere is a fundamental class, for any coefficients.** For a
module `N` over a ring `Λ` and a generator `g` of `N`, the image in `Hₙ(Sⁿ; N)` of `g` under the
identification `TauCeti.reducedSingularHomologyTopCatSphereIso` of `N` with the reduced homology
of the sphere is a fundamental class of `Sⁿ`, for every `n`, including `n = 0`. -/
theorem isFundamentalClass_reducedSingularHomologyTopCatSphereIso_inv (n : ℕ) {g : N}
    (hg : Λ ∙ g = ⊤) :
    IsFundamentalClass (M := TopCat.sphere.{w} n) (N := N) (n := n)
      (((reducedSingularHomologyTopCatSphereIso N n).inv ≫
        (reducedSingularHomologyι N n).app (TopCat.sphere.{w} n)).hom g) := by
  refine (isFundamentalClass_iff _).2 fun x ↦ ?_
  cases n with
  | zero =>
    have h0 := congrArg (fun φ ↦ φ.hom g) (reducedSingularHomologyTopCatSphereIso_zero_inv_ι.{w} N)
    -- `h0` is stated over `TopCat.sphere 0` with the poles of `TopCat.diskBoundary 1`, which is the
    -- same space only up to unfolding.
    erw [h0]
    exact span_singularHomologyToLocalHomology_sub_singularHomology₀Section_eq_top N
      sphereMinus_ne_spherePlus (eq_sphereMinus_or_eq_spherePlus x) hg
  | succ d =>
    -- As in `TauCeti.isFundamentalClass_singularHomologyTopCatSphereGenerator`, the goal carries
    -- the topology of the lifted metric sphere, so it is transported along the local step by
    -- `congrArg`.
    refine (congrArg (Λ ∙ · = ⊤)
      (singularHomologyToLocalHomology_reducedSingularHomologyTopCatSphereIso_inv N d x g)).mpr ?_
    have h := isIso_diskBoundaryFundamentalClass_compl_singleton N d x
    exact (@asIso _ _ _ _ _ h).toLinearEquiv.span_singleton_apply_eq_top_iff.2 hg

end TauCeti

end
