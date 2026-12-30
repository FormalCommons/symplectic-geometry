/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Basic
public import TauCeti.Topology.VectorBundle.EulerClass
import SymplecticGeometry.Topology.FiberBundle.Associated.MapFiber
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv

/-!
# The fibre of the Borel line bundle through a point of $E(Y)$

For a circle pair `P` and a point `v` of $E(Y)$, the point `v` is a frame of the principal
`Circle`-bundle $E(Y) \to B(Y)$ over its orbit $\pi(v)$. Tau Ceti's
`TauCeti.AssociatedBundle.mkContinuousLinearEquiv` then identifies the model fibre `ULift ℂ`
with the fibre of the Borel line bundle `SymplecticGeometry.circleBorel.lineBundle P` over
$\pi(v)$, by $c \mapsto [v, c]$: this is `SymplecticGeometry.circleBorel.fiberEquiv P v`, a
complex linear homeomorphism. Its base point is the class of `v` in the orbit space, the point
`quotientMap P v` (`SymplecticGeometry.circleBorel.quotientMap_apply`).

The isomorphism of pairs that it induces (Tau Ceti's `ContinuousLinearEquiv.complZeroPairIso`),
followed by Tau Ceti's inclusion `TauCeti.fiberThomPairMap` of the fibre pair into the Thom pair,
is the map of pairs `SymplecticGeometry.circleBorel.fiberEquivThomPairMap P v` from
$(\mathbb{C}, \mathbb{C} \setminus 0)$ to the Thom pair $(L_Y, L_Y \setminus 0)$. It sends `0`
to the zero section over $\pi(v)$
(`SymplecticGeometry.circleBorel.fiberEquivThomPairMap_fst_apply_zero`), and a unit complex
number `u` to the point `sphereBundleHomeomorph P (u • v)` of the unit circle bundle
(`SymplecticGeometry.circleBorel.fiberEquivThomPairMap_fst_apply_circle`), since
$[u \cdot v, 1] = [v, u]$ (`SymplecticGeometry.circleBorel.coe_sphereBundleHomeomorph_smul`).

## Main definitions

* `SymplecticGeometry.circleBorel.fiberEquiv`: the complex linear isomorphism $c \mapsto [v, c]$
  from `ULift ℂ` to the fibre of `lineBundle P` over $\pi(v)$.
* `SymplecticGeometry.circleBorel.fiberEquivThomPairMap`: the same map, as a map of pairs from
  $(\mathbb{C}, \mathbb{C} \setminus 0)$ into the Thom pair of `lineBundle P`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §5 (the maps `F → P ×_G F` given by points of `P`).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Thom pair of a vector bundle and its fibres).
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory TauCeti

namespace SymplecticGeometry

namespace circleBorel

variable {P : CirclePair.{u}}

variable (P) in
/-- **The fibre map through `v`**: for a point `v` of $E(Y)$, the complex linear homeomorphism
$c \mapsto [v, c]$ from `ULift ℂ` to the fibre of the Borel line bundle over the orbit of `v`,
Tau Ceti's `AssociatedBundle.mkContinuousLinearEquiv` at the frame `v` of the fibre of
$E(Y) \to B(Y)$ over that orbit. -/
def fiberEquiv (v : totalSpace P) :
    ULift.{u} ℂ ≃L[ℂ] lineBundle P (Quotient.mk _ v) :=
  AssociatedBundle.mkContinuousLinearEquiv ℂ Circle (⟨v, rfl⟩ : fiber P (Quotient.mk _ v))

variable (P) in
/-- The fibre map through `v` is Tau Ceti's identification of the model fibre with a fibre of an
associated bundle at the frame `v`. -/
theorem fiberEquiv_def (v : totalSpace P) :
    fiberEquiv P v =
      AssociatedBundle.mkContinuousLinearEquiv ℂ Circle (P := fiber P)
        (⟨v, rfl⟩ : fiber P (Quotient.mk _ v)) :=
  (rfl)

/-- The fibre map through `v` sends `c` to the class `[v, c]`. -/
@[simp]
theorem fiberEquiv_apply (v : totalSpace P) (c : ULift.{u} ℂ) :
    fiberEquiv P v c =
      AssociatedBundle.mk Circle (P := fiber P) (⟨v, rfl⟩ : fiber P (Quotient.mk _ v)) c := by
  rw [fiberEquiv_def, AssociatedBundle.mkContinuousLinearEquiv_apply]

/-- The inverse of the fibre map through `v` sends the class `[v, c]` back to `c`. -/
@[simp]
theorem fiberEquiv_symm_mk (v : totalSpace P) (c : ULift.{u} ℂ) :
    (fiberEquiv P v).symm
        (AssociatedBundle.mk Circle (P := fiber P) (⟨v, rfl⟩ : fiber P (Quotient.mk _ v)) c) =
      c := by
  rw [← fiberEquiv_apply]
  exact (fiberEquiv P v).symm_apply_apply c

/-- **The circle bundle in the fibre through `v`.** For `u : Circle`, the point
`sphereBundleHomeomorph P (u • v)`, the class `[u • v, 1]`, is the class `[v, u]` over the orbit
of `v`. -/
theorem coe_sphereBundleHomeomorph_smul (v : totalSpace P) (u : Circle) :
    (sphereBundleHomeomorph P (u • v) : TotalSpace (ULift.{u} ℂ) (lineBundle P)) =
      ⟨Quotient.mk _ v, fiberEquiv P v (ULift.up (u : ℂ))⟩ := by
  rw [coe_sphereBundleHomeomorph_apply, fiberEquiv_apply]
  have h : (ULift.up (u : ℂ) : ULift.{u} ℂ) = u • (1 : ULift.{u} ℂ) := by
    refine ULift.ext ?_
    simp [Circle.smul_def]
  rw [h, ← AssociatedBundle.mk_smul]
  exact AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq (by rw [OrbitFiber.coe_op_smul]) _

variable (P) in
/-- **The fibre map through `v` as a map of pairs**: $c \mapsto [v, c]$ from
$(\mathbb{C}, \mathbb{C} \setminus 0)$ (`ULift ℂ` and the complement of `0`) to the Thom pair
$(L_Y, L_Y \setminus 0)$ of the Borel line bundle: the isomorphism of pairs that `fiberEquiv P v`
induces (Tau Ceti's `ContinuousLinearEquiv.complZeroPairIso`), followed by Tau Ceti's fibre
inclusion `fiberThomPairMap` over the orbit of `v`. -/
def fiberEquivThomPairMap (v : totalSpace P) :
    TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)) ⟶
      thomPair (ULift.{u} ℂ) (lineBundle P) :=
  (fiberEquiv P v).complZeroPairIso.hom ≫
    fiberThomPairMap (ULift.{u} ℂ) (lineBundle P) (Quotient.mk _ v)

variable (P) in
/-- The map of pairs `fiberEquivThomPairMap P v` is the isomorphism of pairs induced by
`fiberEquiv P v`, followed by the inclusion of the fibre pair into the Thom pair. -/
theorem fiberEquivThomPairMap_def (v : totalSpace P) :
    fiberEquivThomPairMap P v =
      (fiberEquiv P v).complZeroPairIso.hom ≫
        fiberThomPairMap (ULift.{u} ℂ) (lineBundle P) (Quotient.mk _ v) :=
  (rfl)

/-- The map of pairs `fiberEquivThomPairMap P v` sends `c` to `[v, c]` over the orbit of `v`. -/
@[simp]
theorem fiberEquivThomPairMap_fst_apply (v : totalSpace P) (c : ULift.{u} ℂ) :
    TopPair.Hom.fst (fiberEquivThomPairMap P v) c =
      (⟨Quotient.mk _ v, fiberEquiv P v c⟩ : TotalSpace (ULift.{u} ℂ) (lineBundle P)) := by
  simp [fiberEquivThomPairMap_def, -fiberEquiv_apply]

/-- The map of pairs `fiberEquivThomPairMap P v` sends `0` to the zero section over the orbit of
`v`. -/
theorem fiberEquivThomPairMap_fst_apply_zero (v : totalSpace P) :
    TopPair.Hom.fst (fiberEquivThomPairMap P v) (0 : ULift.{u} ℂ) =
      zeroSection (ULift.{u} ℂ) (lineBundle P) (Quotient.mk _ v) := by
  rw [fiberEquivThomPairMap_fst_apply, map_zero, zeroSection]

/-- On the unit circle, the map of pairs `fiberEquivThomPairMap P v` is the orbit of `v` in the
unit circle bundle: it sends `u : Circle` to `sphereBundleHomeomorph P (u • v)`. -/
theorem fiberEquivThomPairMap_fst_apply_circle (v : totalSpace P) (u : Circle) :
    TopPair.Hom.fst (fiberEquivThomPairMap P v) (ULift.up (u : ℂ)) =
      (sphereBundleHomeomorph P (u • v) : TotalSpace (ULift.{u} ℂ) (lineBundle P)) := by
  rw [fiberEquivThomPairMap_fst_apply, coe_sphereBundleHomeomorph_smul]

end circleBorel

end SymplecticGeometry

end
