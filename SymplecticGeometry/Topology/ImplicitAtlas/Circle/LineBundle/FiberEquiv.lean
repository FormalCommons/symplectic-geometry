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

The class `[v, c]` also depends continuously on the pair `(v, c)`:
`SymplecticGeometry.circleBorel.lineBundleMk P` is the map $(v, c) \mapsto [v, c]$ from
$E(Y) \times \mathbb{C}$ to the total space of $L_Y$, continuous by Tau Ceti's
`TauCeti.AssociatedBundle.continuous_totalSpaceMk_mk`, since the total space of the fibres of
$E(Y) \to B(Y)$ carries the topology of $E(Y)$ (`TauCeti.MapFiber.totalSpaceHomeomorph`). At
`c = 1` it is `sphereBundleHomeomorph P`
(`SymplecticGeometry.circleBorel.coe_sphereBundleHomeomorph_eq_lineBundleMk`); it commutes with
the maps of line bundles `lineBundleMap`
(`SymplecticGeometry.circleBorel.lineBundleMap_lineBundleMk`); moving `v` by `g : Circle` is
moving `c` by `g` (`SymplecticGeometry.circleBorel.lineBundleMk_smul`); and its value is the
zero vector exactly when `c = 0` (`SymplecticGeometry.circleBorel.lineBundleMk_zero`,
`SymplecticGeometry.circleBorel.lineBundleMk_snd_eq_zero_iff`).

## Main definitions

* `SymplecticGeometry.circleBorel.fiberEquiv`: the complex linear isomorphism $c \mapsto [v, c]$
  from `ULift ℂ` to the fibre of `lineBundle P` over $\pi(v)$.
* `SymplecticGeometry.circleBorel.lineBundleMk`: the continuous map `(v, c) ↦ [v, c]` from
  $E(Y) \times \mathbb{C}$ to the total space of `lineBundle P`.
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

/-! ### The class map `(v, c) ↦ [v, c]` -/

variable (P) in
/-- **The class map of the Borel line bundle**: the continuous map $E(Y) \times \mathbb{C} \to L_Y$
sending a point `v` of the Borel total space of `P` and a vector `c` of the model fibre `ULift ℂ`
to the class `[v, c]`, the point `fiberEquiv P v c` of the fibre over the orbit of `v`. -/
def lineBundleMk : C(totalSpace P × ULift.{u} ℂ, TotalSpace (ULift.{u} ℂ) (lineBundle P)) where
  toFun x := ⟨Quotient.mk _ x.1, fiberEquiv P x.1 x.2⟩
  continuous_toFun :=
    -- `(v, c) ↦ (⟨[v], v⟩, c)`, through the inverse of `MapFiber.totalSpaceHomeomorph`, followed
    -- by the class map of the associated bundle.
    ((AssociatedBundle.continuous_totalSpaceMk_mk Circle (fiber P) (ULift.{u} ℂ)).comp
      (((MapFiber.totalSpaceHomeomorph Circle _).symm.continuous.comp continuous_fst).prodMk
        continuous_snd)).congr fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, MapFiber.totalSpaceHomeomorph_symm_apply,
        fiberEquiv_apply]

/-- The class map sends `(v, c)` to `fiberEquiv P v c` over the orbit of `v`. -/
theorem lineBundleMk_apply (x : totalSpace P × ULift.{u} ℂ) :
    lineBundleMk P x = ⟨Quotient.mk _ x.1, fiberEquiv P x.1 x.2⟩ :=
  (rfl)

/-- The class `[v, c]` lies over the orbit of `v`. -/
@[simp]
theorem proj_lineBundleMk (x : totalSpace P × ULift.{u} ℂ) :
    (lineBundleMk P x).proj = Quotient.mk _ x.1 :=
  (rfl)

/-- The class `[v, 0]` is the zero vector over the orbit of `v`. -/
@[simp]
theorem lineBundleMk_zero (v : totalSpace P) :
    lineBundleMk P (v, 0) = zeroSection (ULift.{u} ℂ) (lineBundle P) (Quotient.mk _ v) := by
  rw [lineBundleMk_apply, map_zero, zeroSection]

/-- The class `[v, c]` is the zero vector of its fibre exactly when `c = 0`. -/
@[simp]
theorem lineBundleMk_snd_eq_zero_iff (x : totalSpace P × ULift.{u} ℂ) :
    (lineBundleMk P x).snd = 0 ↔ x.2 = 0 :=
  map_eq_zero_iff _ (fiberEquiv P x.1).injective

/-- The class map is linear in the vector: `[v, t • c]` is `t` times `[v, c]` in the fibre over
the orbit of `v`, for a real number `t`. -/
theorem lineBundleMk_real_smul (t : ℝ) (x : totalSpace P × ULift.{u} ℂ) :
    lineBundleMk P (x.1, t • x.2) =
      TotalSpace.mk' (ULift.{u} ℂ) (lineBundleMk P x).proj (t • (lineBundleMk P x).snd) := by
  rw [lineBundleMk_apply, lineBundleMk_apply]
  exact congrArg _ ((fiberEquiv P x.1).map_smul_of_tower t x.2)

/-- **Naturality of the class map.** The map of Borel line bundles induced by `f : P ⟶ Q` sends
`[v, c]` to `[f(v), c]`. -/
@[simp]
theorem lineBundleMap_lineBundleMk {Q : CirclePair.{u}} (f : P ⟶ Q)
    (x : totalSpace P × ULift.{u} ℂ) :
    lineBundleMap f (lineBundleMk P x) = lineBundleMk Q (totalSpaceMap f x.1, x.2) := by
  rw [lineBundleMk_apply, lineBundleMk_apply, fiberEquiv_apply, fiberEquiv_apply]
  refine (lineBundleMap_mk f (b := Quotient.mk _ x.1) _ _).trans ?_
  exact AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq
    ((OrbitFiber.coe_map _ _ _ _).trans (congrFun (coe_totalSpaceMulActionHom f) x.1)) _

/-- **The class map and the circle action.** Moving the point `v` of $E(Y)$ by `g : Circle` is
moving the vector by `g`: $[g \cdot v, c] = [v, g \cdot c]$. -/
theorem lineBundleMk_smul (g : Circle) (v : totalSpace P) (c : ULift.{u} ℂ) :
    lineBundleMk P (g • v, c) = lineBundleMk P (v, g • c) := by
  rw [lineBundleMk_apply, lineBundleMk_apply, fiberEquiv_apply, fiberEquiv_apply,
    ← AssociatedBundle.mk_smul]
  exact AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq (by rw [OrbitFiber.coe_op_smul]) _

/-- **The circle bundle in the fibre through `v`.** For `u : Circle`, the point
`sphereBundleHomeomorph P (u • v)`, the class `[u • v, 1]`, is the class `[v, u]` over the orbit
of `v`. -/
theorem coe_sphereBundleHomeomorph_smul (v : totalSpace P) (u : Circle) :
    (sphereBundleHomeomorph P (u • v) : TotalSpace (ULift.{u} ℂ) (lineBundle P)) =
      lineBundleMk P (v, ULift.up (u : ℂ)) := by
  rw [coe_sphereBundleHomeomorph_apply, lineBundleMk_apply, fiberEquiv_apply]
  have h : (ULift.up (u : ℂ) : ULift.{u} ℂ) = u • (1 : ULift.{u} ℂ) := by
    refine ULift.ext ?_
    simp [Circle.smul_def]
  rw [h, ← AssociatedBundle.mk_smul]
  exact AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq (by rw [OrbitFiber.coe_op_smul]) _

/-- The homeomorphism `sphereBundleHomeomorph` of $E(Y)$ with the unit circle bundle is the class
map at `c = 1`: it sends `v` to `[v, 1]`. -/
theorem coe_sphereBundleHomeomorph_eq_lineBundleMk (v : totalSpace P) :
    (sphereBundleHomeomorph P v : TotalSpace (ULift.{u} ℂ) (lineBundle P)) =
      lineBundleMk P (v, 1) := by
  have h : (1 : ULift.{u} ℂ) = ULift.up ((1 : Circle) : ℂ) := ULift.ext (by simp)
  rw [h, ← coe_sphereBundleHomeomorph_smul, one_smul]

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
      lineBundleMk P (v, c) := by
  simp [fiberEquivThomPairMap_def, lineBundleMk_apply, -fiberEquiv_apply]

/-- The map of pairs `fiberEquivThomPairMap P v` sends `0` to the zero section over the orbit of
`v`. -/
theorem fiberEquivThomPairMap_fst_apply_zero (v : totalSpace P) :
    TopPair.Hom.fst (fiberEquivThomPairMap P v) (0 : ULift.{u} ℂ) =
      zeroSection (ULift.{u} ℂ) (lineBundle P) (Quotient.mk _ v) := by
  rw [fiberEquivThomPairMap_fst_apply, lineBundleMk_zero]

/-- On the unit circle, the map of pairs `fiberEquivThomPairMap P v` is the orbit of `v` in the
unit circle bundle: it sends `u : Circle` to `sphereBundleHomeomorph P (u • v)`. -/
theorem fiberEquivThomPairMap_fst_apply_circle (v : totalSpace P) (u : Circle) :
    TopPair.Hom.fst (fiberEquivThomPairMap P v) (ULift.up (u : ℂ)) =
      (sphereBundleHomeomorph P (u • v) : TotalSpace (ULift.{u} ℂ) (lineBundle P)) := by
  rw [fiberEquivThomPairMap_fst_apply, coe_sphereBundleHomeomorph_smul]

end circleBorel

end SymplecticGeometry

end
