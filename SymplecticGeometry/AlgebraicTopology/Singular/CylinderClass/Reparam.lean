/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import TauCeti.Topology.Homotopy.TimeReparam
import SymplecticGeometry.Topology.Homotopy.AddCircle
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Homotopy.Homotopic.Translation

/-!
# Classes of reparametrized and reversed cylinders

Identities for the class `ContinuousMap.Homotopy.cylinderHomologyClass` of two cylinders
between loops, which come up whenever two cylinders from one loop are glued along it into a
cylinder from the other loop to itself:

* `ContinuousMap.Homotopy.cylinderHomologyClass_reparamTime_left`: reparametrizing the homotopy
  parameter of a cylinder by a continuous self-map of the unit interval fixing `0` and `1`
  (Tau Ceti's `ContinuousMap.Homotopy.reparamTime`) does not change its class against any other
  cylinder. The reparametrized cylinder is homotopic to the original one relative to its ends
  (Tau Ceti's `ContinuousMap.Homotopy.Homotopic.of_reparam`).
* `ContinuousMap.Homotopy.cylinderHomologyClass_symm_trans_refl`: for cylinders `w w'` from `x`
  to `y`, the class of `w.symm.trans w'`, a cylinder from `y` to itself, against the constant
  cylinder at `y` is the class of `w'` against `w`. This is
  `ContinuousMap.Homotopy.cylinderHomologyClass_trans_symm_refl` for the reversed cylinders.
* `ContinuousMap.Homotopy.cylinderHomologyClass_compContinuousMap`: precomposing the loop
  coordinate of two cylinders with a circle map `g` homotopic to the identity
  (Mathlib's `ContinuousMap.Homotopy.compContinuousMap`) does not change their class. By
  `ContinuousMap.Homotopy.cylinderHomologyClass_eq_singularHomologyMap` the class is the
  push-forward of the parameter torus along the torus glued from the two cylinders, built here
  with `ContinuousMap.liftAddCircle`. The torus glued from the precomposed cylinders is that torus
  precomposed with `id × g`, which is homotopic to the identity of the torus, so homotopy
  invariance (Tau Ceti's `ContinuousMap.singularHomologyMap_eq_of_homotopic`) gives the claim.
* `ContinuousMap.Homotopy.cylinderHomologyClass_compContinuousMap_addRight`: in particular,
  rotating the loop parameter of two cylinders by `θ : AddCircle 1` does not change their class.
  A rotation is homotopic to the identity by Tau Ceti's `Joined.homotopic_id_addRight`, as in
  the proof of Tau Ceti's `AddCircle.singularHomologyMap_addRight`.
-/

public section

open unitInterval

namespace ContinuousMap.Homotopy

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)}

/-- **A time reparametrization does not change the class of a cylinder**: for cylinders `w w'`
from `x` to `y` and a continuous map `r : I → I` with `r 0 = 0` and `r 1 = 1`, the class of the
reparametrized cylinder `w.reparamTime r` against `w'` is the class of `w` against `w'`. -/
@[simp]
theorem cylinderHomologyClass_reparamTime_left (w w' : Homotopy x y) {r : I → I}
    (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1) :
    (w.reparamTime r hr hr₀ hr₁).cylinderHomologyClass w' = w.cylinderHomologyClass w' := by
  rw [← cylinderHomologyClass_add_cylinderHomologyClass _ w,
    cylinderHomologyClass_eq_zero_of_homotopic
      (Homotopic.of_reparam r hr hr₀ hr₁ fun s t ↦ reparamTime_apply _ _ _ _ (s, t)).symm,
    zero_add]

/-- **The class of a cylinder glued at its start**: for cylinders `w w'` from `x` to `y`, the
class of `w` reversed followed by `w'`, a cylinder from `y` to itself, against the constant
cylinder at `y` is the class of `w'` against `w`. -/
theorem cylinderHomologyClass_symm_trans_refl (w w' : Homotopy x y) :
    (w.symm.trans w').cylinderHomologyClass (refl y) = w'.cylinderHomologyClass w := by
  simpa using (cylinderHomologyClass_trans_symm_refl w.symm w'.symm).trans
    (cylinderHomologyClass_symm_symm w w')

/-- **Precomposing the loop coordinate with a circle map homotopic to the identity does not
change the class of two cylinders**: for cylinders `w w'` from `x` to `y` and a continuous map
`g` of `AddCircle 1` homotopic to the identity, the cylinders `(s, t) ↦ w (s, g t)` and
`(s, t) ↦ w' (s, g t)` from `x ∘ g` to `y ∘ g` have the class of `w` and `w'`. -/
theorem cylinderHomologyClass_compContinuousMap {g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))}
    (hg : (ContinuousMap.id _).Homotopic g) (w w' : Homotopy x y) :
    (w.compContinuousMap g).cylinderHomologyClass (w'.compContinuousMap g) =
      w.cylinderHomologyClass w' := by
  -- The torus `f` glued from `w` and `w'`, with the homotopy parameter first.
  have hu (t : AddCircle (1 : ℝ)) :
      (w.trans w'.symm).toContinuousMap (0, t) = (w.trans w'.symm).toContinuousMap (1, t) := by
    simp
  set f := (w.trans w'.symm).toContinuousMap.liftAddCircle 1 hu
  have hf (s : I) (t : AddCircle (1 : ℝ)) :
      f (AddCircle.ofUnitInterval 1 s, t) = w.trans w'.symm (s, t) :=
    ContinuousMap.liftAddCircle_apply_ofUnitInterval _ hu s t
  -- The torus glued from the precomposed cylinders is `f ∘ (id × g)`, and `id × g` is homotopic
  -- to the identity of the torus.
  have hg' : (ContinuousMap.id _).Homotopic ((ContinuousMap.id (AddCircle (1 : ℝ))).prodMap g) := by
    convert (ContinuousMap.Homotopic.refl (ContinuousMap.id (AddCircle (1 : ℝ)))).prodMap hg
      using 1
    ext <;> simp
  rw [cylinderHomologyClass_eq_singularHomologyMap w w' f hf,
    cylinderHomologyClass_eq_singularHomologyMap _ _
      (f.comp ((ContinuousMap.id _).prodMap g)) fun s t ↦ by simpa [trans_apply] using hf s (g t),
    ContinuousMap.singularHomologyFunctor_map_hom_apply,
    ContinuousMap.singularHomologyFunctor_map_hom_apply, ContinuousMap.singularHomologyMap_comp,
    ← ContinuousMap.singularHomologyMap_eq_of_homotopic _ _ hg',
    ContinuousMap.singularHomologyMap_id]

/-- **Rotating the loop parameter does not change the class of two cylinders**: for cylinders
`w w'` from `x` to `y` and `θ : AddCircle 1`, the rotated cylinders `(s, t) ↦ w (s, t + θ)` and
`(s, t) ↦ w' (s, t + θ)`, from `t ↦ x (t + θ)` to `t ↦ y (t + θ)`, have the class of `w` and
`w'`. -/
@[simp]
theorem cylinderHomologyClass_compContinuousMap_addRight (w w' : Homotopy x y)
    (θ : AddCircle (1 : ℝ)) :
    (w.compContinuousMap (ContinuousMap.addRight θ)).cylinderHomologyClass
        (w'.compContinuousMap (ContinuousMap.addRight θ)) =
      w.cylinderHomologyClass w' :=
  cylinderHomologyClass_compContinuousMap (PathConnectedSpace.joined 0 θ).homotopic_id_addRight w w'

end ContinuousMap.Homotopy

end
