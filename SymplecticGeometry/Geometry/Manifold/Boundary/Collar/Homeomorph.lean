/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global

/-!
# Collars carried by homeomorphisms

A homeomorphism `e : X ≃ₜ X'` carries a collar `c : D × [0, 1) → X` of a subset `D` of `X`, in
the sense of Tau Ceti's `TauCeti.IsCollar`, to a collar of the image `e '' D`: the map that sends
`(e m, t)` to `e (c (m, t))`. Tau Ceti's `TauCeti.IsCollared.of_homeomorph` says that such a
collar exists; this file names it, so that statements about the collar of `e '' D` can be
computed from those about `c`.

## Main definitions

* `TauCeti.IsCollar.homeomorphCollar`: the map `e '' D × [0, 1) → X'` that sends `(e m, t)` to
  `e (c (m, t))`.

## Main results

* `TauCeti.IsCollar.homeomorphCollar_image_apply`: it sends `(e m, t)` to `e (c (m, t))`.
* `TauCeti.IsCollar.isCollar_homeomorphCollar`: it is a collar of `e '' D` when `c` is a collar
  of `D`. The proof follows that of Tau Ceti's `TauCeti.IsCollared.of_homeomorph`, for the
  explicit collar in place of its existence.
-/

public section

open Set

namespace TauCeti.IsCollar

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] (e : X ≃ₜ X')
  {D : Set X} (c : D × Ico (0 : ℝ) 1 → X)

/-- The map `c : D × [0, 1) → X` carried by a homeomorphism `e : X ≃ₜ X'` to a map
`e '' D × [0, 1) → X'`, sending `(e m, t)` to `e (c (m, t))`. It is a collar of `e '' D` when `c`
is a collar of `D` (`TauCeti.IsCollar.isCollar_homeomorphCollar`). -/
def homeomorphCollar : ↥(e '' D) × Ico (0 : ℝ) 1 → X' :=
  e ∘ c ∘ Prod.map (e.image D).symm id

lemma homeomorphCollar_def : homeomorphCollar e c = e ∘ c ∘ Prod.map (e.image D).symm id :=
  (rfl)

/-- The collar carried by `e` sends `(e m, t)` to `e (c (m, t))`. -/
@[simp]
lemma homeomorphCollar_image_apply (m : D) (t : Ico (0 : ℝ) 1) :
    homeomorphCollar e c (e.image D m, t) = e (c (m, t)) := by
  rw [homeomorphCollar_def, Function.comp_apply, Function.comp_apply, Prod.map_apply,
    Homeomorph.symm_apply_apply, id]

/-- A collar `c` of `D` carried by a homeomorphism `e` is a collar of `e '' D`. -/
theorem isCollar_homeomorphCollar (hc : IsCollar (Subtype.val : D → X) c) :
    IsCollar (Subtype.val : ↥(e '' D) → X') (homeomorphCollar e c) := by
  have h := (hc.comp_homeomorph (e.image D).symm).isOpenEmbedding_comp e.isOpenEmbedding
  -- `e` sends the point of `D` corresponding to `y ∈ e '' D` back to `y`.
  have hval : (e ∘ Subtype.val ∘ (e.image D).symm : ↥(e '' D) → X') = Subtype.val :=
    funext fun y ↦ congrArg Subtype.val ((e.image D).apply_symm_apply y)
  rw [hval] at h
  exact h

end TauCeti.IsCollar

end
