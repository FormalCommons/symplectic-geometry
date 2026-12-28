/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Subtype

/-!
# A point of a subtype with a default value

`Subtype.mkD a d` is the point `⟨a, h⟩` of the subtype `{x // p x}` when `h : p a`, and the
default point `d` otherwise; its name and lemmas follow Mathlib's `ContinuousMap.mkD`. It turns a
map `f : α → β` whose values lie in a subtype of `β` where it matters into the map
`fun y ↦ Subtype.mkD (f y) d` into the subtype. Its continuity at a point is
`ContinuousAt.subtype_mkD`, in `SymplecticGeometry.Topology.Constructions.Subtype`.

## Main definitions

* `Subtype.mkD`: the point of a subtype given by a point of the ambient type where it lies in the
  subtype, and a default point elsewhere.

## Main results

* `Subtype.mkD_of_pos`, `Subtype.mkD_of_neg`: `Subtype.mkD a d` is `⟨a, h⟩` where `h : p a`,
  and `d` where `p a` fails.
* `Subtype.coe_mkD_of_pos`: where `p a` holds, `Subtype.mkD a d` read in the ambient type is `a`.
-/

public section

namespace Subtype

variable {α : Type*} {p : α → Prop}

open Classical in
/-- The point `⟨a, h⟩` of the subtype `{x // p x}` when `h : p a`, and the default point `d`
otherwise. -/
noncomputable def mkD (a : α) (d : Subtype p) : Subtype p :=
  if h : p a then ⟨a, h⟩ else d

open Classical in
/-- The definition of `Subtype.mkD`. -/
theorem mkD_def (a : α) (d : Subtype p) : mkD a d = if h : p a then ⟨a, h⟩ else d :=
  (rfl)

/-- Where `p a` holds, `Subtype.mkD a d` is the point `⟨a, h⟩`. -/
theorem mkD_of_pos {a : α} (h : p a) (d : Subtype p) : mkD a d = ⟨a, h⟩ := by
  simp [mkD_def, h]

/-- Where `p a` fails, `Subtype.mkD a d` is the default point `d`. -/
theorem mkD_of_neg {a : α} (h : ¬p a) (d : Subtype p) : mkD a d = d := by
  simp [mkD_def, h]

/-- Where `p a` holds, `Subtype.mkD a d`, read in the ambient type, is `a`. -/
theorem coe_mkD_of_pos {a : α} (h : p a) (d : Subtype p) : (mkD a d : α) = a := by
  rw [mkD_of_pos h]

/-- `Subtype.mkD` sends a point of the subtype, read in the ambient type, back to itself. -/
@[simp]
theorem mkD_eq_self (x d : Subtype p) : mkD (x : α) d = x :=
  mkD_of_pos x.property d

end Subtype

end
