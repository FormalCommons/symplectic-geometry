/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import Mathlib.Tactic.Abel

/-!
# Torsors induced along a homomorphism

Let `P` be a torsor under an additive group `A`, and `φ : A →+ G` a homomorphism to a commutative
additive group `G`. The induced torsor `InducedAddTorsor φ P` is the space of pairs `(p, g)`
modulo the action `a +ᵥ (p, g) = (a +ᵥ p, g - φ a)` of `A`; the group `G` acts on it by
`h +ᵥ ⟦(p, g)⟧ = ⟦(p, g + h)⟧`, and it is a torsor under `G`. It is the extension of the
structure group of `P` along `φ`, written as an orbit space of `A`. Maps out of it are descended
from pairs through Tau Ceti's `TauCeti.AddAction.orbitRelQuotientLift`, and the action of `G`
is induced from translation on pairs through `AddActionHom.orbitRelQuotientMap`.

## Main definitions

* `SymplecticGeometry.InducedAddTorsor φ P`: the torsor induced from `P` along `φ`.
* `SymplecticGeometry.InducedAddTorsor.mk φ p g`: the class of the pair `(p, g)`.
* `SymplecticGeometry.InducedAddTorsor.lift`: the map out of the induced torsor given by a map
  of `P` that is equivariant along a homomorphism out of `G`.

## Main results

* `SymplecticGeometry.InducedAddTorsor.mk_vadd_left`: gluing `a` to the first component is
  adding `φ a` to the second.
* `SymplecticGeometry.InducedAddTorsor.vadd_mk`: the action of `G` on representatives.
* `SymplecticGeometry.InducedAddTorsor.instAddTorsor`: the induced torsor is a torsor under `G`.
-/

public section

namespace SymplecticGeometry

variable {A G : Type*} [AddGroup A] [AddCommGroup G]

namespace InducedAddTorsor

/-- The pairs `(p, g)` from which the torsor induced along `φ` is built, with the action
`a +ᵥ (p, g) = (a +ᵥ p, g - φ a)` of `A`. -/
@[ext]
structure Pair (_φ : A →+ G) (P : Type*) where
  /-- The point of `P`. -/
  fst : P
  /-- The element of `G`. -/
  snd : G

variable (φ : A →+ G) {P : Type*}

namespace Pair

variable [VAdd A P]

instance : VAdd A (Pair φ P) where
  vadd a x := ⟨a +ᵥ x.fst, x.snd - φ a⟩

theorem vadd_def (a : A) (x : Pair φ P) : a +ᵥ x = ⟨a +ᵥ x.fst, x.snd - φ a⟩ :=
  (rfl)

@[simp]
theorem fst_vadd (a : A) (x : Pair φ P) : (a +ᵥ x).fst = a +ᵥ x.fst :=
  (rfl)

@[simp]
theorem snd_vadd (a : A) (x : Pair φ P) : (a +ᵥ x).snd = x.snd - φ a :=
  (rfl)

end Pair

instance [AddAction A P] : AddAction A (Pair φ P) where
  zero_vadd x := Pair.ext (by rw [Pair.fst_vadd, zero_vadd]) (by rw [Pair.snd_vadd, map_zero,
    sub_zero])
  add_vadd a b x := Pair.ext (by rw [Pair.fst_vadd, Pair.fst_vadd, Pair.fst_vadd, add_vadd]) (by
    rw [Pair.snd_vadd, Pair.snd_vadd, Pair.snd_vadd, map_add]; abel)

end InducedAddTorsor

/-- The **torsor induced along `φ`** from an `A`-set `P`: the pairs `(p, g)` of `P × G` modulo
`(a +ᵥ p, g - φ a) ∼ (p, g)`. When `P` is a torsor under `A`, it is a torsor under `G`
(`SymplecticGeometry.InducedAddTorsor.instAddTorsor`). -/
@[expose] def InducedAddTorsor (φ : A →+ G) (P : Type*) [AddAction A P] : Type _ :=
  AddAction.orbitRel.Quotient A (InducedAddTorsor.Pair φ P)

namespace InducedAddTorsor

variable (φ : A →+ G) {P : Type*} [AddAction A P]

/-- The class of the pair `(p, g)` in the induced torsor. -/
def mk (p : P) (g : G) : InducedAddTorsor φ P :=
  Quotient.mk'' (⟨p, g⟩ : Pair φ P)

theorem mk_def (p : P) (g : G) :
    mk φ p g = (Quotient.mk'' (⟨p, g⟩ : Pair φ P) : AddAction.orbitRel.Quotient A (Pair φ P)) :=
  (rfl)

variable {φ} in
@[elab_as_elim]
theorem induction_on {motive : InducedAddTorsor φ P → Prop} (q : InducedAddTorsor φ P)
    (h : ∀ p g, motive (mk φ p g)) : motive q :=
  Quotient.inductionOn q fun x ↦ h x.fst x.snd

/-- Gluing `a` to the first component of a pair is adding `φ a` to the second. -/
theorem mk_vadd_left (a : A) (p : P) (g : G) : mk φ (a +ᵥ p) g = mk φ p (g + φ a) :=
  Quotient.sound' ⟨a, Pair.ext rfl (add_sub_cancel_right g (φ a))⟩

/-- Two pairs have the same class exactly when one is the other glued with an element of `A`. -/
theorem mk_eq_mk_iff {p p' : P} {g g' : G} :
    mk φ p g = mk φ p' g' ↔ ∃ a : A, a +ᵥ p' = p ∧ g' - φ a = g :=
  eq_comm.trans <| TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_vadd_eq.trans <| by
    simp [Pair.vadd_def, Pair.ext_iff]

instance : VAdd G (InducedAddTorsor φ P) where
  vadd h := AddActionHom.orbitRelQuotientMap
    (⟨fun x : Pair φ P ↦ ⟨x.fst, x.snd + h⟩, fun a x ↦ by
      ext <;> simp [sub_add_eq_add_sub]⟩ : Pair φ P →ₑ[(id : A → A)] Pair φ P)

/-- The action of `G` on the induced torsor adds to the second component. -/
@[simp]
theorem vadd_mk (h : G) (p : P) (g : G) : h +ᵥ mk φ p g = mk φ p (g + h) :=
  AddActionHom.orbitRelQuotientMap_mk _ _

instance : AddAction G (InducedAddTorsor φ P) where
  zero_vadd q := by
    induction q using induction_on with | h p g => rw [vadd_mk, add_zero]
  add_vadd h h' q := by
    induction q using induction_on with | h p g => simp only [vadd_mk]; congr 1; abel

/-- Gluing `a` to the first component of a pair translates its class by `φ a`. -/
theorem mk_vadd (a : A) (p : P) (g : G) : mk φ (a +ᵥ p) g = φ a +ᵥ mk φ p g := by
  rw [mk_vadd_left, vadd_mk]

/-- Every class is a translate of the class of `(p, 0)`. -/
theorem vadd_mk_zero (p : P) (g : G) : g +ᵥ mk φ p 0 = mk φ p g := by
  rw [vadd_mk, zero_add]

section Lift

variable {G' Q : Type*} [AddGroup G'] [AddAction G' Q]

/-- The **map out of the induced torsor** given by a map `f : P → Q` that moves the action of `A`
to that of `G'` along `ψ ∘ φ`: it sends the class of `(p, g)` to `ψ g +ᵥ f p`. -/
def lift (ψ : G →+ G') (f : P → Q) (hf : ∀ a p, f (a +ᵥ p) = ψ (φ a) +ᵥ f p) :
    InducedAddTorsor φ P → Q :=
  TauCeti.AddAction.orbitRelQuotientLift (fun x : Pair φ P ↦ ψ x.snd +ᵥ f x.fst) fun a x ↦ by
    rw [Pair.fst_vadd, Pair.snd_vadd, hf, vadd_vadd, map_sub, sub_add_cancel]

variable (ψ : G →+ G') (f : P → Q) (hf : ∀ a p, f (a +ᵥ p) = ψ (φ a) +ᵥ f p)

@[simp]
theorem lift_mk (p : P) (g : G) : lift φ ψ f hf (mk φ p g) = ψ g +ᵥ f p :=
  TauCeti.AddAction.orbitRelQuotientLift_mk _

/-- The map out of the induced torsor moves the action of `G` to that of `G'` along `ψ`. -/
theorem lift_vadd (h : G) (q : InducedAddTorsor φ P) :
    lift φ ψ f hf (h +ᵥ q) = ψ h +ᵥ lift φ ψ f hf q := by
  induction q using induction_on with
  | h p g => rw [vadd_mk, add_comm g h, lift_mk, lift_mk, map_add, vadd_vadd]

end Lift

section Torsor

variable {P : Type*} [AddTorsor A P]

instance : VSub G (InducedAddTorsor φ P) where
  vsub q q' := TauCeti.AddAction.orbitRelQuotientLift
    (fun x : Pair φ P ↦ TauCeti.AddAction.orbitRelQuotientLift
      (fun y : Pair φ P ↦ φ (x.fst -ᵥ y.fst) + x.snd - y.snd)
      (fun b y ↦ by
        simp only [Pair.fst_vadd, Pair.snd_vadd, vsub_vadd_eq_vsub_sub, map_sub]; abel) q')
    (fun a x ↦ by
      induction q' using Quotient.inductionOn with | h y =>
      simp only [TauCeti.AddAction.orbitRelQuotientLift_mk, Pair.fst_vadd, Pair.snd_vadd,
        vadd_vsub_assoc, map_add]
      abel) q

/-- The difference of two classes is computed on representatives. -/
@[simp]
theorem mk_vsub_mk (p p' : P) (g g' : G) : mk φ p g -ᵥ mk φ p' g' = φ (p -ᵥ p') + g - g' :=
  (TauCeti.AddAction.orbitRelQuotientLift_mk _).trans (TauCeti.AddAction.orbitRelQuotientLift_mk _)

/-- **The torsor induced along `φ` from an `A`-torsor is a `G`-torsor.** -/
instance instAddTorsor : AddTorsor G (InducedAddTorsor φ P) where
  nonempty := ⟨mk φ (Classical.arbitrary P) 0⟩
  vsub_vadd' q q' := by
    induction q using induction_on with | h p g =>
    induction q' using induction_on with | h p' g' =>
    rw [mk_vsub_mk, vadd_mk, ← vsub_vadd p p', mk_vadd_left, vsub_vadd]
    congr 1; abel
  vadd_vsub' h q := by
    induction q using induction_on with | h p g => simp

end Torsor

end InducedAddTorsor

end SymplecticGeometry

end
