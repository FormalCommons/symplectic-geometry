/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Group.Action.Opposite
public import TauCeti.Topology.FiberBundle.MapFiber
public import TauCeti.Topology.FiberBundle.Principal.Basic
public import SymplecticGeometry.Topology.FiberBundle.Pullback

/-!
# The fibres of the orbit projection of a commutative group action

For an action of a commutative group `G` on a type `X`, the fibres of the orbit projection
`X → X ⧸ G` form the family `SymplecticGeometry.OrbitFiber G X`, as Tau Ceti's
`TauCeti.MapFiber` of `Quotient.mk (orbitRel G X)`. Since `G` is commutative, its action on `X`
is also a right action, `MulAction.toMulOpposite` (from
`SymplecticGeometry.Algebra.Group.Action.Opposite`), and the orbit projection preserves it
(`MulAction.quotientMk_toMulOpposite_smul`), so it restricts to each fibre. This file makes that
restricted action an instance, so that a principal bundle structure on the orbit projection,
such as the one of `SymplecticGeometry.principalBundle_milnorOrbitAtlas`, is stated with the
right action found by instance search.

Tau Ceti's `TauCeti.orbitRelFiber` is the analogous family for a group that need not be
commutative; it lives on a type copy of `X`, with the right action `x · g = g⁻¹ • x`, and so is
not the family of fibres of `Quotient.mk (orbitRel G X)` itself.

An equivariant map `φ : X →[G] Y` sends the orbit fibre over `b` into the orbit fibre over the
image of `b` under the induced map of orbit spaces (Tau Ceti's
`MulActionHom.orbitRelQuotientMap`), compatibly with the right actions:
`SymplecticGeometry.OrbitFiber.map` is a map of the families of fibres over the map of orbit
spaces.

## Main definitions and results

* `SymplecticGeometry.OrbitFiber`: the fibres of the orbit projection `X → X ⧸ G`, with the right
  action of `G` as an instance.
* `SymplecticGeometry.OrbitFiber.coe_smul`, `SymplecticGeometry.OrbitFiber.coe_op_smul`: on
  points of `X`, `g : Gᵐᵒᵖ` acts as `unop g` acts on `X`.
* `SymplecticGeometry.OrbitFiber.map`: the map of orbit fibres induced by an equivariant map,
  which commutes with the right actions (`SymplecticGeometry.OrbitFiber.map_op_smul`) and is
  continuous on total spaces when `φ` is (`SymplecticGeometry.OrbitFiber.continuous_map`).
* `SymplecticGeometry.OrbitFiber.isCancelSMul`: if the orbit fibres form a principal `G`-bundle
  (`TauCeti.PrincipalBundle`), the action of `G` on `X` is free, by Tau Ceti's
  `TauCeti.PrincipalBundle.smul_eq_smul_iff`.
* `SymplecticGeometry.OrbitFiber.principalBundle_iff`: the orbit fibres form a principal
  `G`-bundle for an atlas exactly when its charts turn the action of `G` into multiplication on
  the fibre coordinate; `SymplecticGeometry.OrbitFiber.trivialization_apply_smul` is the forward
  direction.
* `Bundle.Trivialization.symm_apply_eq_smul_of_apply_smul`: the inverse of a chart that turns the
  action into multiplication on the fibre coordinate sends `(b, g)` to `g • s`, where `s` is the
  point over `b` with coordinate `1`; its proof adapts Tau Ceti's
  `Bundle.Trivialization.symm_apply_eq_smul`, from an equivariant trivialization of a principal
  bundle to a chart of the orbit projection itself.
* `SymplecticGeometry.HasPrincipalOrbitBundle`: the orbit projection `X → X ⧸ G` is a principal
  `G`-bundle, for some atlas of it; the action is then free
  (`SymplecticGeometry.HasPrincipalOrbitBundle.isCancelSMul`).

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

open Bundle MulAction MulOpposite TauCeti

namespace SymplecticGeometry

variable {G X : Type*} [CommGroup G] [MulAction G X]

variable (G X) in
/-- The fibres of the orbit projection `X → X ⧸ G` of an action of a commutative group `G`: the
fibre over an orbit is the orbit itself, as a subtype of `X`. It carries, as an instance, the
right action of `G` by `op g • x = g • x`. -/
abbrev OrbitFiber : Quotient (orbitRel G X) → Type _ :=
  MapFiber (Quotient.mk (orbitRel G X))

/-- The right action of a commutative group `G` on the fibres of the orbit projection
`X → X ⧸ G`, by `op g • x = g • x`. -/
instance (b : Quotient (orbitRel G X)) : MulAction Gᵐᵒᵖ (OrbitFiber G X b) :=
  letI := toMulOpposite G X
  MapFiber.mulAction quotientMk_toMulOpposite_smul b

/-- On the fibres of the orbit projection, `g : Gᵐᵒᵖ` acts as `unop g` acts on `X`. -/
@[simp high] theorem OrbitFiber.coe_smul {b : Quotient (orbitRel G X)} (g : Gᵐᵒᵖ)
    (x : OrbitFiber G X b) : ((g • x : OrbitFiber G X b) : X) = g.unop • (x : X) := by
  simp [toMulOpposite_smul_def]

/-- On the fibres of the orbit projection, `G` acts on the right as it acts on `X`. -/
theorem OrbitFiber.coe_op_smul {b : Quotient (orbitRel G X)} (g : G) (x : OrbitFiber G X b) :
    ((op g • x : OrbitFiber G X b) : X) = g • (x : X) := by
  simp only [OrbitFiber.coe_smul, unop_op]

namespace OrbitFiber

variable {Y : Type*} [MulAction G Y] {ψ : Quotient (orbitRel G X) → Quotient (orbitRel G Y)}

/-- The map of orbit fibres induced by an equivariant map `φ : X →[G] Y` over a map `ψ` of orbit
spaces that sends the orbit of each `x` to the orbit of `φ x`: it sends a point `x` of the
orbit `b` to `φ x`, a point of the orbit `ψ b`. Such a `ψ` is Tau Ceti's
`MulActionHom.orbitRelQuotientMap φ` (`MulActionHom.orbitRelQuotientMap_mk`); the map is stated
for any `ψ` with this property, so that it lies over a map of orbit spaces that is defined
otherwise and equals that one only propositionally. -/
def map (φ : X →[G] Y) (hψ : ∀ x, ψ (Quotient.mk _ x) = Quotient.mk _ (φ x))
    (b : Quotient (orbitRel G X)) (x : OrbitFiber G X b) : OrbitFiber G Y (ψ b) :=
  ⟨φ x, by
    obtain ⟨x, rfl⟩ := x
    exact (hψ x).symm⟩

/-- The map of orbit fibres induced by `φ` is `φ` on points of `X`. -/
@[simp]
theorem coe_map (φ : X →[G] Y) (hψ : ∀ x, ψ (Quotient.mk _ x) = Quotient.mk _ (φ x))
    (b : Quotient (orbitRel G X)) (x : OrbitFiber G X b) : (map φ hψ b x : Y) = φ x :=
  (rfl)

/-- The map of orbit fibres induced by an equivariant map commutes with the right actions. -/
theorem map_op_smul (φ : X →[G] Y) (hψ : ∀ x, ψ (Quotient.mk _ x) = Quotient.mk _ (φ x))
    (b : Quotient (orbitRel G X)) (x : OrbitFiber G X b) (g : G) :
    map φ hψ b (op g • x) = op g • map φ hψ b x :=
  Subtype.ext (by rw [coe_map, coe_op_smul, coe_op_smul, coe_map, map_smul])

/-- The map of orbit fibres induced by a continuous equivariant map is continuous on total
spaces. -/
theorem continuous_map [TopologicalSpace X] [TopologicalSpace Y] (φ : X →[G] Y)
    (hψ : ∀ x, ψ (Quotient.mk _ x) = Quotient.mk _ (φ x)) (hφ : Continuous φ) :
    Continuous fun x : TotalSpace G (OrbitFiber G X) ↦
      TotalSpace.mk' G (ψ x.proj) (map φ hψ x.proj x.snd) :=
  continuous_induced_rng.2 (hφ.comp continuous_induced_dom)

/-- If the fibres of the orbit projection `X → X ⧸ G` form a principal `G`-bundle, for some atlas
of local trivializations of the orbit projection, then the action of `G` on `X` is free. -/
theorem isCancelSMul [TopologicalSpace G] [TopologicalSpace X]
    (A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)))
    (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X)) : IsCancelSMul G X where
  left_cancel' a b c h := by simpa using h
  right_cancel' a b x h := by
    let := A.fiberBundle
    exact (PrincipalBundle.smul_eq_smul_iff (P := OrbitFiber G X)
      (p := (⟨x, rfl⟩ : OrbitFiber G X (Quotient.mk _ x)))).1
      (Subtype.ext (by simpa only [coe_op_smul] using h))

section Principal

variable [TopologicalSpace G] [TopologicalSpace X]

/-- The charts of an atlas of the orbit projection `X → X ⧸ G` for which the orbit fibres form a
principal `G`-bundle turn the action of `G` on `X` into multiplication on the fibre
coordinate. -/
theorem trivialization_apply_smul (A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)))
    (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X))
    {t : Trivialization G (Quotient.mk (orbitRel G X))} (ht : t ∈ A.charts) {x : X}
    (hx : Quotient.mk _ x ∈ t.baseSet) (g : G) : (t (g • x)).2 = (t x).2 * g := by
  let := A.fiberBundle
  have : MemTrivializationAtlas t.toMapFiber := ⟨(A.mem_trivializationAtlas_iff _).2 ⟨t, ht, rfl⟩⟩
  have h := t.toMapFiber.snd_apply_smul (by rwa [t.toMapFiber_baseSet])
    (⟨x, rfl⟩ : OrbitFiber G X (Quotient.mk _ x)) g
  simpa only [Trivialization.toMapFiber_apply, MapFiber.totalSpaceHomeomorph_apply,
    coe_op_smul] using h

/-- **The inverse of an equivariant chart of an orbit projection.** If a chart `t` of the orbit
projection `X → X ⧸ G` turns the action into multiplication on the fibre coordinate, its inverse
sends `(b, g)`, for `b` in its base set, to `g • s`, where `s` is the point over `b` with
coordinate `1`. This is Tau Ceti's `Bundle.Trivialization.symm_apply_eq_smul`, for an equivariant
trivialization of a principal bundle, stated for a chart of the orbit projection itself. -/
theorem _root_.Bundle.Trivialization.symm_apply_eq_smul_of_apply_smul
    {t : Trivialization G (Quotient.mk (orbitRel G X))}
    (ht : ∀ x, Quotient.mk _ x ∈ t.baseSet → ∀ g : G, (t (g • x)).2 = (t x).2 * g)
    {b : Quotient (orbitRel G X)} (hb : b ∈ t.baseSet) (g : G) :
    t.toOpenPartialHomeomorph.symm (b, g) = g • t.toOpenPartialHomeomorph.symm (b, 1) := by
  set s := t.toOpenPartialHomeomorph.symm (b, 1)
  have hsb : Quotient.mk _ s = b := t.proj_symm_apply' hb
  have hs : Quotient.mk _ s ∈ t.baseSet := by rwa [hsb]
  have hgs : g • s ∈ t.source := by
    rwa [t.mem_source, orbitRel.Quotient.quotient_smul_eq]
  refine ((t.toOpenPartialHomeomorph.eq_symm_apply hgs (t.mem_target.2 hb)).2 ?_).symm
  refine Prod.ext ?_ ?_
  · rw [t.coe_coe, t.coe_fst hgs, orbitRel.Quotient.quotient_smul_eq, hsb]
  · rw [t.coe_coe, ht s hs, t.apply_symm_apply' hb, one_mul]

/-- The orbit fibres of `X` form a principal `G`-bundle for an atlas `A` of the orbit projection
`X → X ⧸ G` if and only if every chart of `A` turns the action of `G` on `X` into multiplication
on the fibre coordinate. The converse direction is Tau Ceti's
`TauCeti.MapFiber.Atlas.principalBundle`, for the right action `MulAction.toMulOpposite`. -/
theorem principalBundle_iff (A : MapFiber.Atlas G (Quotient.mk (orbitRel G X))) :
    (letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X)) ↔
      ∀ t ∈ A.charts, ∀ x, Quotient.mk _ x ∈ t.baseSet → ∀ g : G,
        (t (g • x)).2 = (t x).2 * g := by
  refine ⟨fun hA t ht x hx g ↦ trivialization_apply_smul A hA ht hx g, fun h ↦ ?_⟩
  let := toMulOpposite G X
  exact A.principalBundle quotientMk_toMulOpposite_smul fun t ht x hx g ↦ by
    rw [toMulOpposite_op_smul]
    exact h t ht x hx g

end Principal

end OrbitFiber

section HasPrincipalOrbitBundle

variable [TopologicalSpace G] [TopologicalSpace X]

variable (G X) in
/-- The orbit projection `X → X ⧸ G` of an action of a commutative group `G` with a topology is a
principal `G`-bundle: there is an atlas `A` of local trivializations of the orbit projection for
which the orbit fibres `OrbitFiber G X`, with `G` acting on the right as it acts on `X`, form a
`TauCeti.PrincipalBundle`. -/
def HasPrincipalOrbitBundle : Prop :=
  ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)),
    letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X)

/-- Unfolding `HasPrincipalOrbitBundle G X`: some atlas of the orbit projection makes the orbit
fibres a principal `G`-bundle. -/
theorem hasPrincipalOrbitBundle_def : HasPrincipalOrbitBundle G X ↔
    ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X) :=
  Iff.rfl

/-- The orbit projection is a principal `G`-bundle as soon as the orbit fibres form a principal
`G`-bundle for one atlas `A`. -/
theorem HasPrincipalOrbitBundle.intro (A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)))
    (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X)) :
    HasPrincipalOrbitBundle G X :=
  hasPrincipalOrbitBundle_def.2 ⟨A, hA⟩

/-- If the orbit projection `X → X ⧸ G` is a principal `G`-bundle, the action of `G` on `X` is
free. -/
theorem HasPrincipalOrbitBundle.isCancelSMul (h : HasPrincipalOrbitBundle G X) :
    IsCancelSMul G X :=
  let ⟨A, hA⟩ := hasPrincipalOrbitBundle_def.1 h
  OrbitFiber.isCancelSMul A hA

end HasPrincipalOrbitBundle

end SymplecticGeometry

end
