/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EnergyOn
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import Mathlib.Topology.Instances.AddCircle.Real
import SymplecticGeometry.Data.Fintype.Pigeonhole
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereType
import TauCeti.Topology.Sequences.Basic

/-!
# The sphere components on the levels of a chain, along a subsequence

Let `x ν` be stable Floer trajectories on a compact manifold with a closed `ω`, and let a chain
of `L` levels be given along them: for each level `l`, a cylinder `c ν l` of `x ν` and a shift
`τ ν l` along it. Suppose that no energy is lost between the levels: for every `ε > 0` there are
`R` and `ν₀` such that for `ν ≥ ν₀` the energy of `x ν` over the points of its cylinders at
distance more than `R` in `s` from every level on the same cylinder, sphere components attached
there included (`SymplecticGeometry.Floer.Trajectory.energyOn`), is less than `ε`.

Then the sphere components lie near the levels. A sphere component attached far from every level
would carry the energy quantum `ħ` of
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_le_energyOn` into that region, so for
`ε = ħ` every sphere component of `x ν`, `ν ≥ ν₀`, is attached to the cylinder of some level at
distance at most `R` from its shift. Given finitely many sphere components `f ν a` of each
`x ν`, such as the equivalences of
`SymplecticGeometry.Floer.Trajectory.exists_strictMono_forall_parent_eq_optionMap`, a subsequence
fixes the level `i a` of each of them (`Finite.exists_strictMono_forall_eq`), and a further one
makes the coordinates of their attachment points converge, the coordinate `s` minus the shift of
the level in the compact `[-R, R]` and the coordinate `t` in the compact circle, by the diagonal
extraction `Set.Countable.exists_strictMono_forall_tendsto` applied to all the components at once.

The result is stated for every sphere component, not only for those attached to a cylinder
directly: the others share the cylinder and the point of attachment of the component below
which they lie (`SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_of_isAncestor`).

Combined with the fixed combinatorial type of
`SymplecticGeometry.Floer.Trajectory.exists_strictMono_forall_parent_eq_optionMap`, this gives,
along one subsequence of trajectories of bounded energy, a fixed forest `Fin k` of sphere
components with its parent map, identified with the sphere components of each trajectory, each
component sitting on the cylinder of a fixed level with converging attachment coordinates.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_attachedIndex_eq_tendsto_cylinderCoord`:
  along a subsequence, each sphere component is attached to the cylinder of a fixed level of the
  chain, and the coordinates of its attachment point, relative to the shift of that level,
  converge.
* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_parent_eq_optionMap_attachedIndex_eq`:
  along one subsequence of trajectories of bounded energy, the sphere components have a fixed
  combinatorial type, and each of them lies on a fixed level of the chain, with converging
  attachment coordinates.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, for the convergence of the attachment points of the components of stable maps in
  Gromov compactness.
-/

public section

open Filter Set Topology TauCeti

namespace SymplecticGeometry.Floer

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **The sphere components on the levels of a chain, along a subsequence.** Let `ω` be a closed
two-form on a compact boundaryless Hausdorff manifold, `x ν` stable trajectories of type
`(σ, γx, γy, β)`, and `L` levels along them, the level `l` on the cylinder `c ν l` of `x ν` with
the shift `τ ν l`. Suppose that no energy is lost between the levels: for every `ε > 0` there
are `R` and `ν₀` such that for `ν ≥ ν₀` the energy `energyOn` of `x ν` over the values of `s`
on each cylinder that are at distance more than `R` from the shifts of all levels on that
cylinder is less than `ε`. Let `f ν a`, for `a` in a finite type `ι`, be components of the domain
of `x ν` that are not cylinders.

Then there are a strictly monotone `ψ : ℕ → ℕ` and, for each `a`, a level `i a`, a real `s₀ a`
and a point `t₀ a` of the circle such that for every `ν` the component `f (ψ ν) a` is attached
to the cylinder `c (ψ ν) (i a)`, and the coordinates `(s, t)` of its attachment point satisfy
`s - τ (ψ ν) (i a) → s₀ a` and `t → t₀ a`. -/
theorem exists_strictMono_attachedIndex_eq_tendsto_cylinderCoord [I.Boundaryless]
    [CompactSpace M] [T2Space M] (hω : ω.IsClosed) (x : ℕ → Trajectory σ γx γy β)
    (hx : ∀ ν, (x ν).IsStable) {L : ℕ} (c : ∀ ν, Fin L → Fin ((x ν).domain.length + 1))
    (τ : ℕ → Fin L → ℝ)
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
      (x ν).energyOn (fun j ↦ {s | ∀ l, c ν l = j → R < |s - τ ν l|}) < ε)
    {ι : Type*} [Finite ι] (f : ∀ ν, ι → {v // v ∉ range (x ν).domain.cylinders}) :
    ∃ (ψ : ℕ → ℕ) (i : ι → Fin L) (s₀ : ι → ℝ) (t₀ : ι → AddCircle (1 : ℝ)), StrictMono ψ ∧
      ∀ a, (∀ ν, (x (ψ ν)).domain.attachedIndex (f (ψ ν) a) = c (ψ ν) (i a)) ∧
        Tendsto (fun ν ↦ (OnePoint.cylinderCoord
          ((x (ψ ν)).domain.attachmentPoint (f (ψ ν) a))).1 - τ (ψ ν) (i a)) atTop (𝓝 (s₀ a)) ∧
        Tendsto (fun ν ↦ (OnePoint.cylinderCoord
          ((x (ψ ν)).domain.attachmentPoint (f (ψ ν) a))).2) atTop (𝓝 (t₀ a)) := by
  obtain ⟨ħ, hħ, hq⟩ := exists_pos_forall_le_energyOn hω σ
  obtain ⟨R, ν₀, hR⟩ := hlost ħ hħ
  -- For `ν ≥ ν₀`, every sphere component is attached near a level on its cylinder.
  have hnear (ν : ℕ) (hν : ν₀ ≤ ν) (a : ι) : ∃ l, c ν l = (x ν).domain.attachedIndex (f ν a) ∧
      |(OnePoint.cylinderCoord ((x ν).domain.attachmentPoint (f ν a))).1 - τ ν l| ≤ R := by
    by_contra! h
    exact (hR ν hν).not_ge (hq (x ν) (hx ν) _ (f ν a).property fun l hl ↦ h l hl)
  choose lev hlev using fun ν ↦ hnear (ν + ν₀) le_add_self
  obtain ⟨i, φ₁, hφ₁, hi⟩ := Finite.exists_strictMono_forall_eq lev
  -- The coordinates of the attachment points, relative to the shifts, lie in a compact set.
  let u (ν : ℕ) (a : ι) : ℝ × AddCircle (1 : ℝ) :=
    ((OnePoint.cylinderCoord ((x (φ₁ ν + ν₀)).domain.attachmentPoint (f (φ₁ ν + ν₀) a))).1 -
        τ (φ₁ ν + ν₀) (i a),
      (OnePoint.cylinderCoord ((x (φ₁ ν + ν₀)).domain.attachmentPoint (f (φ₁ ν + ν₀) a))).2)
  have hu (ν : ℕ) (a : ι) (_ : a ∈ univ) :
      u ν a ∈ Icc (-R) R ×ˢ (univ : Set (AddCircle (1 : ℝ))) :=
    ⟨abs_le.1 (by simpa only [u, hi ν] using (hlev (φ₁ ν) a).2), mem_univ _⟩
  obtain ⟨φ₂, hφ₂, hw⟩ := Set.countable_univ.exists_strictMono_forall_tendsto
    (isCompact_Icc.prod isCompact_univ) hu
  choose w _ hw using fun a ↦ hw a (mem_univ a)
  refine ⟨fun ν ↦ φ₁ (φ₂ ν) + ν₀, i, fun a ↦ (w a).1, fun a ↦ (w a).2,
    fun _ _ h ↦ Nat.add_lt_add_right (hφ₁ (hφ₂ h)) ν₀, fun a ↦ ⟨fun ν ↦ ?_, ?_, ?_⟩⟩
  · rw [← hi (φ₂ ν)]
    exact (hlev _ a).1.symm
  · exact (hw a).fst_nhds
  · exact (hw a).snd_nhds

/-- **A fixed combinatorial type of the sphere components on the levels of a chain, along a
subsequence.** Let `ω` be a closed two-form on a compact boundaryless Hausdorff manifold, `x ν`
stable trajectories of type `(σ, γx, γy, β)` of energy at most `E₀`, and `L` levels along them,
the level `l` on the cylinder `c ν l` of `x ν` with the shift `τ ν l`, such that no energy is lost
between the levels, as in `exists_strictMono_attachedIndex_eq_tendsto_cylinderCoord`.

Then there are a strictly monotone `φ : ℕ → ℕ`, a number `k`, a map `p : Fin k → Option (Fin k)`
and, for every `ν`, an equivalence `e ν` between `Fin k` and the components of the domain of
`x (φ ν)` that are not cylinders, such that `e ν` carries `p` to the parent map of that domain
(`TrajectoryDomain.parent`, where `none` means attached to a cylinder directly). Moreover, each
`a : Fin k` has a level `i a`, a real `s₀ a` and a point `t₀ a` of the circle such that for every
`ν` the component `e ν a` is attached to the cylinder `c (φ ν) (i a)`, and the coordinates
`(s, t)` of its attachment point satisfy `s - τ (φ ν) (i a) → s₀ a` and `t → t₀ a`. -/
theorem exists_strictMono_parent_eq_optionMap_attachedIndex_eq [I.Boundaryless]
    [CompactSpace M] [T2Space M] (hω : ω.IsClosed) {E₀ : ℝ} (x : ℕ → Trajectory σ γx γy β)
    (hx : ∀ ν, (x ν).IsStable) (hE : ∀ ν, (x ν).energy ≤ E₀) {L : ℕ}
    (c : ∀ ν, Fin L → Fin ((x ν).domain.length + 1)) (τ : ℕ → Fin L → ℝ)
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
      (x ν).energyOn (fun j ↦ {s | ∀ l, c ν l = j → R < |s - τ ν l|}) < ε) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (p : Fin k → Option (Fin k))
      (e : ∀ ν, Fin k ≃ {v // v ∉ range (x (φ ν)).domain.cylinders})
      (i : Fin k → Fin L) (s₀ : Fin k → ℝ) (t₀ : Fin k → AddCircle (1 : ℝ)), StrictMono φ ∧
      (∀ ν a, (x (φ ν)).domain.parent (e ν a) = (p a).map (e ν)) ∧
      ∀ a, (∀ ν, (x (φ ν)).domain.attachedIndex (e ν a) = c (φ ν) (i a)) ∧
        Tendsto (fun ν ↦ (OnePoint.cylinderCoord
          ((x (φ ν)).domain.attachmentPoint (e ν a))).1 - τ (φ ν) (i a)) atTop (𝓝 (s₀ a)) ∧
        Tendsto (fun ν ↦ (OnePoint.cylinderCoord
          ((x (φ ν)).domain.attachmentPoint (e ν a))).2) atTop (𝓝 (t₀ a)) := by
  obtain ⟨φ, k, p, e, hφ, he⟩ := exists_strictMono_forall_parent_eq_optionMap hω x hx hE
  have hlost' (ε : ℝ) (hε : 0 < ε) : ∃ R ν₀, ∀ ν ≥ ν₀,
      (x (φ ν)).energyOn (fun j ↦ {s | ∀ l, c (φ ν) l = j → R < |s - τ (φ ν) l|}) < ε := by
    obtain ⟨R, ν₀, hR⟩ := hlost ε hε
    exact ⟨R, ν₀, fun ν hν ↦ hR _ (hν.trans (hφ.id_le ν))⟩
  obtain ⟨ψ, i, s₀, t₀, hψ, h⟩ := exists_strictMono_attachedIndex_eq_tendsto_cylinderCoord hω
    (x ∘ φ) (fun ν ↦ hx (φ ν)) (fun ν ↦ c (φ ν)) (fun ν ↦ τ (φ ν)) hlost' fun ν ↦ e ν
  exact ⟨φ ∘ ψ, k, p, fun ν ↦ e (ψ ν), i, s₀, t₀, hφ.comp hψ, fun ν ↦ he (ψ ν), h⟩

end Trajectory

end SymplecticGeometry.Floer

end
