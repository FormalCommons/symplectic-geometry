/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
import SymplecticGeometry.Topology.Maps.Closed
import TauCeti.Topology.Constructions.FiniteGluing

/-!
# The punctures of the domain of a Floer trajectory

The punctures of a trajectory domain `SymplecticGeometry.Floer.TrajectoryDomain` are the points of
its glued curve that the punctured domain `C°` leaves out: the mark `x⁻`, the nodes between
consecutive cylinders and the mark `x⁺`. They are indexed by `Fin (length + 2)`, as the capped
orbits at the ends of the cylinders of a Floer trajectory are: the puncture `0` is the point `0`
of the first cylinder, and the puncture `i + 1` is the point `∞` of the cylinder `i`, which is
also the point `0` of the cylinder `i + 1` when there is one.

Near a puncture, the glued curve consists of the ends of the cylinders that meet there: the end
`s → -∞` of the cylinder that starts at the puncture and the end `s → +∞` of the cylinder that
ends there, in the coordinates `z = e^{2π(s + i t)}`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.puncture`: the punctures, indexed by
  `Fin (length + 2)`.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.puncture_castSucc` and
  `SymplecticGeometry.Floer.TrajectoryDomain.puncture_succ`: the cylinder `i` runs from the
  puncture `i` at its point `0` to the puncture `i + 1` at its point `∞`.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_eq_puncture_iff`: the points of the normalization
  that represent a puncture.
* `SymplecticGeometry.Floer.TrajectoryDomain.puncture_injective`: the punctures are distinct.
* `SymplecticGeometry.Floer.TrajectoryDomain.compl_coe_punctured`: the punctured domain is the
  complement of the punctures.
* `SymplecticGeometry.Floer.TrajectoryDomain.tendsto_cylinderPoint_atBot` and
  `SymplecticGeometry.Floer.TrajectoryDomain.tendsto_cylinderPoint_atTop`: the ends of the
  cylinder `i` converge to the punctures `i` and `i + 1`.
* `SymplecticGeometry.Floer.TrajectoryDomain.nhdsNE_puncture`: the punctured neighbourhoods of a
  puncture are those of the ends of the cylinders that meet there. Its proof uses that the quotient
  map onto the glued curve is closed (Tau Ceti's `Setoid.isClosedMap_quotient_mk`), through
  `IsClosedMap.nhdsNE_le_iSup`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The punctures -/

/-- **The punctures of a trajectory domain**, indexed as the ends of the cylinders are: the
puncture `0` is the class of the point `0` of the first cylinder, the mark `x⁻`, and the puncture
`i + 1` is the class of the point `∞` of the cylinder `i`, the node with the point `0` of the
cylinder `i + 1` for `i < length` and the mark `x⁺` for `i = length` (`puncture_castSucc`). -/
def puncture (j : Fin (D.length + 2)) : GluedCurve D.data :=
  Fin.cases (Quotient.mk _ ⟨D.cylinders 0, ((0 : ℂ) : OnePoint ℂ)⟩)
    (fun i ↦ Quotient.mk _ ⟨D.cylinders i, ∞⟩) j

/-- The puncture `0` is the class of the point `0` of the first cylinder. -/
@[simp]
theorem puncture_zero :
    D.puncture 0 = Quotient.mk _ ⟨D.cylinders 0, ((0 : ℂ) : OnePoint ℂ)⟩ :=
  (rfl)

/-- The puncture `i + 1` is the class of the point `∞` of the cylinder `i`. -/
@[simp]
theorem puncture_succ (i : Fin (D.length + 1)) :
    D.puncture i.succ = Quotient.mk _ ⟨D.cylinders i, ∞⟩ :=
  (rfl)

/-- **The puncture `i` is the class of the point `0` of the cylinder `i`.** -/
@[simp]
theorem puncture_castSucc (i : Fin (D.length + 1)) :
    D.puncture i.castSucc = Quotient.mk _ ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ := by
  induction i using Fin.cases with
  | zero => rw [Fin.castSucc_zero, puncture_zero]
  | succ k =>
    rw [← Fin.succ_castSucc, puncture_succ]
    exact (D.mk_eq_mk_cylinders_infty_iff.2 (.inr ⟨k, rfl, rfl⟩)).symm

/-- The first puncture is the mark `x⁻`. -/
theorem puncture_zero_eq_mk_marking_point :
    D.puncture 0 = Quotient.mk (gluedRelSetoid D.data) (D.marking.point 0) := by
  rw [puncture_zero, marking_point_zero]

/-- The last puncture is the mark `x⁺`. -/
theorem puncture_last_eq_mk_marking_point :
    D.puncture (Fin.last _) = Quotient.mk (gluedRelSetoid D.data) (D.marking.point 1) := by
  rw [← Fin.succ_last, puncture_succ, marking_point_one]

/-- **The representatives of a puncture.** A point of the normalization represents the puncture
`j` exactly when it is the point `0` of the cylinder `i` with `i = j`, or the point `∞` of the
cylinder `i` with `i + 1 = j`. -/
theorem mk_eq_puncture_iff {x : Σ _ : D.V, OnePoint ℂ} {j : Fin (D.length + 2)} :
    Quotient.mk (gluedRelSetoid D.data) x = D.puncture j ↔
      (∃ i : Fin (D.length + 1), i.castSucc = j ∧ x = ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩) ∨
        ∃ i : Fin (D.length + 1), i.succ = j ∧ x = ⟨D.cylinders i, ∞⟩ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction j using Fin.cases with
    | zero =>
      obtain hx | ⟨k, hk, -⟩ := D.mk_eq_mk_cylinders_zero_iff.1 h
      exacts [.inl ⟨0, Fin.castSucc_zero, hx⟩, (Fin.succ_ne_zero k hk).elim]
    | succ i =>
      obtain hx | ⟨k, hk, hx⟩ := D.mk_eq_mk_cylinders_infty_iff.1 h
      · exact .inr ⟨i, rfl, hx⟩
      · refine .inl ⟨k.succ, ?_, hx⟩
        rw [Fin.ext_iff] at hk ⊢
        simp only [Fin.val_castSucc, Fin.val_succ] at hk ⊢
        omega
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    exacts [(D.puncture_castSucc i).symm, (D.puncture_succ i).symm]

/-- **The punctures are distinct.** -/
theorem puncture_injective : Function.Injective D.puncture := by
  intro a b h
  induction b using Fin.cases with
  | zero =>
    obtain ⟨i, hi, hx⟩ | ⟨i, -, hx⟩ :=
      D.mk_eq_puncture_iff.1 ((puncture_zero D).symm.trans h.symm)
    · rw [← hi, ← D.cylinders_injective (Sigma.mk.inj hx).1, Fin.castSucc_zero]
    · exact (OnePoint.infty_ne_coe (0 : ℂ) (eq_of_heq (Sigma.mk.inj hx).2).symm).elim
  | succ i =>
    obtain ⟨k, -, hx⟩ | ⟨k, hk, hx⟩ :=
      D.mk_eq_puncture_iff.1 ((puncture_succ D i).symm.trans h.symm)
    · exact (OnePoint.infty_ne_coe (0 : ℂ) (eq_of_heq (Sigma.mk.inj hx).2)).elim
    · rw [← hk, D.cylinders_injective (Sigma.mk.inj hx).1]

/-- Distinct indices give distinct punctures. -/
@[simp]
theorem puncture_inj {j j' : Fin (D.length + 2)} : D.puncture j = D.puncture j' ↔ j = j' :=
  D.puncture_injective.eq_iff

/-- **The punctured domain is the complement of the punctures.** -/
theorem compl_coe_punctured :
    (D.punctured : Set (GluedCurve D.data))ᶜ = range D.puncture := by
  rw [coe_punctured, compl_compl]
  ext x
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨i.castSucc, D.puncture_castSucc i⟩, ⟨i.succ, D.puncture_succ i⟩]
  · rintro ⟨j, rfl⟩
    induction j using Fin.cases with
    | zero => exact .inl ⟨0, rfl⟩
    | succ i => exact .inr ⟨i, rfl⟩

/-- A point lies in the punctured domain exactly when it is no puncture. -/
theorem mem_punctured_iff_forall_ne {x : GluedCurve D.data} :
    x ∈ D.punctured ↔ ∀ j, D.puncture j ≠ x := by
  rw [← SetLike.mem_coe, ← notMem_compl_iff, compl_coe_punctured]
  simp

/-- A puncture does not lie in the punctured domain. -/
@[simp]
theorem puncture_notMem_punctured (j : Fin (D.length + 2)) : D.puncture j ∉ D.punctured :=
  fun h ↦ D.mem_punctured_iff_forall_ne.1 h j rfl

/-! ### The punctured neighbourhoods of the punctures -/

/-- The point with coordinates `(s, t)` of the cylinder `i`, as a point of the glued curve, is the
image of `e^{2π(s + i t)}` under the inclusion of the cylinder. -/
theorem coe_cylinderPoint_eq_comp (i : Fin (D.length + 1)) :
    (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) =
      (Quotient.mk (gluedRelSetoid D.data) ∘ Sigma.mk (D.cylinders i)) ∘
        fun p : ℝ × ℝ ↦ ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ) :=
  funext fun p ↦ D.coe_cylinderPoint i p

/-- A step of `map_cylinderPoint_atBot` and `map_cylinderPoint_atTop`: on a component, the
punctured neighbourhoods of a point in the normalization are those in the component. -/
private theorem map_nhdsNE_sigmaMk (v : D.V) (z : OnePoint ℂ) :
    map (Quotient.mk (gluedRelSetoid D.data) ∘ Sigma.mk v) (𝓝[≠] z) =
      map (Quotient.mk (gluedRelSetoid D.data)) (𝓝[≠] (⟨v, z⟩ : Σ _ : D.V, OnePoint ℂ)) := by
  have h : Sigma.mk v ⁻¹' {(⟨v, z⟩ : Σ _ : D.V, OnePoint ℂ)}ᶜ = {z}ᶜ := by ext; simp
  rw [← map_map, ← h, Topology.IsOpenEmbedding.sigmaMk.map_nhdsWithin_preimage_eq]

/-- The end `s → -∞` of the cylinder `i`, in the glued curve, is the image of the punctured
neighbourhoods of the point `0` of the cylinder in the normalization. -/
theorem map_cylinderPoint_atBot (i : Fin (D.length + 1)) :
    map (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) (atBot ×ˢ ⊤) =
      map (Quotient.mk (gluedRelSetoid D.data))
        (𝓝[≠] (⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ : Σ _ : D.V, OnePoint ℂ)) := by
  rw [coe_cylinderPoint_eq_comp, ← map_map, OnePoint.map_cylinderExp_atBot_prod_top,
    map_nhdsNE_sigmaMk]

/-- The end `s → +∞` of the cylinder `i`, in the glued curve, is the image of the punctured
neighbourhoods of the point `∞` of the cylinder in the normalization. -/
theorem map_cylinderPoint_atTop (i : Fin (D.length + 1)) :
    map (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) (atTop ×ˢ ⊤) =
      map (Quotient.mk (gluedRelSetoid D.data))
        (𝓝[≠] (⟨D.cylinders i, ∞⟩ : Σ _ : D.V, OnePoint ℂ)) := by
  rw [coe_cylinderPoint_eq_comp, ← map_map, OnePoint.map_cylinderExp_atTop_prod_top,
    map_nhdsNE_sigmaMk]

/-- A step of `tendsto_cylinderPoint_atBot` and `tendsto_cylinderPoint_atTop`: a filter on the
points of the cylinder `i` that converges to a puncture converges to it from outside. -/
private theorem tendsto_cylinderPoint_nhdsNE {i : Fin (D.length + 1)} {l : Filter (ℝ × ℝ)}
    {j : Fin (D.length + 2)}
    (h : Tendsto (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) l (𝓝 (D.puncture j))) :
    Tendsto (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) l (𝓝[≠] (D.puncture j)) :=
  tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun z hz ↦
    D.puncture_notMem_punctured j (hz ▸ (D.cylinderPoint i z).property)⟩

/-- **The end `s → -∞` of the cylinder `i` converges to the puncture `i`**, uniformly in `t`. -/
theorem tendsto_cylinderPoint_atBot (i : Fin (D.length + 1)) :
    Tendsto (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) (atBot ×ˢ ⊤)
      (𝓝[≠] (D.puncture i.castSucc)) := by
  refine D.tendsto_cylinderPoint_nhdsNE ?_
  rw [Tendsto, map_cylinderPoint_atBot, puncture_castSucc]
  exact (continuous_quot_mk.tendsto _).mono_left (map_mono nhdsWithin_le_nhds)

/-- **The end `s → +∞` of the cylinder `i` converges to the puncture `i + 1`**, uniformly in
`t`. -/
theorem tendsto_cylinderPoint_atTop (i : Fin (D.length + 1)) :
    Tendsto (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) (atTop ×ˢ ⊤)
      (𝓝[≠] (D.puncture i.succ)) := by
  refine D.tendsto_cylinderPoint_nhdsNE ?_
  rw [Tendsto, map_cylinderPoint_atTop, puncture_succ]
  exact (continuous_quot_mk.tendsto _).mono_left (map_mono nhdsWithin_le_nhds)

/-- **Near a puncture, the glued curve is the ends of the cylinders that meet there.** Every
punctured neighbourhood of the puncture `j` contains the points far out on the end `s → -∞` of the
cylinder `i` with `i = j`, if there is one, and on the end `s → +∞` of the cylinder `i` with
`i + 1 = j`, if there is one; and conversely (`tendsto_cylinderPoint_atBot`,
`tendsto_cylinderPoint_atTop`). -/
theorem nhdsNE_puncture (j : Fin (D.length + 2)) :
    𝓝[≠] (D.puncture j) =
      (⨆ (i : Fin (D.length + 1)) (_ : i.castSucc = j),
          map (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) (atBot ×ˢ ⊤)) ⊔
        ⨆ (i : Fin (D.length + 1)) (_ : i.succ = j),
          map (fun z ↦ (D.cylinderPoint i z : GluedCurve D.data)) (atTop ×ˢ ⊤) := by
  refine le_antisymm ?_ (sup_le (iSup₂_le fun i hi ↦ hi ▸ D.tendsto_cylinderPoint_atBot i)
    (iSup₂_le fun i hi ↦ hi ▸ D.tendsto_cylinderPoint_atTop i))
  obtain ⟨x, hx⟩ := Quotient.exists_rep (D.puncture j)
  -- The quotient map is closed, so the punctured neighbourhoods of the puncture are those of its
  -- representatives.
  have hc : IsClosedMap (Quotient.mk (gluedRelSetoid D.data)) :=
    Setoid.isClosedMap_quotient_mk (gluedRelSetoid D.data) (flagPointSet_finite D.data)
      (mem_flagPointSet_of_gluedRelSetoid_of_ne D.data)
  rw [← hx]
  refine (hc.nhdsNE_le_iSup Quotient.mk_surjective x).trans (iSup₂_le fun y hy ↦ ?_)
  rw [hx] at hy
  obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := D.mk_eq_puncture_iff.1 hy
  · rw [← map_cylinderPoint_atBot]
    exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
  · rw [← map_cylinderPoint_atTop]
    exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)

end TrajectoryDomain

end SymplecticGeometry.Floer

end
