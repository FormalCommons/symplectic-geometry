/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskBoundarySphere
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.DiskBoundarySphere
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Local indices in dimension zero

On a space modelled on a zero-dimensional real normed space, which is discrete, every point is
isolated in its fibre under any map, and Tau Ceti's zero-dimensional orientations
`TauCeti.HomologicalOrientation.ofUnits` are signs `±1` times the classes of the points. A map
carries the class of a point to the class of its image, so the local index of any map between two
such orientations is the product of the signs at the point and at its image
(`TauCeti.HomologicalOrientation.localIndex_ofUnits`). Pulling such an orientation back along an
open embedding gives the orientation of the composed signs
(`TauCeti.HomologicalOrientation.comap_ofUnits`).

For the two-point boundary sphere `S = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` of the interval,
whose orientation `TauCeti.diskBoundarySphereOrientation 0` gives `w` the sign `-sign (w 0)`
(`TauCeti.diskBoundarySphereOrientation_zero_eq_ofUnits`), and the standard orientation of `ℝ⁰`,
which gives `0` the sign `1`, the local index at `w` of any map from an open subset of `S` to `ℝ⁰`
is therefore `-sign (w 0)` (`TauCeti.localIndex_diskBoundarySphereOrientation_zero`). This is the
case `m = 0` of the sign of the determinant of `v ↦ (⟪w, v⟫, G' v)`, which is here the `1 × 1`
matrix `(w 0)`, with the fixed sign `-1`.

## Main results

* `TauCeti.HomologicalOrientation.comap_ofUnits`: the pullback of the orientation given by the
  signs `s` along an open embedding `j` is the one given by the signs `s ∘ j`.
* `TauCeti.HomologicalOrientation.localIndex_ofUnits`: in dimension zero, the local index of any
  map `f` at `x` between the orientations given by the signs `s` and `t` is `t (f x) * s x`.
* `TauCeti.localIndex_diskBoundarySphereOrientation_zero`: on an open subset of the two-point
  sphere, the local index at `w` of any map to `ℝ⁰` is `-sign (w 0)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (local degrees) and
  Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Metric Module Set Topology TopologicalSpace

universe w

namespace TauCeti

namespace HomologicalOrientation

section Comap

variable {M N E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace E N]

/-- The pullback along an open embedding `j` of the zero-dimensional orientation given by the
signs `s` is the orientation given by the signs `s ∘ j`. -/
@[simp]
theorem comap_ofUnits (hE : finrank ℝ E = 0) (s : N → ℤˣ) {j : M → N} (hj : IsOpenEmbedding j) :
    (ofUnits hE s).comap hj = ofUnits hE (s ∘ j) := by
  refine ext fun x ↦ (hj.localOrientationEquiv x 0).injective (Subtype.ext ?_)
  rw [localOrientationEquiv_comap_apply, IsOpenEmbedding.coe_localOrientationEquiv,
    coe_ofUnits_apply, coe_ofUnits_apply, map_zsmul, ← ConcreteCategory.comp_apply,
    localHomologyPointClass_comp_localHomologyIsoOfIsOpenEmbedding_hom, Function.comp_apply]

end Comap

section LocalIndex

variable {M N E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace F N]

/-- **The local index in dimension zero.** Between the zero-dimensional orientations given by the
signs `s` on `M` and `t` on `N`, the local index of any map `f : M → N` at `x` is the product
`t (f x) * s x`: the restriction of `f` to the open point `{x}` carries the class of `x` to the
class of `f x`. -/
theorem localIndex_ofUnits (hE : finrank ℝ E = 0) (hF : finrank ℝ F = 0) (s : M → ℤˣ)
    (t : N → ℤˣ) (f : C(M, N)) (x : M) :
    (ofUnits hE s).localIndex (ofUnits hF t) f x = ((t (f x) * s x : ℤˣ) : ℤ) := by
  have : Subsingleton E := finrank_zero_iff.1 hE
  have : DiscreteTopology M := ChartedSpace.discreteTopology (H := E) M
  have hU : IsOpen ({x} : Set M) := isOpen_discrete _
  have hx : x ∈ ({x} : Set M) := rfl
  -- Through the excision isomorphism of the open point `{x}`, the class of `x` in `{x}` is the
  -- class of `x` in `M`.
  have hpt := ConcreteCategory.congr_hom
    (localHomologyPointClass_comp_localHomologyIsoOfIsOpenEmbedding_hom
      (ModuleCat.of ℤ (ULift.{0} ℤ)) hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩) 1
  rw [ConcreteCategory.comp_apply] at hpt
  dsimp only at hpt
  -- The restriction of `f` to `{x}` carries the class of `x` to the class of `f x`.
  have hmap := localHomologyPointClass_map_apply (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.restrict {x})
    (S := {⟨x, hx⟩}) (T := {f x}) (fun z _ ↦ Subtype.ext z.property) ⟨x, hx⟩ 1
  rw [localIndex_eq_iff _ _ hF f rfl hU hx fun z hz _ ↦ hz,
    IsOpenEmbedding.coe_localOrientationEquiv_symm, coe_ofUnits_apply, map_zsmul, ← hpt,
    Iso.hom_inv_id_apply, map_zsmul, hmap, coe_ofUnits_apply, smul_smul, ← Units.val_mul,
    mul_right_comm, Int.units_mul_self, one_mul, ContinuousMap.restrict_apply]

end LocalIndex

end HomologicalOrientation

/-- **The local index on the two-point sphere.** For an open subset `W` of the boundary sphere
`S = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` of the interval, oriented by
`TauCeti.diskBoundarySphereOrientation 0`, and `ℝ⁰` with its standard orientation, the local index
at `w ∈ W` of any map `g : W → ℝ⁰` is `-sign (w 0)`. -/
theorem localIndex_diskBoundarySphereOrientation_zero
    (W : Opens (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) (w : W)
    (g : C(W, EuclideanSpace ℝ (Fin 0))) :
    ((diskBoundarySphereOrientation 0).comap W.isOpenEmbedding').localIndex
        (HomologicalOrientation.euclideanSpace 0) g w =
      -(SignType.sign (((w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
        EuclideanSpace ℝ (Fin 1)) 0) : ℤ) := by
  rw [diskBoundarySphereOrientation_zero_eq_ofUnits, HomologicalOrientation.comap_ofUnits,
    HomologicalOrientation.euclideanSpace_zero_eq_ofUnits,
    HomologicalOrientation.localIndex_ofUnits, Pi.one_apply, one_mul, Function.comp_apply]
  -- The coordinate of `w` is `1` or `-1`.
  obtain hw | hw : ((w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : EuclideanSpace ℝ (Fin 1)) 0 =
      -1 ∨ ((w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
    simpa only [PiLp.zero_apply, zero_sub, zero_add] using
      (EuclideanSpace.mem_sphere_fin_one zero_le_one).1
        (w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).property
  · norm_num [hw]
  · norm_num [hw]

end TauCeti

end
