/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.Topology.PL.Triangulation.Circle
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Connected
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.PLExtension
import SymplecticGeometry.Topology.Instances.AddCircle.Extension
import SymplecticGeometry.Topology.PL.Triangulation.Prod
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Gluing circle maps on the standard simplex, one face at a time

Let `X` be the standard simplex on `ι` (or the standard `n`-simplex), `Θ` a continuous map from
`X` to the circle `AddCircle 1`, and `θ` a continuous map from the closed face `|T|` of `X` to the
circle. Suppose that, on each face `W` of `|T|` contained in one of the faces `|V|`, `V ∈ S`, the
difference `Θ - θ` is piecewise linear for the triangulation of `W`, and that the part of `|T|`
covered by these faces `|V|` is preconnected. Then `Θ` can be changed, without moving it on the
faces `|V|`, `V ∈ S`, so that `Θ - θ` becomes piecewise linear on all of `|T|`
(`SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face`).
This is one step of the construction, face after face, of a continuous circle map on the
simplex with piecewise-linear differences to given maps on its proper faces.

The proof runs in three steps.

* `θ` extends to a continuous map `θ'` on `X`: the face `|T|` is a standard simplex, hence
  contractible and locally path-connected, so `θ` has a real lift, which extends to `X` by
  Tietze's theorem (`AddCircle.exists_extension`).
* The continuous map `Θ - θ'` on `X` restricts to piecewise-linear maps on the faces `W ≤ T` that
  lie in some `|V|`, `V ∈ S`, so some piecewise-linear `H` on `X` agrees with it there
  (`SymplecticGeometry.PLCell.exists_isPLMap_addCircle_stdSimplex_eq_of_faces`).
* The map `χ = θ' + H - Θ` vanishes on `|T| ∩ ⋃ V ∈ S, |V|`, which is preconnected; its
  restriction to `|T|` therefore extends to a continuous `χ'` on `X` that vanishes on every
  `|V|`, `V ∈ S` (`AddCircle.exists_extension_eqOn_zero_of_isPreconnected`). The map
  `Θ + χ'` agrees with `Θ` there, and on `|T|` its difference with `θ` is `H`.

When `|T|` is an edge and no `V ∈ S` lies above `T`, the edge meets the faces `|V|` at most
in its two endpoints, and this set need not be preconnected: on the boundary of the `2`-simplex,
the last edge meets the two others in both endpoints, and a circle map on that boundary may wind
around the circle. The step still holds there, with no hypothesis on `Θ - θ`
(`SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_edge`).
Take a real lift `G` of `Θ - θ` on the edge, and for `H` the image in the circle of the affine
function `K` of the weights that takes the values of `G` at the two endpoints. The real function
`K - G` on the edge is then a lift of `H - (Θ - θ)` that vanishes at both endpoints, so it
extends by zero (`AddCircle.exists_extension_eqOn_zero`), and `Θ` plus the extension is the map
sought. Choosing the slope of `H` from the lift absorbs the winding of `Θ - θ` along the edge.

The two steps assemble into that construction
(`SymplecticGeometry.PLCell.exists_continuousMap_addCircle_isPLMap_sub_stdSimplex`). Given maps
`θ V` from the faces at the proper strata `V` to the circle, whose differences `θ V - θ W` are
piecewise linear on the face at `W` whenever `W ≤ V`, treat the faces of codimension one,
opposite to the vertices `i`, one vertex at a time. The faces opposite to `i` and `j` meet the
face opposite to `a` in faces that share every vertex outside `{i, j, a}`; when `ι` has at least
four elements, such a vertex exists, so the part of the new face covered by the earlier ones is
preconnected and the first step applies. When `ι` has three elements, the faces of codimension
one are edges and the second step applies; when `ι` has two, they are vertices, which never
meet.
A proper face lies in a face of codimension one, and the differences pass to it by the hypothesis
on `θ`.

## Main results

* `SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face`,
  `SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_simplex_face`: one
  step of the gluing, for the standard simplex on `ι` and for the standard `n`-simplex.
* `SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_edge`,
  `SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_simplex_edge`: the
  step along an edge that the earlier faces meet only in endpoints, such as the last edge of the
  `2`-simplex.
* `SymplecticGeometry.PLCell.exists_continuousMap_addCircle_isPLMap_sub_stdSimplex`,
  `SymplecticGeometry.PLCell.exists_continuousMap_addCircle_isPLMap_sub_simplex`: a continuous
  circle map on the simplex whose differences with given maps on the proper faces are piecewise
  linear.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

open Set Topology

namespace SymplecticGeometry

namespace PLCell

universe u

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- **One step of gluing circle maps on the standard simplex.** Let `S` be a set of strata of the
standard simplex `X` on `ι`, `T` a stratum, `Θ : X → AddCircle 1` continuous, and `θ` a continuous
map from the face at `T` to the circle. Suppose that for each `V ∈ S` and each stratum `W` below
both `V` and `T`, the map `x ↦ Θ x - θ x` is piecewise linear on the face at `W` into the
triangulated circle, and that the part of the closed face `|T|` covered by the closed faces
`|V|`, `V ∈ S`, is preconnected (it may be empty). Then some continuous `Θ'` agrees with `Θ` on
each `|V|`, `V ∈ S`, and `x ↦ Θ' x - θ x` is piecewise linear on the face at `T`. -/
theorem exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face
    (S : Set (stdSimplex ι).Idx) (T : (stdSimplex ι).Idx)
    (Θ : C(stdSimplex ι, AddCircle (1 : ℝ))) (θ : (stdSimplex ι).face T → AddCircle (1 : ℝ))
    (hθ : Continuous θ)
    (hPL : ∀ V ∈ S, ∀ W ≤ V, ∀ hWT : W ≤ T,
      ((stdSimplex ι).face W).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ x.val - θ ⟨x.val, x.property.trans hWT⟩)
    (hS : IsPreconnected ((⋃ V ∈ S, (stdSimplex ι).stratum ⁻¹' Iic V) ∩
      (stdSimplex ι).stratum ⁻¹' Iic T)) :
    ∃ Θ' : C(stdSimplex ι, AddCircle (1 : ℝ)),
      EqOn Θ' Θ (⋃ V ∈ S, (stdSimplex ι).stratum ⁻¹' Iic V) ∧
      ((stdSimplex ι).face T).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ' x.val - θ x := by
  have hT : IsClosedEmbedding (Subtype.val : (stdSimplex ι).face T → stdSimplex ι) :=
    ((stdSimplex ι).isClosed_preimage_Iic T).isClosedEmbedding_subtypeVal
  -- Extend `θ` to the simplex: the face at `T` is contractible. The type of `hT` has the subtype
  -- topology on the face; restated with the face's own, instance search finds its contractibility.
  have hT' : IsClosedEmbedding fun x : (stdSimplex ι).face T => x.val := hT
  obtain ⟨θ', hθ'⟩ := AddCircle.exists_extension hT' ⟨θ, hθ⟩
  have hθ'T (x : (stdSimplex ι).face T) : θ' x.val = θ x := congr_fun hθ' x
  -- A piecewise-linear map `H` on the simplex agreeing with `Θ - θ'` on the faces in question.
  obtain ⟨H, hH, hHS⟩ := exists_isPLMap_addCircle_stdSimplex_eq_of_faces
    {W | W ≤ T ∧ ∃ V ∈ S, W ≤ V} (fun _ x => Θ x.val - θ' x.val)
    (fun W ⟨hWT, V, hV, hWV⟩ => by
      convert hPL V hV W hWV hWT using 2 with x
      exact congrArg (Θ x.val - ·) (hθ'T ⟨x.val, x.property.trans hWT⟩))
    (Θ - θ') fun _ _ _ => rfl
  -- The correction `χ = θ' + H - Θ`, lifted to `ℝ`.
  obtain ⟨G, hG⟩ :=
    AddCircle.exists_continuousMap_lift (θ' + ⟨H, hH.continuous⟩ - Θ : C(_, AddCircle (1 : ℝ)))
  have hGx (x : stdSimplex ι) : (G x : AddCircle (1 : ℝ)) = θ' x + H x - Θ x := by
    simpa using hG x
  have hA : IsClosed (⋃ V ∈ S, (stdSimplex ι).stratum ⁻¹' Iic V) :=
    S.toFinite.isClosed_biUnion fun V _ => (stdSimplex ι).isClosed_preimage_Iic V
  obtain ⟨χ', hχ'T, hχ'A⟩ := AddCircle.exists_extension_eqOn_zero_of_isPreconnected
    (p := (1 : ℝ)) hT (G.comp ⟨Subtype.val, continuous_subtypeVal⟩) hA
    (by
      rw [← hT.isInducing.isPreconnected_image, Subtype.image_preimage_coe, inter_comm]
      exact hS)
    (fun x hx => by
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hx
      -- `x` lies in the face at its own stratum, which is below `T` and below `V ∈ S`.
      have hHx : H x.val = Θ x.val - θ' x.val :=
        hHS ((stdSimplex ι).stratum x.val) ⟨x.property, V, hV, hxV⟩
          ⟨x.val, mem_preimage.mpr (mem_Iic.mpr le_rfl)⟩
      simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hGx, hHx,
        Pi.zero_apply]
      abel)
  refine ⟨Θ + χ', fun x hx => by simp [hχ'A hx], ?_⟩
  convert hH.comp (stdSimplex ι).isPLMap_face_val using 1
  funext x
  have hχ'x : χ' x.val = θ' x.val + H x.val - Θ x.val :=
    (congr_fun hχ'T x).trans (hGx x.val)
  simp only [FunLike.coe_add, Pi.add_apply, hχ'x, hθ'T]
  abel

/-- **One step of gluing circle maps on the standard `n`-simplex**: the case
`ι = ULift (Fin (n + 1))` of `exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face`. -/
theorem exists_continuousMap_addCircle_eqOn_isPLMap_sub_simplex_face {n : ℕ}
    (S : Set (simplex.{u} n).Idx) (T : (simplex.{u} n).Idx)
    (Θ : C(simplex.{u} n, AddCircle (1 : ℝ))) (θ : (simplex.{u} n).face T → AddCircle (1 : ℝ))
    (hθ : Continuous θ)
    (hPL : ∀ V ∈ S, ∀ W ≤ V, ∀ hWT : W ≤ T,
      ((simplex.{u} n).face W).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ x.val - θ ⟨x.val, x.property.trans hWT⟩)
    (hS : IsPreconnected ((⋃ V ∈ S, (simplex.{u} n).stratum ⁻¹' Iic V) ∩
      (simplex.{u} n).stratum ⁻¹' Iic T)) :
    ∃ Θ' : C(simplex.{u} n, AddCircle (1 : ℝ)),
      EqOn Θ' Θ (⋃ V ∈ S, (simplex.{u} n).stratum ⁻¹' Iic V) ∧
      ((simplex.{u} n).face T).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ' x.val - θ x :=
  exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face S T Θ θ hθ hPL hS

/-- **Gluing circle maps along an edge of the standard simplex.** Let `T` be a stratum of the
standard simplex `X` on `ι` with two vertices, `S` a set of strata none of which lies above `T`,
`Θ : X → AddCircle 1` continuous, and `θ` a continuous map from the edge at `T` to the circle.
Then some continuous `Θ'` agrees with `Θ` on each closed face `|V|`, `V ∈ S`, and
`x ↦ Θ' x - θ x` is piecewise linear on the edge at `T`.

No hypothesis on `Θ - θ` is needed, since the edge meets the faces `|V|` at most in its two
vertices; but this intersection need not be preconnected, so
`exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face` does not apply. -/
theorem exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_edge
    (S : Set (stdSimplex ι).Idx) (T : (stdSimplex ι).Idx) (hT : T.val.card = 2)
    (hST : ∀ V ∈ S, ¬T ≤ V)
    (Θ : C(stdSimplex ι, AddCircle (1 : ℝ))) (θ : (stdSimplex ι).face T → AddCircle (1 : ℝ))
    (hθ : Continuous θ) :
    ∃ Θ' : C(stdSimplex ι, AddCircle (1 : ℝ)),
      EqOn Θ' Θ (⋃ V ∈ S, (stdSimplex ι).stratum ⁻¹' Iic V) ∧
      ((stdSimplex ι).face T).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ' x.val - θ x := by
  classical
  obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp hT
  have hTe : IsClosedEmbedding (Subtype.val : (stdSimplex ι).face T → stdSimplex ι) :=
    ((stdSimplex ι).isClosed_preimage_Iic T).isClosedEmbedding_subtypeVal
  -- The edge is a standard simplex, so `Θ - θ` has a real lift `G` on it.
  obtain ⟨G, hG⟩ := AddCircle.exists_continuousMap_lift
    (⟨fun x => Θ x.val - θ x, (Θ.continuous.comp continuous_subtypeVal).sub hθ⟩ :
      C((stdSimplex ι).face T, AddCircle (1 : ℝ)))
  -- The two vertices of the edge.
  obtain ⟨va, hva⟩ : ∃ v : (stdSimplex ι).face T, v.val = Convexity.StdSimplex.single a :=
    ⟨⟨_, single_mem_stdSimplex_preimage_Iic (by simp [hTab])⟩, rfl⟩
  obtain ⟨vb, hvb⟩ : ∃ v : (stdSimplex ι).face T, v.val = Convexity.StdSimplex.single b :=
    ⟨⟨_, single_mem_stdSimplex_preimage_Iic (by simp [hTab])⟩, rfl⟩
  -- The real affine function `K` that runs from `G va` at `a` to `G vb` at `b`; its image `H` in
  -- the circle is piecewise linear on the whole simplex.
  set K : (ι → ℝ) →ᴬ[ℝ] ℝ := ((G vb - G va) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) b).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (G va)
  have hK (z : ι → ℝ) : K z = (G vb - G va) * z b + G va := by simp [K]
  set H : stdSimplex ι → AddCircle (1 : ℝ) := fun y =>
    (K (Convexity.StdSimplex.weights y) : AddCircle (1 : ℝ))
  have hH : (stdSimplex ι).triangulation.IsPLMap OrderedTriangulation.addCircle H := by
    convert OrderedTriangulation.isPLMap_addCircle_of_isPLOn (s := (stdSimplex ι).triangulation)
      (TauCeti.isPLOn_continuousAffineMap K _) using 3
      with y
    dsimp only [stdSimplex_triangulation]
    rw [OrderedTriangulation.stdSimplex_coord_apply]
  -- The lift `K - G` of the correction `H - (Θ - θ)` on the edge vanishes at both vertices, which
  -- are the only points of the edge in the faces `|V|`, `V ∈ S`.
  obtain ⟨g, hg⟩ : ∃ g : C((stdSimplex ι).face T, ℝ),
      ∀ x, g x = K (Convexity.StdSimplex.weights x.val) - G x :=
    ⟨⟨fun x => K (Convexity.StdSimplex.weights x.val), K.continuous.comp
      ((continuous_pi fun i => Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
        continuous_subtypeVal)⟩ - G,
      fun _ => rfl⟩
  have hA : IsClosed (⋃ V ∈ S, (stdSimplex ι).stratum ⁻¹' Iic V) :=
    S.toFinite.isClosed_biUnion fun V _ => (stdSimplex ι).isClosed_preimage_Iic V
  have hga : g va = 0 := by
    rw [hg, hK, hva]
    simp [Finsupp.single_eq_of_ne hab.symm]
  have hgb : g vb = 0 := by
    rw [hg, hK, hvb]
    simp
  obtain ⟨χ, hχT, hχA⟩ := AddCircle.exists_extension_eqOn_zero (p := (1 : ℝ)) hTe g hA
    (fun x hx => by
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hx
      -- `x` lies on the edge and in a face `|V|` not above it, so it is one of the vertices.
      obtain ⟨i, hi, hxi⟩ := exists_mem_eq_single_of_stdSimplex_stratum_le hT (hST V hV)
        x.property hxV
      rw [hTab, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact (congrArg g (Subtype.ext (hxi.trans hva.symm))).trans hga
      · exact (congrArg g (Subtype.ext (hxi.trans hvb.symm))).trans hgb)
  refine ⟨Θ + χ, fun x hx => by simp [hχA hx], ?_⟩
  convert hH.comp (stdSimplex ι).isPLMap_face_val using 1
  funext x
  have hχx : χ x.val = H x.val - (Θ x.val - θ x) := by
    have h : (G x : AddCircle (1 : ℝ)) = Θ x.val - θ x := hG x
    have h2 : χ x.val = (g x : AddCircle (1 : ℝ)) := congr_fun hχT x
    rw [h2, hg x, AddCircle.coe_sub, h]
  simp only [FunLike.coe_add, Pi.add_apply, hχx]
  abel

/-- **Gluing circle maps along an edge of the standard `n`-simplex**: the case
`ι = ULift (Fin (n + 1))` of `exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_edge`.
For `n = 2`, the edge `simplexFacet 2` and the set `S` of the two other edges, this is the last
step of the gluing on the `2`-simplex, where the two earlier edges meet the last one in its two
endpoints. -/
theorem exists_continuousMap_addCircle_eqOn_isPLMap_sub_simplex_edge {n : ℕ}
    (S : Set (simplex.{u} n).Idx) (T : (simplex.{u} n).Idx) (hT : T.val.card = 2)
    (hST : ∀ V ∈ S, ¬T ≤ V)
    (Θ : C(simplex.{u} n, AddCircle (1 : ℝ))) (θ : (simplex.{u} n).face T → AddCircle (1 : ℝ))
    (hθ : Continuous θ) :
    ∃ Θ' : C(simplex.{u} n, AddCircle (1 : ℝ)),
      EqOn Θ' Θ (⋃ V ∈ S, (simplex.{u} n).stratum ⁻¹' Iic V) ∧
      ((simplex.{u} n).face T).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ' x.val - θ x :=
  exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_edge S T hT hST Θ θ hθ

/-- **Gluing circle maps on the standard simplex.** Let `θ V` be a map from the face at `V` of
the standard simplex `X` on `ι` to the circle, continuous for each proper stratum `V`, such that
for strata `W ≤ V` with `V` proper, the difference `θ V - θ W` is piecewise linear on the face at
`W`. Then some continuous `Θ : X → AddCircle 1` has `Θ - θ V` piecewise linear on the face at
every proper stratum `V`. The values of `θ ⊤` play no part.

The proof treats the faces of codimension one one at a time, by
`exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face`, or by
`exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_edge` when `X` is a `2`-simplex. -/
theorem exists_continuousMap_addCircle_isPLMap_sub_stdSimplex
    (θ : ∀ V : (stdSimplex ι).Idx, (stdSimplex ι).face V → AddCircle (1 : ℝ))
    (hθ : ∀ V, V ≠ ⊤ → Continuous (θ V))
    (hPL : ∀ V W (hWV : W ≤ V), V ≠ ⊤ →
      ((stdSimplex ι).face W).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => θ V ⟨x.val, x.property.trans hWV⟩ - θ W x) :
    ∃ Θ : C(stdSimplex ι, AddCircle (1 : ℝ)), ∀ V, V ≠ ⊤ →
      ((stdSimplex ι).face V).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ x.val - θ V x := by
  classical
  -- With a single vertex, the simplex has no proper stratum.
  rcases subsingleton_or_nontrivial ι with hι | hι
  · refine ⟨0, fun V hV => absurd (Subtype.ext ?_) hV⟩
    rw [coe_top_stdSimplex]
    exact V.property.eq_univ
  have hmem (x : stdSimplex ι) (V : (stdSimplex ι).Idx) :
      x ∈ (stdSimplex ι).stratum ⁻¹' Iic V ↔ (Convexity.StdSimplex.weights x).support ⊆ V.val := by
    rw [mem_preimage, mem_Iic, stdSimplex_stratum_le_iff]
  -- The face opposite to the vertex `i`.
  let F (i : ι) : (stdSimplex ι).Idx :=
    ⟨Finset.univ.erase i, Finset.univ_nontrivial.erase_nonempty⟩
  have hFv (i : ι) : (F i).val = Finset.univ.erase i := rfl
  have hF (i : ι) : F i ≠ ⊤ := fun h => Finset.notMem_erase i Finset.univ (by
    rw [← hFv, h, coe_top_stdSimplex]
    exact Finset.mem_univ i)
  have hle {V : (stdSimplex ι).Idx} {i : ι} : V ≤ F i ↔ i ∉ V.val := by
    rw [← Subtype.coe_le_coe, hFv]
    exact Finset.subset_erase.trans (and_iff_right (Finset.subset_univ _))
  -- The faces opposite to the vertices in `I` can be treated, one vertex at a time.
  have key (I : Finset ι) : ∃ Θ : C(stdSimplex ι, AddCircle (1 : ℝ)), ∀ i ∈ I,
      ((stdSimplex ι).face (F i)).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ x.val - θ (F i) x := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a I haI ih =>
      obtain ⟨Θ, hΘ⟩ := ih
      have hPLS : ∀ V ∈ F '' (I : Set ι), ∀ W ≤ V, ∀ hWa : W ≤ F a,
          ((stdSimplex ι).face W).triangulation.IsPLMap OrderedTriangulation.addCircle
            fun x => Θ x.val - θ (F a) ⟨x.val, x.property.trans hWa⟩ := by
        rintro - ⟨i, hi, rfl⟩ W hWi hWa
        convert (((hΘ i hi).comp ((stdSimplex ι).isPLMap_face_inclusion hWi)).addCircle_add
          (hPL (F i) W hWi (hF i))).addCircle_sub (hPL (F a) W hWa (hF a)) using 1
        funext x
        dsimp only [Function.comp]
        abel
      obtain ⟨Θ', hΘ'S, hΘ'a⟩ : ∃ Θ' : C(stdSimplex ι, AddCircle (1 : ℝ)),
          EqOn Θ' Θ (⋃ V ∈ F '' (I : Set ι), (stdSimplex ι).stratum ⁻¹' Iic V) ∧
          ((stdSimplex ι).face (F a)).triangulation.IsPLMap OrderedTriangulation.addCircle
            fun x => Θ' x.val - θ (F a) x := by
        by_cases h3 : Fintype.card ι = 3
        · -- On the `2`-simplex, the face opposite to `a` is an edge.
          refine exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_edge _ (F a) ?_ ?_ Θ
            _ (hθ _ (hF a))
          · rw [hFv, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, h3]
          · rintro - ⟨i, hi, rfl⟩ hai
            exact hle.mp hai (Finset.mem_erase.mpr ⟨fun h => haI (h ▸ hi), Finset.mem_univ i⟩)
        refine exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face _ (F a) Θ _
          (hθ _ (hF a)) hPLS ?_
        -- The face opposite to `a` meets those opposite to `i ∈ I` in the faces of vertex sets
        -- `univ \ {i, a}`, any two of which share a vertex once `ι` has four elements.
        have heq : (⋃ V ∈ F '' (I : Set ι), (stdSimplex ι).stratum ⁻¹' Iic V) ∩
            (stdSimplex ι).stratum ⁻¹' Iic (F a) = ⋃ W ∈ {W : (stdSimplex ι).Idx |
              ∃ i ∈ I, W.val = (Finset.univ.erase i).erase a},
              (stdSimplex ι).stratum ⁻¹' Iic W := by
          ext x
          simp only [biUnion_image, mem_inter_iff, mem_iUnion, hmem, hFv, mem_ofPred_eq,
            exists_prop, Finset.mem_coe]
          constructor
          · rintro ⟨⟨i, hi, hxi⟩, hxa⟩
            have hx : (Convexity.StdSimplex.weights x).support ⊆ (Finset.univ.erase i).erase a :=
              Finset.subset_erase.mpr ⟨hxi, fun h => Finset.notMem_erase a _ (hxa h)⟩
            exact ⟨⟨_, (Convexity.StdSimplex.support_weights_nonempty x).mono hx⟩,
              ⟨i, hi, rfl⟩, hx⟩
          · rintro ⟨W, ⟨i, hi, hW⟩, hxW⟩
            rw [hW] at hxW
            exact ⟨⟨i, hi, hxW.trans (Finset.erase_subset _ _)⟩,
              hxW.trans (Finset.erase_subset_erase a (Finset.erase_subset i _))⟩
        rw [heq]
        refine isPreconnected_biUnion_stdSimplex_preimage_Iic ?_
        rintro V ⟨i, hi, hV⟩ W ⟨j, hj, hW⟩
        rcases eq_or_ne i j with rfl | hij
        · rw [hW, ← hV, Finset.inter_self]
          exact V.property
        rw [hV, hW]
        have hia : i ≠ a := fun h => haI (h ▸ hi)
        have hja : j ≠ a := fun h => haI (h ▸ hj)
        have h3' : ({i, j, a} : Finset ι).card = 3 := Finset.card_eq_three.mpr
          ⟨i, j, a, hij, hia, hja, rfl⟩
        obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {i, j, a}) (t := Finset.univ) (by
            have := Finset.card_le_univ ({i, j, a} : Finset ι)
            rw [Finset.card_univ]
            omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact ⟨k, by simp [hk.1, hk.2.1, hk.2.2]⟩
      refine ⟨Θ', fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hΘ'a
      · convert hΘ i hi using 2 with x
        rw [hΘ'S (mem_iUnion₂.mpr ⟨F i, mem_image_of_mem F hi, x.property⟩)]
  -- A proper stratum lies in a face of codimension one.
  obtain ⟨Θ, hΘ⟩ := key Finset.univ
  refine ⟨Θ, fun V hV => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∉ V.val := by
    by_contra! h
    exact hV (Subtype.ext ((Finset.eq_univ_of_forall h).trans (coe_top_stdSimplex (ι := ι)).symm))
  have hVi : V ≤ F i := hle.mpr hi
  convert ((hΘ i (Finset.mem_univ i)).comp
    ((stdSimplex ι).isPLMap_face_inclusion hVi)).addCircle_add (hPL (F i) V hVi (hF i)) using 1
  funext x
  exact (sub_add_sub_cancel _ _ _).symm

/-- **Gluing circle maps on the standard `n`-simplex**: the case `ι = ULift (Fin (n + 1))` of
`exists_continuousMap_addCircle_isPLMap_sub_stdSimplex`. Given maps `θ V` from the faces at the
proper strata `V` to the circle, continuous and with piecewise-linear differences `θ V - θ W` on
the face at `W` for `W ≤ V`, some continuous `Θ` on the simplex has `Θ - θ V` piecewise linear on
the face at every proper stratum `V`. -/
theorem exists_continuousMap_addCircle_isPLMap_sub_simplex {n : ℕ}
    (θ : ∀ V : (simplex.{u} n).Idx, (simplex.{u} n).face V → AddCircle (1 : ℝ))
    (hθ : ∀ V, V ≠ ⊤ → Continuous (θ V))
    (hPL : ∀ V W (hWV : W ≤ V), V ≠ ⊤ →
      ((simplex.{u} n).face W).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => θ V ⟨x.val, x.property.trans hWV⟩ - θ W x) :
    ∃ Θ : C(simplex.{u} n, AddCircle (1 : ℝ)), ∀ V, V ≠ ⊤ →
      ((simplex.{u} n).face V).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ x.val - θ V x :=
  exists_continuousMap_addCircle_isPLMap_sub_stdSimplex θ hθ hPL

end PLCell

end SymplecticGeometry

end
