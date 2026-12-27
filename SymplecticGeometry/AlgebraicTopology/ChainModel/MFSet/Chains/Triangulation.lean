/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Triangulation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.CodimOne
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceInterval.Orientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtOne
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtZero
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Iso.Orientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Face
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.FundamentalChain
import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.FundamentalChain
import TauCeti.Algebra.Homology.Homotopy

/-!
# The chain map from the chains of a triangulated MF-set to simplicial chains, and its cylinder

Let `τ` be a triangulation of an MF-set `Y` (`SymplecticGeometry.MFSet.Triangulation`) that is
ordered (`SymplecticGeometry.MFSet.Triangulation.IsOrdered`). This file builds the chain map
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` from the chains of `Y` on a space `X`
to the chains of the standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial` on `X`, the
map `T` of Pardon's proof of [Pardon2016, Lemma 8.7.7]. A generator `(i, σ)` of `Y` goes to the
pushforward along `σ` of the fundamental singular chain of the top stratum of the triangulated
cell `τ.cell i`, with the orientation carried along the isomorphism `τ.cellIso i`, and each
singular simplex of that chain is read as the generator of `simplicial` that it defines
(`SymplecticGeometry.MFSet.simplicialGenerator`). Unlike Pardon's map, it asks the triangulation to
be ordered, so that the face identifications keep the order of the vertices in which the
simplices of fundamental chains are read; a subdivision makes any triangulation ordered
(`SymplecticGeometry.MFSet.Triangulation.isOrdered_subdivision`).

The fundamental singular chain of a cell has coefficients in `ULift ℤ`, and the chains of an
MF-set are built over `ℤ` and then base changed. So the map is first built over `ℤ`. A singular
chain of a space `K` with coefficients in `ULift ℤ` is read as a chain over `ℤ` of `simplicial`
on `K` by `SymplecticGeometry.MFSet.singularToSimplicialIntChains`, which commutes with
the differentials and is natural in the space. For a cell `P`, a continuous map `ρ : P → X` and a
stratum `t`, the **fundamental simplicial chain**
`SymplecticGeometry.MFSet.fundamentalSimplicialChain P ρ t` is the image of the fundamental
singular chain of `t` under this map, pushed forward along `ρ`. Its boundary is the
sum of the fundamental simplicial chains of the strata of codimension one, with the incidence
maps (`PLCell.d_fundamentalSingularChain`); it is carried along an isomorphism of cells realized
by a map of vertices that is increasing on simplices
(`PLCell.Iso.singularChains_map_fundamentalSingularChain`), and along the inclusion of a face
(`PLCell.singularChains_map_val_fundamentalSingularChain`). It is also a finite sum over the cells
`c` of the triangulating complex of `P` of the dimension of `t`: the coefficient of `c` in the
fundamental chain of `z` times the generator `SymplecticGeometry.MFSet.cellGenerator P ρ c`,
whose map is the affine map of `c` followed by the triangulation homeomorphism and `ρ`. That map
is also `ρ` of the first coordinate on the face of the cylinder of `P` at `c × {1}`, read on the
standard simplex through `PLCell.cylinderFaceAtOneIso` and `PLCell.stdSimplexIsoSimplex`.

The map `SymplecticGeometry.MFSet.Triangulation.intChainsToSimplicial` sends the summand of a
generator to such a chain, of the top stratum of `τ.cell i`. It commutes with the differentials
when `τ` is ordered
(`SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsToSimplicial`): the
boundary of the fundamental chain of `τ.cell i` is a sum over its strata `s` of codimension one,
and the face of the generator at `s` is sent to the fundamental chain of the top stratum of
`τ.cell (Y.faceIdx i s)`. The face identification `τ.faceIso i s` carries the fundamental chain
of the face of `τ.cell i` at `s` to the latter, since it is realized by the equivalence of
vertices `τ.vertexEquiv i s`, which is increasing on simplices as `τ` is ordered; the inclusion
of the face carries it to the fundamental chain of `s`; and the orientations agree, the face
coefficient of `Y` being the incidence map read through the face identification. The chain map
over a commutative ring `R` is the base change of the map over `ℤ`, as for
`SymplecticGeometry.MFSet.chainsPushforward`. For the standard triangulation of the standard
simplicial MF-set, the chain map is the identity
(`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_simplicialTriangulation`): the
triangulation of the standard simplex has one cell of top dimension, with coefficient `1` in the
standard generator, and its generator along the map of a generator `g` is `g` itself.

The chain map is homotopic, after the inclusion of the standard simplicial MF-set at the end `1`
of the cylinder MF-set `SymplecticGeometry.MFSet.triangulationCylinder τ hτ`, to the inclusion of
`Y` at its end `0`. Towards that homotopy, a generator `g` of degree `n` of `Y` has a **cylinder
generator** `SymplecticGeometry.MFSet.Triangulation.cylinderGenerator` of degree `n + 1` of the
cylinder MF-set: the cylinder `cyl g.idx` on the triangulated cell `τ.cell g.idx`, with the map
of `g` after the first projection. On orientations, `z` goes to `w × [0, 1]`
(`PLCell.orientationCylinderInterval ⊤`) for `w` the transport of `z` along `τ.cellIso g.idx`.
For the standard triangulation of the standard simplicial MF-set it is the prism
`SymplecticGeometry.MFSet.Generator.prism` of
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.SimplicialCylinder`, whose faces
are derived from those below. Its face
at the end `⊤ × {0}` is the image of `g` at the end `0`, with the sign `(-1) ^ (n + 1)` of the
incidence `PLCell.orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero`, read through
`τ.cellIso`
(`SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_atZero_top`).
Its face at `s × Δ¹`, for `s` of codimension one, is the cylinder generator of the face of `g` at
`s`, with no sign: the incidence of the cylinder along the interval is that of the cell
(`PLCell.orientationEquiv_cylinderFaceIntervalIso_incidence_cylinder`), carried along the cylinder
of `τ.faceIso` (`PLCell.Iso.orientationEquiv_cylinder_orientationCylinderInterval`), and the
incidence of the triangulated cell is the face coefficient of `Y`, as for the chain map
(`SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_interval`). Its
faces at the strata `σ × {1}` of codimension one are indexed by the cells `c` of the triangulating
complex of the dimension `n` of the cell. The face at `c × {1}` is the image at the end `1` of the
generator `SymplecticGeometry.MFSet.cellGenerator` of `c`, read through
`PLCell.cylinderFaceAtOneIso` and `PLCell.stdSimplexIsoSimplex`
(`SymplecticGeometry.MFSet.Triangulation.face_cylinderGenerator_atOne`), and its coefficient is
`(-1) ^ n` times the coefficient of `c` in `w`, by the incidence
`PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne`, carried to the standard simplex by
`PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`. Summed over `c`, these faces
give `(-1) ^ n` times the image at the end `1` of the image of `g` under the chain map, written as
a sum over the same cells by `SymplecticGeometry.MFSet.fundamentalSimplicialChain_eq_finsum`
(`SymplecticGeometry.MFSet.Triangulation.finsum_intChainsLof_face_cylinderGenerator_atOne`). This
is the case of `SymplecticGeometry.MFSet.intChainsLof_face_prism_atOne` for an arbitrary ordered
triangulation, where the end `1` has several faces in place of one.

These faces together make up the boundary of the cylinder generator, since the strata of
codimension one of the cylinder on a cell are `⊤ × {0}`, the `σ × {1}` and the `s × Δ¹`
(`PLCell.finsum_codimOne_cylinder`). The **cylinder map**
`SymplecticGeometry.MFSet.Triangulation.intChainsCylinder` `P` sends the summand of a generator to
that of its cylinder generator, through the map of orientations above, and satisfies
`∂ ∘ P = (-1) ^ n • (ι₁ ∘ T - ι₀) + P ∘ ∂` in degree `n`, without the last term for `n = 0`
(`SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsCylinder`), where `T` is
`intChainsToSimplicial` and `ι₀`, `ι₁` are the maps of chains induced by the inclusions of the
two ends. So the maps `(-1) ^ n • P` form a chain homotopy from `T` followed by `ι₁` to `ι₀`,
in Mathlib's convention
(`SymplecticGeometry.MFSet.Triangulation.intChainComplexCylinderHomotopy`), and its base change
gives the same over any commutative ring
(`SymplecticGeometry.MFSet.Triangulation.chainsCylinderHomotopy`). It follows the prism homotopy
`SymplecticGeometry.MFSet.intChainComplexPrismHomotopy` of the standard triangulation, with the
null-homotopy over `ℤ` built by Tau Ceti's `Homotopy.mkChainComplex` and the one over `R` by
`ModuleCat.baseChange`.

## Main definitions

* `SymplecticGeometry.MFSet.fundamentalSimplicialChain`: the fundamental chain of a stratum of a
  cell, pushed forward along a map to `X`, as a chain of the standard simplicial MF-set.
* `SymplecticGeometry.MFSet.cellGenerator`: the generator of the standard simplicial MF-set of a
  cell of the triangulating complex of a cell, along a map to `X`.
* `SymplecticGeometry.MFSet.Triangulation.intChainsToSimplicial`,
  `SymplecticGeometry.MFSet.Triangulation.intChainComplexToSimplicial`: the map over `ℤ`, in each
  degree and as a map of complexes.
* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial`: the chain map with coefficients in
  a commutative ring.
* `SymplecticGeometry.MFSet.Triangulation.cylinderGenerator`: the cylinder generator of a
  generator, in the cylinder MF-set of `τ`.
* `SymplecticGeometry.MFSet.Triangulation.intChainsCylinder`: the cylinder map of chains over
  `ℤ`.
* `SymplecticGeometry.MFSet.Triangulation.intChainComplexCylinderHomotopy`,
  `SymplecticGeometry.MFSet.Triangulation.chainsCylinderHomotopy`: the homotopy from the chain
  map followed by the pushforward along the end `1` to the pushforward along the end `0`, over
  `ℤ` and over a commutative ring.

## Main results

* `SymplecticGeometry.MFSet.fundamentalSimplicialChain_comp_iso`,
  `SymplecticGeometry.MFSet.fundamentalSimplicialChain_comp_val`,
  `SymplecticGeometry.MFSet.intDifferential_fundamentalSimplicialChain`: fundamental simplicial
  chains are carried by isomorphisms of cells and by inclusions of faces, and their boundary is
  given by the incidence maps.
* `SymplecticGeometry.MFSet.fundamentalSimplicialChain_eq_finsum`,
  `SymplecticGeometry.MFSet.cellGenerator_map_apply`,
  `SymplecticGeometry.MFSet.cellGenerator_map_apply_eq_fst`: the fundamental simplicial chain as a
  sum over the cells of the triangulating complex, and the map of the generator of a cell on
  points, also read on the face of the cylinder at the cell.
* `SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsToSimplicial`: the map
  over `ℤ` commutes with the differentials for an ordered triangulation.
* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_f_chainsLof_tmul`: the chain map on
  the summand of a generator.
* `SymplecticGeometry.MFSet.cellGenerator_simplex`,
  `SymplecticGeometry.MFSet.fundamentalSimplicialChain_simplex_top`: on the standard simplex, the
  generator of its one cell of top dimension along `ρ` is the generator of map `ρ`, and the
  fundamental simplicial chain of the top stratum is the summand of that generator.
* `SymplecticGeometry.MFSet.Triangulation.intChainsToSimplicial_simplicialTriangulation`,
  `SymplecticGeometry.MFSet.Triangulation.intChainComplexToSimplicial_simplicialTriangulation`,
  `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_simplicialTriangulation`: for the
  standard triangulation of the standard simplicial MF-set, the chain map is the identity.
* `SymplecticGeometry.MFSet.Triangulation.face_cylinderGenerator_atZero_top`,
  `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atZero_top`,
  `SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_atZero_top`: the face
  of the cylinder generator at the end `0`, its coefficient, and both together as a chain.
* `SymplecticGeometry.MFSet.Triangulation.face_cylinderGenerator_interval`,
  `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_interval`,
  `SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_interval`: the same
  along the interval.
* `SymplecticGeometry.MFSet.Triangulation.face_cylinderGenerator_atOne`,
  `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cylinderGenerator_atOne`,
  `SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_atOne`: the same at
  a stratum `c × {1}` of the end `1`.
* `SymplecticGeometry.MFSet.Triangulation.finsum_intChainsLof_face_cylinderGenerator_atOne`: the
  sum of the faces at the end `1` is `(-1) ^ n` times the image at the end `1` of the chain map.
* `SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsCylinder`,
  `SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsCylinder_zero`: the
  boundary of the cylinder map.
* `SymplecticGeometry.MFSet.Triangulation.intChainComplexCylinderHomotopy_hom_intChainsLof`,
  `SymplecticGeometry.MFSet.Triangulation.chainsCylinderHomotopy_hom_chainsLof_tmul`: the
  homotopy on the summand of a generator, over `ℤ` and over a commutative ring.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the map from simplicial to singular
  chains
-/

public section

noncomputable section

open CategoryTheory TauCeti Simplicial
open scoped TensorProduct

namespace SymplecticGeometry

universe u v w

namespace MFSet

section FundamentalChain

variable {X : Type v} [TopologicalSpace X]

/-- The **fundamental simplicial chain** of a stratum `t` of a cell `P` along a continuous map
`ρ : P → X`: the fundamental singular chain of `z : P.orientation t`
(`SymplecticGeometry.PLCell.fundamentalSingularChain`), moved to the equal degree `n`, read as a
chain over `ℤ` of the standard simplicial MF-set on `P` by
`SymplecticGeometry.MFSet.singularToSimplicialIntChains`, and pushed forward along `ρ`. -/
def fundamentalSimplicialChain (P : PLCell.{u}) (ρ : C(P, X)) (t : P.Idx) {n : ℕ}
    (h : P.dim t = n) : P.orientation t →ₗ[ℤ] simplicial.{u}.intChains X n :=
  simplicial.intChainsMap ρ n ∘ₗ
    ((singularToSimplicialIntChains (TopCat.of P) n).comp
      (((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).XIsoOfEq h).hom.hom.toAddMonoidHom
      ).toIntLinearMap ∘ₗ P.fundamentalSingularChain t

theorem fundamentalSimplicialChain_apply (P : PLCell.{u}) (ρ : C(P, X)) (t : P.Idx) {n : ℕ}
    (h : P.dim t = n) (z : P.orientation t) :
    fundamentalSimplicialChain P ρ t h z =
      simplicial.intChainsMap ρ n (singularToSimplicialIntChains (TopCat.of P) n
        ((((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).XIsoOfEq h).hom.hom
          (P.fundamentalSingularChain t z))) :=
  (rfl)

/-- **Isomorphisms of cells carry fundamental simplicial chains.** Let a map of vertices `φ`
realize the isomorphism of cells `e : P ⟶ Q`, strictly increasing on each face of the subcomplex of
`s`, and let `e.idxIso s = t`. The fundamental simplicial chain of `z` along `ρ ∘ e` is that of
the transport `e.orientationEquiv h z` along `ρ`. -/
theorem fundamentalSimplicialChain_comp_iso {P Q : PLCell.{u}} (e : P ⟶ Q)
    {φ : P.triangulation.ι ↪ Q.triangulation.ι} (hφ : P.triangulation.Realizes Q.triangulation φ e)
    {s : P.Idx} {t : Q.Idx}
    (hmono : ∀ σ ∈ P.subcomplex s, StrictMonoOn φ (↑σ : Set P.triangulation.ι))
    (h : e.idxIso s = t) (ρ : C(Q, X)) {n : ℕ} (hs : P.dim s = n) (ht : Q.dim t = n)
    (z : P.orientation s) :
    fundamentalSimplicialChain P (ρ.comp ⟨ConcreteCategory.hom e, map_continuous _⟩) s hs z =
      fundamentalSimplicialChain Q ρ t ht (e.orientationEquiv h z) := by
  rw [fundamentalSimplicialChain_apply, intChainsMap_comp_singularToSimplicialIntChains,
    PLCell.Iso.singularChains_map_fundamentalSingularChain e hφ hmono h z,
    fundamentalSimplicialChain_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

/-- **The inclusion of a face carries fundamental simplicial chains.** For a stratum `t` of the
face of a cell `P` at `s`, the fundamental simplicial chain of `z` along `ρ` restricted to the face
is that of `P.faceOrientationEquiv s t z` along `ρ`. -/
theorem fundamentalSimplicialChain_comp_val {P : PLCell.{u}} (s : P.Idx) (t : (P.face s).Idx)
    (ρ : C(P, X)) {n : ℕ} (h : (P.face s).dim t = n) (h' : P.dim t.val = n)
    (z : (P.face s).orientation t) :
    fundamentalSimplicialChain (P.face s) (ρ.comp ⟨Subtype.val, continuous_subtypeVal⟩) t h z =
      fundamentalSimplicialChain P ρ t.val h' (P.faceOrientationEquiv s t z) := by
  rw [fundamentalSimplicialChain_apply, intChainsMap_comp_singularToSimplicialIntChains,
    PLCell.singularChains_map_val_fundamentalSingularChain s t z,
    fundamentalSimplicialChain_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

/-- **The boundary of a fundamental simplicial chain.** For a stratum `s` of dimension `n + 1`, the
differential of the fundamental simplicial chain of `z` is the sum, over the strata `t < s` of
dimension `n`, of the fundamental simplicial chains of the incidences of `z`. -/
theorem intDifferential_fundamentalSimplicialChain (P : PLCell.{u}) (ρ : C(P, X)) {s : P.Idx}
    {n : ℕ} (hn : P.dim s = n + 1) (z : P.orientation s) :
    simplicial.intDifferential X n (fundamentalSimplicialChain P ρ s hn z) =
      ∑ᶠ t : {t // t < s ∧ P.dim t = n},
        fundamentalSimplicialChain P ρ t.val t.prop.2
          (P.incidence t.prop.1 (hn.trans (by rw [t.prop.2])) z) := by
  rw [fundamentalSimplicialChain_apply, ← LinearMap.comp_apply,
    intDifferential_comp_intChainsMap, LinearMap.comp_apply]
  refine (congrArg (simplicial.intChainsMap ρ n) (singularToSimplicialIntChains_d (TopCat.of P) n
    _).symm).trans ?_
  rw [← ModuleCat.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d,
    PLCell.d_fundamentalSingularChain hn, map_finsum _ (Set.toFinite _),
    map_finsum _ (Set.toFinite _)]
  exact finsum_congr fun t => (fundamentalSimplicialChain_apply P ρ t.val t.prop.2 _).symm

/-- The generator of the standard simplicial MF-set on `X` of a cell `c` of the triangulating
complex of a cell `P`, along a continuous map `ρ : P → X`: the generator of the singular simplex
of `P` that is the affine singular simplex of `c` followed by the triangulation homeomorphism,
pushed forward along `ρ`. Its map sends a point `x` of the standard `n`-simplex to the image
under `ρ ∘ e` of the point of the closed simplex of `c` with the barycentric coordinates of `x`
(`SymplecticGeometry.MFSet.cellGenerator_map_apply`).

The body is exposed and `implicit_reducible`, as that of
`SymplecticGeometry.MFSet.simplicialGenerator` is, so that its index is `n` when implicit
arguments are unified. -/
@[expose, implicit_reducible]
def cellGenerator (P : PLCell.{u}) (ρ : C(P, X)) {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell P.triangulation.K n) :
    simplicial.{u}.Generator X n :=
  (simplicialGenerator ((TopCat.toSSet.map
    (TopCat.ofHom P.triangulation.e.toContinuousMap)).app _ c.affineSingularSimplex)).postcomp ρ

/-- `SymplecticGeometry.MFSet.cellGenerator` unfolded. -/
theorem cellGenerator_def (P : PLCell.{u}) (ρ : C(P, X)) {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell P.triangulation.K n) :
    cellGenerator P ρ c =
      (simplicialGenerator ((TopCat.toSSet.map
        (TopCat.ofHom P.triangulation.e.toContinuousMap)).app _ c.affineSingularSimplex)).postcomp
        ρ :=
  (rfl)

/-- The generator of a cell of dimension `n` has index `n`. -/
@[simp]
theorem cellGenerator_idx (P : PLCell.{u}) (ρ : C(P, X)) {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell P.triangulation.K n) :
    (cellGenerator P ρ c).idx = ⟨n⟩ :=
  (rfl)

/-- The map of the generator of a cell `c` along `ρ` sends a point `x` of the standard
`n`-simplex to `ρ (e y)`, where `y` is the point of the closed simplex of `c` whose barycentric
coordinates at the vertices of `c`, in increasing order, are those of `x`, and `e` is the
triangulation homeomorphism of `P`. -/
@[simp]
theorem cellGenerator_map_apply (P : PLCell.{u}) (ρ : C(P, X)) {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell P.triangulation.K n)
    (x : PLCell.simplex.{u} n) :
    (cellGenerator P ρ c).map x =
      ρ (P.triangulation.e (c.affineSimplexMap (PLCell.simplexHomeomorphToTop n x).down)) := by
  -- The left side is, by the definitions of `cellGenerator`, `Generator.postcomp` and
  -- `simplicialGenerator`, `ρ` and `e` applied to the singular simplex of `c`.
  exact congrArg (fun y => ρ (P.triangulation.e y))
    (DFunLike.congr_fun c.toSSetObjEquiv_affineSingularSimplex _)

/-- The map of the generator of a cell `c` along `ρ`, as a continuous map from the standard
`n`-simplex: the affine map of `c`, read through the homeomorphism
`PLCell.simplexHomeomorphToTop` with Mathlib's topological simplex, followed by the
triangulation homeomorphism and `ρ`. -/
theorem cellGenerator_map (P : PLCell.{u}) (ρ : C(P, X)) {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell P.triangulation.K n) :
    (cellGenerator P ρ c).map =
      ((ρ.comp P.triangulation.e.toContinuousMap).comp c.affineSimplexMap).comp
        ((PLCell.simplexHomeomorphToTop n).trans Homeomorph.ulift).toContinuousMap :=
  ContinuousMap.ext fun x => cellGenerator_map_apply P ρ c x

/-- The map of the generator of a cell `c` along `ρ` on a point `x` of the standard `n`-simplex
is `ρ` of the first coordinate of the point of the face of the cylinder of `P` at `c × {1}` that
corresponds to `x`, through `PLCell.cylinderFaceAtOneIso` and the increasing identification
`PLCell.stdSimplexIsoSimplex` of the standard simplex on the vertices of `c` with the standard
`n`-simplex. -/
theorem cellGenerator_map_apply_eq_fst (P : PLCell.{u}) (ρ : C(P, X)) {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell P.triangulation.K n)
    (x : PLCell.simplex.{u} n) :
    (cellGenerator P ρ c).map x =
      ρ (inv (PLCell.cylinderFaceAtOneIso c.val ≫
        PLCell.stdSimplexIsoSimplex ((Fintype.card_coe _).trans c.prop)) x).val.1 := by
  rw [cellGenerator_map_apply]
  refine congrArg ρ (P.triangulation.e.symm.injective (Subtype.ext ?_))
  rw [Homeomorph.symm_apply_apply, c.affineSimplexMap_apply_val, IsIso.inv_comp,
    ConcreteCategory.comp_apply, PLCell.e_symm_fst_inv_cylinderFaceAtOneIso_apply,
    PLCell.coe_inv_stdSimplexIsoSimplex_apply, PLCell.down_simplexHomeomorphToTop_apply,
    Convexity.StdSimplex.weights_map, Convexity.StdSimplex.weights_map,
    Convexity.StdSimplex.weights_map, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext i
  rw [Function.comp_apply, Function.comp_apply, c.coe_vertexEmbedding,
    PLCell.coe_stdSimplexEnum_apply ((Fintype.card_coe _).trans c.prop) i]

/-- **The fundamental simplicial chain as a sum over the top simplices.** The fundamental
simplicial chain of `z` along `ρ` is the sum, over the cells `c` of dimension `n` of the
triangulating complex of `P`, of the coefficient of `c` in the fundamental chain of `z` times
the standard generator of the summand of the generator `cellGenerator P ρ c`. Only the cells of
the subcomplex of `t` have a nonzero coefficient
(`SymplecticGeometry.PLCell.fundamentalChain_mem_supportedOn`). -/
theorem fundamentalSimplicialChain_eq_finsum (P : PLCell.{u}) (ρ : C(P, X)) (t : P.Idx) {n : ℕ}
    (h : P.dim t = n) (z : P.orientation t) :
    fundamentalSimplicialChain P ρ t h z =
      ∑ᶠ c : AbstractSimplicialComplex.RealizationCell P.triangulation.K n,
        OrderedSimplicialChain.toFinsetFinsupp ℤ (P.dim t) (P.fundamentalChain t z) c.val.val •
          simplicial.intChainsLof (cellGenerator P ρ c) (PLCell.stdSimplexOrientation ⊤) := by
  subst h
  rw [fundamentalSimplicialChain_apply, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    ModuleCat.id_apply, PLCell.fundamentalSingularChain_apply]
  set y := P.fundamentalChain t z
  simp_rw [OrderedSimplicialChain.toFinsetFinsupp_apply_val]
  rw [finsum_eq_sum_of_support_subset _ (s := y.support) ?_]
  · conv_lhs => rw [← Finsupp.sum_single y]
    rw [Finsupp.sum, Finsupp.mapRange_finsetSum, map_sum]
    -- The affine singular chains take values in the simplicial chains of `TopCat.toSSet`, which
    -- are by definition the chains of `TauCeti.singularChains` that the next map acts on.
    erw [map_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finsupp.mapRange_single, affineSingularChainLinearMap_single]
    -- As above: the summand of `c` is the chain `TauCeti.simplexChain` of its affine singular
    -- simplex.
    erw [TauCeti.singularChains_map_f_simplexChain]
    rw [singularToSimplicialIntChains_simplexChain, map_zsmul, intChainsMap_intChainsLof,
      cellGenerator_def]
    -- `ULift.ringEquiv.symm` is `ULift.up` by definition; Mathlib states no lemma for it.
    rfl
  · intro c hc
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    rintro h0
    exact hc (by simp only [h0, zero_smul])

/-- The generator of a cell `c` of dimension `n` of the triangulation of the standard `n`-simplex
along `ρ` is the generator with the index `n` and the map `ρ`: `c` is the simplex of all vertices,
whose affine map, read through `PLCell.simplexHomeomorphToTop` and the triangulation
homeomorphism, is the identity. -/
theorem cellGenerator_simplex {n : ℕ} (ρ : C(PLCell.simplex.{u} n, X))
    (c : AbstractSimplicialComplex.RealizationCell (PLCell.simplex.{u} n).triangulation.K n) :
    cellGenerator (PLCell.simplex.{u} n) ρ c = ⟨⟨n⟩, PLCell.simplex_dim_top, ρ⟩ := by
  -- The vertices of `c` are all the vertices, enumerated in increasing order by `ULift.up`.
  have hc : c.val.val = Finset.univ (α := ULift.{u} (Fin (n + 1))) :=
    Finset.eq_univ_of_card (α := ULift.{u} (Fin (n + 1))) c.val.val
      (c.property.trans (by rw [Fintype.card_ulift, Fintype.card_fin]))
  have hup := Finset.orderEmbOfFin_unique c.property
    (f := fun i : Fin (n + 1) => (⟨i⟩ : ULift.{u} (Fin (n + 1))))
    (fun i => by rw [hc]; exact Finset.mem_univ (α := ULift.{u} (Fin (n + 1))) _)
    (fun _ _ h => h)
  have he : (fun i : ULift.{u} (Fin (n + 1)) => c.vertexEmbedding i.down) = id :=
    funext fun i => (c.coe_vertexEmbedding ▸ congrFun hup i.down).symm
  refine Generator.ext rfl fun x => ?_
  rw [eqToHom_refl, CategoryTheory.id_apply, cellGenerator_map_apply]
  refine congrArg ρ ((PLCell.simplex.{u} n).triangulation.e.symm.injective (Subtype.ext ?_))
  rw [Homeomorph.symm_apply_apply, c.affineSimplexMap_apply_val,
    PLCell.coe_simplex_triangulation_e_symm_apply, PLCell.down_simplexHomeomorphToTop_apply,
    Convexity.StdSimplex.map_map]
  exact congrArg Convexity.StdSimplex.weights
    ((congrArg (Convexity.StdSimplex.map · x) he).trans (Convexity.StdSimplex.map_id x))

/-- **The fundamental simplicial chain of the standard simplex.** The fundamental simplicial chain
of the greatest stratum of the standard `n`-simplex along `ρ` is the summand of the generator with
the index `n` and the map `ρ`. -/
theorem fundamentalSimplicialChain_simplex_top {n : ℕ} (ρ : C(PLCell.simplex.{u} n, X))
    (h : (PLCell.simplex.{u} n).dim ⊤ = n) :
    fundamentalSimplicialChain (PLCell.simplex.{u} n) ρ ⊤ h =
      simplicial.intChainsLof ⟨⟨n⟩, h, ρ⟩ := by
  -- The standard generator spans the orientations of the top stratum.
  refine LinearMap.ext_on
    (PLCell.span_stdSimplexOrientation (V := (⊤ : (PLCell.simplex.{u} n).Idx))) fun _ hx => ?_
  rw [Set.mem_singleton_iff.mp hx]
  -- The only cell of dimension `n` of the triangulation is the simplex of all vertices.
  let c₀ : AbstractSimplicialComplex.RealizationCell (PLCell.simplex.{u} n).triangulation.K n :=
    ⟨(PLCell.stdSimplexIdxOrderIso (ULift.{u} (Fin (n + 1)))).symm ⊤, by
      rw [PLCell.coe_stdSimplexIdxOrderIso_symm_apply]
      exact (Finset.card_univ (α := ULift.{u} (Fin (n + 1)))).trans
        (by rw [Fintype.card_ulift, Fintype.card_fin])⟩
  have hc₀ : c₀.val.val = (⊤ : (PLCell.simplex.{u} n).Idx).val :=
    PLCell.coe_stdSimplexIdxOrderIso_symm_apply _
  rw [fundamentalSimplicialChain_eq_finsum, finsum_eq_single _ c₀ fun c hc => ?_,
    PLCell.toFinsetFinsupp_fundamentalChain, PLCell.toFinsetFinsupp_stdSimplexOrientation_simplex]
  · rw [hc₀, Finsupp.single_eq_same, one_smul]
    exact intChainsLof_congr (cellGenerator_simplex ρ c₀) HEq.rfl
  · rw [PLCell.toFinsetFinsupp_fundamentalChain,
      PLCell.toFinsetFinsupp_stdSimplexOrientation_simplex,
      Finsupp.single_eq_of_ne' fun h' =>
        hc (AbstractSimplicialComplex.RealizationCell.ext (hc₀.trans h').symm),
      zero_smul]

end FundamentalChain

/-- The transport of orientations along the isomorphism `simplicialTriangulation.cellIso n` from
the standard simplex to itself is the identity. -/
theorem orientationEquiv_simplicialTriangulation_cellIso_apply (n : simplicial.{u}.ι)
    (s : (PLCell.simplex.{u} n.down).Idx) (h : (simplicialTriangulation.cellIso n).idxIso s = s)
    (z : (PLCell.simplex.{u} n.down).orientation s) :
    PLCell.Iso.orientationEquiv (simplicialTriangulation.cellIso n) h z = z :=
  LinearEquiv.congr_fun
    (PLCell.Iso.orientationEquiv_of_eq_id (simplicialTriangulation_cellIso n) h) z

/-- For an isomorphism of cells `e : P ⟶ Q` and an isomorphism `F` of their faces at `s` and at
`s' = e.idxIso s` that maps points as `e` does, transporting an orientation of the face along `F`
and reading it in `Q` is reading it in `P` and transporting it along `e`. -/
private theorem faceOrientationEquiv_orientationEquiv_of_val {P Q : PLCell.{u}} (e : P ⟶ Q)
    {s : P.Idx} {s' : Q.Idx} (hs : e.idxIso s = s') (F : P.face s ⟶ Q.face s')
    (hF : ∀ x, (F x).val = e x.val) (w : (P.face s).orientation ⊤) :
    Q.faceOrientationEquiv s' ⊤ (F.orientationEquiv (PLCell.Iso.idxIso F).map_top w) =
      e.orientationEquiv hs (P.faceOrientationEquiv s ⊤ w) := by
  subst hs
  obtain rfl : F = PLCell.Iso.face e s := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext ((hF x).trans (PLCell.Iso.face_apply_coe e s x).symm)
  exact PLCell.Iso.faceOrientationEquiv_orientationEquiv_face e s _ rfl w

namespace Triangulation

variable {Y : MFSet.{u}} (τ : Y.Triangulation) {X : Type v} [TopologicalSpace X]

/-- The map of a generator of the chains of `Y`, read on the triangulated cell of its index. -/
def generatorMap {n : ℕ} (g : Y.Generator X n) : C(τ.cell g.idx, X) :=
  g.map.comp ⟨_, map_continuous (ConcreteCategory.hom (inv (τ.cellIso g.idx)))⟩

/-- The map of a generator, read on the triangulated cell, takes the values of the map of the
generator. -/
theorem generatorMap_apply {n : ℕ} (g : Y.Generator X n) (x : τ.cell g.idx) :
    τ.generatorMap g x = g.map x := by
  rw [generatorMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact congrArg g.map (PLCell.PLTriangulation.inv_isoToPLCell_apply (τ.plTriangulation g.idx) x)

open scoped Classical in
/-- The map from the chains over `ℤ` of degree `n` of a triangulated MF-set to those of the
standard simplicial MF-set: the summand of a generator `g` goes to the fundamental simplicial chain
of the top stratum of the triangulated cell `τ.cell g.idx` along the map of `g`, with the
orientation transported along `τ.cellIso g.idx`. -/
def intChainsToSimplicial (n : ℕ) : Y.intChains X n →ₗ[ℤ] simplicial.{u}.intChains X n :=
  DirectSum.toModule ℤ (Y.Generator X n) _ fun g =>
    fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) ⊤
        ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top) ∘ₗ
      (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top).toLinearMap

/-- The map `intChainsToSimplicial` on the summand of a generator. -/
@[simp]
theorem intChainsToSimplicial_intChainsLof {n : ℕ} (g : Y.Generator X n)
    (z : (Y.cell g.idx).orientation ⊤) :
    τ.intChainsToSimplicial n (Y.intChainsLof g z) =
      fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) ⊤
        ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top)
        (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  classical
  rw [intChainsToSimplicial, intChainsLof_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- The inverse of `τ.cellIso i` keeps the strata. -/
private theorem idxIso_inv_cellIso (i : Y.ι) (s : (Y.cell i).Idx) :
    PLCell.Iso.idxIso (inv (τ.cellIso i)) s = s := by
  rw [PLCell.inv_idxIso, PLCell.PLTriangulation.isoToPLCell_idxIso, OrderIso.symm_refl]
  exact OrderIso.refl_apply (α := (Y.cell i).Idx) s

/-- Let `w` be an orientation of the stratum `s` of the triangulated cell `τ.cell i`, read as an
orientation of the face at `s`. Its transport along the face identification `τ.faceIso i s`
followed by the inverse of `τ.cellIso` is the transport along the face identification of `Y` of
the orientation of the face of `Y.cell i` at `s` read from the transport of `w` along the inverse
of `τ.cellIso i`. -/
private theorem orientationEquiv_faceIso_comp_inv_cellIso (i : Y.ι) (s : (Y.cell i).Idx)
    (w : (τ.cell i).orientation s) :
    PLCell.Iso.orientationEquiv (τ.faceIso i s ≫ inv (τ.cellIso (Y.faceIdx i s)))
        (PLCell.Iso.idxIso _).map_top (((τ.cell i).faceOrientationEquiv s ⊤).symm w) =
      (Y.faceIso i s).orientationEquiv (PLCell.Iso.idxIso _).map_top
        (((Y.cell i).faceOrientationEquiv s ⊤).symm
          ((inv (τ.cellIso i)).orientationEquiv (τ.idxIso_inv_cellIso i s) w)) := by
  have he : τ.faceIso i s ≫ inv (τ.cellIso (Y.faceIdx i s)) =
      (τ.plTriangulation i).toPLCellFaceIso s ≫ Y.faceIso i s := by
    rw [τ.faceIso_def, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [PLCell.Iso.orientationEquiv_congr he _ (PLCell.Iso.idxIso _).map_top,
    PLCell.Iso.orientationEquiv_comp _ _ (PLCell.Iso.idxIso _).map_top
      (PLCell.Iso.idxIso _).map_top, LinearEquiv.trans_apply]
  refine congrArg _ ((LinearEquiv.eq_symm_apply _).mpr ?_)
  refine (faceOrientationEquiv_orientationEquiv_of_val (inv (τ.cellIso i))
    (τ.idxIso_inv_cellIso i s) _ (fun x => by
      rw [PLCell.PLTriangulation.toPLCellFaceIso_apply_coe]
      exact (PLCell.PLTriangulation.inv_isoToPLCell_apply (τ.plTriangulation i) x.val).symm)
    _).trans ?_
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

/-- The orientation that the fundamental chain of the face of `τ.cell i` at a stratum `s` of
codimension one carries, transported along the face identification `τ.faceIso i s`, is the
transport along `τ.cellIso` of the face coefficient of `Y` at `s`. -/
private theorem orientationEquiv_faceIso_incidence (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (hsl : s < ⊤)
    (hs' : (τ.cell i).dim ⊤ = (τ.cell i).dim s + 1) (z : (Y.cell i).orientation ⊤) :
    (τ.faceIso i s).orientationEquiv (PLCell.Iso.idxIso _).map_top
        (((τ.cell i).faceOrientationEquiv s ⊤).symm ((τ.cell i).incidence hsl hs'
          ((τ.cellIso i).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (τ.cellIso (Y.faceIdx i s)).orientationEquiv (PLCell.Iso.idxIso _).map_top
        (Y.faceCoeff i s hs z) := by
  have he : τ.faceIso i s =
      (τ.faceIso i s ≫ inv (τ.cellIso (Y.faceIdx i s))) ≫ τ.cellIso (Y.faceIdx i s) := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [faceCoeff_apply i s hs hsl,
    PLCell.Iso.orientationEquiv_congr he _ (PLCell.Iso.idxIso _).map_top,
    PLCell.Iso.orientationEquiv_comp _ _ (PLCell.Iso.idxIso _).map_top
      (PLCell.Iso.idxIso _).map_top,
    LinearEquiv.trans_apply, τ.orientationEquiv_faceIso_comp_inv_cellIso,
    PLCell.Iso.orientationEquiv_incidence _ (τ.idxIso_inv_cellIso i s)
      (PLCell.Iso.idxIso _).map_top hsl hs' hsl hs,
    PLCell.Iso.orientationEquiv_inv _ (PLCell.Iso.idxIso _).map_top, LinearEquiv.symm_apply_apply]

/-- The map of the face of a generator at `s`, read on the triangulated cell of its index, after
the face identification `τ.faceIso`, is the map of the generator on the face at `s`. -/
private theorem generatorMap_face_comp_faceIso {n : ℕ} (g : Y.Generator X (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (τ.generatorMap (g.face s hs)).comp
        ⟨_, map_continuous (ConcreteCategory.hom (τ.faceIso g.idx s))⟩ =
      (τ.generatorMap g).comp ⟨Subtype.val, continuous_subtypeVal⟩ := by
  refine ContinuousMap.ext fun x => ?_
  -- Both sides are applications of continuous maps built with `ContinuousMap.mk`, whose cells
  -- `τ.cell (g.face s hs).idx` and `τ.cell (Y.faceIdx g.idx s)` agree only by unfolding.
  change τ.generatorMap (g.face s hs) (τ.faceIso g.idx s x) = τ.generatorMap g x.val
  refine (τ.generatorMap_apply _ _).trans ((Generator.face_map_apply g s hs _).trans ?_)
  refine (congrArg g.map ?_).trans (τ.generatorMap_apply g x.val).symm
  refine (congrArg (fun y => (inv (Y.faceIso g.idx s) y).val) (τ.faceIso_apply_coe g.idx s x)).trans
    ?_
  exact congrArg Subtype.val (IsIso.hom_inv_id_apply (Y.faceIso g.idx s) _)

/-- The image of the face of a generator `g` at a stratum `s` of codimension one, with its face
coefficient, is the fundamental simplicial chain of `s` along the map of `g`, with the incidence of
the orientation of the top stratum. -/
private theorem intChainsToSimplicial_face (hτ : τ.IsOrdered) {n : ℕ} (g : Y.Generator X (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    (hsl : s < ⊤) (hs' : (τ.cell g.idx).dim ⊤ = (τ.cell g.idx).dim s + 1)
    (hn : (τ.cell g.idx).dim s = n) (z : (Y.cell g.idx).orientation ⊤) :
    τ.intChainsToSimplicial n (Y.intChainsLof (g.face s hs) (Y.faceCoeff g.idx s hs z)) =
      fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) s hn
        ((τ.cell g.idx).incidence hsl hs'
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) := by
  refine (τ.intChainsToSimplicial_intChainsLof (g.face s hs) _).trans ?_
  refine (congrArg (fundamentalSimplicialChain _ _ _ _)
    (τ.orientationEquiv_faceIso_incidence g.idx s hs hsl hs' z).symm).trans ?_
  refine (fundamentalSimplicialChain_comp_iso (τ.faceIso g.idx s)
    (φ := (τ.vertexEquiv g.idx s).toEmbedding) (τ.realizes_faceIso g.idx s)
    (fun σ hσ => τ.isOrdered_def.mp hτ g.idx s (PLCell.subcomplex_le _ ⊤ hσ))
    (PLCell.Iso.idxIso _).map_top
    (τ.generatorMap (g.face s hs)) hn _ _).symm.trans ?_
  refine (congrArg (fun ρ => fundamentalSimplicialChain _ ρ ⊤ hn _)
    (τ.generatorMap_face_comp_faceIso g s hs)).trans ?_
  refine (fundamentalSimplicialChain_comp_val (P := τ.cell g.idx) s ⊤ (τ.generatorMap g) hn hn
    (((τ.cell g.idx).faceOrientationEquiv s ⊤).symm ((τ.cell g.idx).incidence hsl hs'
      ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)))).trans ?_
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

/-- **`intChainsToSimplicial` commutes with the differentials**, for an ordered triangulation. -/
theorem intDifferential_comp_intChainsToSimplicial (hτ : τ.IsOrdered) (n : ℕ) :
    simplicial.intDifferential X n ∘ₗ τ.intChainsToSimplicial (n + 1) =
      τ.intChainsToSimplicial n ∘ₗ Y.intDifferential X n := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  have hdim : (Y.cell g.idx).dim ⊤ = n + 1 := g.dim_top
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsToSimplicial_intChainsLof, intDifferential_fundamentalSimplicialChain,
    intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  let e : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} ≃
      {t : (τ.cell g.idx).Idx // t < ⊤ ∧ (τ.cell g.idx).dim t = n} :=
    { toFun := fun s => ⟨s.val,
        lt_top_iff_ne_top.mpr (by rintro h; have := s.prop; rw [h] at this; omega),
        by rw [PLCell.PLTriangulation.toPLCell_dim]; have := s.prop; omega⟩
      invFun := fun t => ⟨t.val, by
        have := t.prop.2; rw [PLCell.PLTriangulation.toPLCell_dim] at this; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (finsum_comp_equiv e).symm.trans (finsum_congr fun s => ?_)
  exact (τ.intChainsToSimplicial_face hτ g s.val s.prop _ _ _ z).symm

variable (X) in
/-- The map of complexes of chains over `ℤ` from a triangulated MF-set, with an ordered
triangulation, to the standard simplicial MF-set: in degree `n`, `intChainsToSimplicial`. -/
def intChainComplexToSimplicial (hτ : τ.IsOrdered) :
    Y.intChainComplex X ⟶ simplicial.{u}.intChainComplex X :=
  intChainComplexHom τ.intChainsToSimplicial (τ.intDifferential_comp_intChainsToSimplicial hτ)

/-- The map of complexes `intChainComplexToSimplicial` is, in degree `n`,
`intChainsToSimplicial`. -/
@[simp]
theorem intChainComplexToSimplicial_f (hτ : τ.IsOrdered) (n : ℕ) :
    (τ.intChainComplexToSimplicial X hτ).f n = ModuleCat.ofHom (τ.intChainsToSimplicial n) :=
  intChainComplexHom_f _ _ n

variable (R : Type w) [CommRing R]

variable (X) in
/-- **The chain map from the chains of a triangulated MF-set to the chains of the standard
simplicial MF-set**, for an ordered triangulation `τ` of `Y`, with coefficients in `R`: the
summand of a generator `(i, σ)` goes to the pushforward along `σ` of the fundamental singular
chain of the top stratum of the triangulated cell `τ.cell i`, with the orientation transported
along `τ.cellIso i`, each of whose singular simplices is read as a generator of the standard
simplicial MF-set (`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_f_chainsLof_tmul`).
It is the base change to `R` of `intChainComplexToSimplicial`. -/
def chainsToSimplicial (hτ : τ.IsOrdered) : Y.chains X R ⟶ simplicial.{u}.chains X R :=
  ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (τ.intChainComplexToSimplicial X hτ)

variable (X) in
/-- `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` unfolded. -/
theorem chainsToSimplicial_def (hτ : τ.IsOrdered) :
    τ.chainsToSimplicial X R hτ =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map
        (τ.intChainComplexToSimplicial X hτ) :=
  (rfl)

variable (X) in
/-- The chain map `chainsToSimplicial`, in degree `n`, is the base change of
`intChainsToSimplicial`. -/
@[simp]
theorem chainsToSimplicial_f (hτ : τ.IsOrdered) (n : ℕ) :
    (τ.chainsToSimplicial X R hτ).f n =
      ModuleCat.ofHom ((τ.intChainsToSimplicial (X := X) n).baseChange R) := by
  rw [chainsToSimplicial_def, Functor.mapHomologicalComplex_map_f,
    intChainComplexToSimplicial_f, ModuleCat.baseChange_map_ofHom]

/-- **`chainsToSimplicial` on the summand of a generator**: it sends `r ⊗ z` in the summand of a
generator `g` to `r` tensor the fundamental simplicial chain of the top stratum of
`τ.cell g.idx` along the map of `g`, of the transport of `z` along `τ.cellIso g.idx`. -/
theorem chainsToSimplicial_f_chainsLof_tmul (hτ : τ.IsOrdered) {n : ℕ} (g : Y.Generator X n)
    (r : R) (z : (Y.cell g.idx).orientation ⊤) :
    ((τ.chainsToSimplicial X R hτ).f n).hom (chainsLof R g (r ⊗ₜ z)) =
      r ⊗ₜ fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) ⊤
        ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top)
        (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  rw [chainsToSimplicial_f, ModuleCat.hom_ofHom, chainsLof_tmul, LinearMap.baseChange_tmul,
    intChainsToSimplicial_intChainsLof]

/-- **The chain map of the standard triangulation on the summand of a generator.** For the
standard triangulation of the standard simplicial MF-set, `intChainsToSimplicial` sends the summand
of a generator `g` on `z` to itself. -/
theorem intChainsToSimplicial_simplicialTriangulation_intChainsLof {n : ℕ}
    (g : simplicial.{u}.Generator X n) (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    simplicialTriangulation.intChainsToSimplicial n (simplicial.intChainsLof g z) =
      simplicial.intChainsLof g z := by
  obtain ⟨⟨k⟩, hk, σ⟩ := g
  obtain rfl : k = n := PLCell.simplex_dim_top.symm.trans hk
  rw [intChainsToSimplicial_intChainsLof, orientationEquiv_simplicialTriangulation_cellIso_apply]
  refine (LinearMap.congr_fun (fundamentalSimplicialChain_simplex_top _ _) z).trans ?_
  -- The map of the generator, read on the triangulated cell, is `σ`.
  have hσ : simplicialTriangulation.generatorMap ⟨⟨k⟩, hk, σ⟩ = σ :=
    ContinuousMap.ext fun x => simplicialTriangulation.generatorMap_apply _ x
  rw [hσ]

variable (X) in
/-- **The chain map of the standard triangulation is the identity**, in each degree over `ℤ`. -/
@[simp]
theorem intChainsToSimplicial_simplicialTriangulation (n : ℕ) :
    simplicialTriangulation.{u}.intChainsToSimplicial (X := X) n = LinearMap.id :=
  intChains_hom_ext fun g => LinearMap.ext fun z =>
    intChainsToSimplicial_simplicialTriangulation_intChainsLof g z

variable (X) in
/-- **The map of complexes of the standard triangulation is the identity** over `ℤ`. -/
@[simp]
theorem intChainComplexToSimplicial_simplicialTriangulation :
    simplicialTriangulation.{u}.intChainComplexToSimplicial X isOrdered_simplicialTriangulation =
      𝟙 _ := by
  ext n : 1
  rw [intChainComplexToSimplicial_f, intChainsToSimplicial_simplicialTriangulation,
    HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

variable (X) in
/-- **The chain map of the standard triangulation is the identity**: for the standard
triangulation of the standard simplicial MF-set, `chainsToSimplicial` is the identity of its
chains with coefficients in `R`. -/
@[simp]
theorem chainsToSimplicial_simplicialTriangulation :
    simplicialTriangulation.{u}.chainsToSimplicial X R isOrdered_simplicialTriangulation =
      𝟙 _ := by
  ext n : 1
  rw [chainsToSimplicial_f, intChainsToSimplicial_simplicialTriangulation, LinearMap.baseChange_id,
    HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

/-! ### The cylinder generator of a generator -/

section Cylinder

open PLCell.CylinderIdx
open TriangulationCylinderIdx (cyl zero one)

variable (hτ : τ.IsOrdered)

/-- The cylinder on the triangulated cell of a generator of degree `n` has a greatest stratum of
dimension `n + 1`. -/
theorem dim_top_cylinder_cell {n : ℕ} (g : Y.Generator X n) :
    ((triangulationCylinder τ hτ).cell (cyl g.idx)).dim ⊤ = n + 1 :=
  (PLCell.cylinder_dim_interval (X := τ.cell g.idx) ⊤).trans
    (congrArg (· + 1) ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top))

/-- The **cylinder generator** of a generator `g` of degree `n` of the chains of `Y`: the
generator of degree `n + 1` of the chains of the cylinder MF-set `triangulationCylinder τ hτ` with
the index `cyl g.idx` of the cylinder on the triangulated cell `τ.cell g.idx`, and the map of `g`
after the first projection of that cylinder.

It is `implicit_reducible`, so that its summand, the orientation module of the greatest stratum of
the cylinder, is seen as such wherever it is the type of an argument. -/
@[expose, implicit_reducible]
def cylinderGenerator {n : ℕ} (g : Y.Generator X n) :
    (triangulationCylinder τ hτ).Generator X (n + 1) where
  idx := cyl g.idx
  dim_top := τ.dim_top_cylinder_cell hτ g
  map := (τ.generatorMap g).comp ⟨fun p : (τ.cell g.idx).cylinder => p.1, continuous_fst⟩

/-- The index of the cylinder generator of `g` is the cylinder `cyl g.idx`. -/
@[simp]
theorem cylinderGenerator_idx {n : ℕ} (g : Y.Generator X n) :
    (τ.cylinderGenerator hτ g).idx = cyl g.idx :=
  (rfl)

/-- The map of the cylinder generator of `g` is the map of `g`, read on the triangulated cell,
after the first projection. -/
@[simp]
theorem cylinderGenerator_map_apply {n : ℕ} (g : Y.Generator X n) (p : (τ.cell g.idx).cylinder) :
    (τ.cylinderGenerator hτ g).map p = τ.generatorMap g p.1 :=
  (rfl)

/-- The face of the cylinder generator of `g` at the end `0`, the stratum `⊤ × {0}`, is the face
at the greatest stratum of the image of `g` under the inclusion `triangulationCylinderι₀` of the
end `0`. -/
theorem face_cylinderGenerator_atZero_top {n : ℕ} (g : Y.Generator X n)
    (hs : ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim
        (atZero ⊤ : (τ.cell g.idx).CylinderIdx) + 1) :
    (τ.cylinderGenerator hτ g).face (atZero ⊤) hs =
      (g.pushforward (triangulationCylinderι₀ τ hτ)).faceAt ⊤
        (g.pushforward (triangulationCylinderι₀ τ hτ)).dim_top :=
  -- Both faces have the index `zero (Y.faceIdx g.idx ⊤)`, by definition, and `x` is given the
  -- type of the cell of the face of `cyl g.idx`. The goal is not type-correct at the transparency
  -- of `rw`, since `x` is read in the cell of either index; so the face maps are unfolded by term
  -- steps with explicit arguments, and `rw` takes over once both sides are maps of `g`.
  Generator.ext rfl fun (x : (triangulationCylinder τ hτ).cell
      ((triangulationCylinder τ hτ).faceIdx (cyl g.idx) (atZero ⊤))) => by
    refine (Generator.face_map_apply (τ.cylinderGenerator hτ g) (atZero ⊤) hs x).trans ?_
    refine Eq.trans ?_ ((Generator.faceAt_map_apply (g.pushforward (triangulationCylinderι₀ τ hτ))
      ⊤ _ x).symm.trans (congrArg _ (CategoryTheory.id_apply x).symm))
    refine (congrArg (fun p => τ.generatorMap g p.1)
      (inv_triangulationCylinder_faceIso_cyl_atZero_apply_coe τ hτ g.idx ⊤ x)).trans ?_
    rw [PLCell.fst_cylinderAtZero, τ.generatorMap_apply, Generator.pushforward_map_apply,
      inv_triangulationCylinderι₀_iso_apply, τ.inv_faceIso_apply_coe,
      PLCell.PLTriangulation.isoToPLCell_apply]
    -- The face identification of `zero g.idx` at `⊤` is `Y.faceIso g.idx ⊤`
    -- (`triangulationCylinder_faceIso_zero`, which holds by `rfl`), but `rw` cannot use it: `x`
    -- lies in the cell of the face of `cyl g.idx`, so the motive is not type-correct.
    rfl

/-- The coefficient of the face of the cylinder `cyl i` at the end `0`, on the orientation
`w × [0, 1]` given by `PLCell.orientationCylinderInterval ⊤`, for `w` the transport of an
orientation `z` of `Y.cell i` along `τ.cellIso i`, is `(-1) ^ (d + 1)` times the transport of `z`
to the face of the copy `zero i` of `Y.cell i` at its greatest stratum, where `d` is the dimension
of `Y.cell i`. -/
theorem faceCoeff_cyl_atZero_top (i : Y.ι)
    (hs : ((triangulationCylinder τ hτ).cell (cyl i)).dim ⊤ =
      ((triangulationCylinder τ hτ).cell (cyl i)).dim (atZero ⊤ : (τ.cell i).CylinderIdx) + 1)
    (z : (Y.cell i).orientation ⊤) :
    (triangulationCylinder τ hτ).faceCoeff (cyl i) (atZero ⊤) hs
        ((τ.cell i).orientationCylinderInterval ⊤
          ((τ.cellIso i).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) =
      (-1 : ℤ) ^ ((Y.cell i).dim ⊤ + 1) •
        (triangulationCylinder τ hτ).faceOrientationEquiv (zero i) ⊤ z := by
  have hsl : (atZero ⊤ : (τ.cell i).CylinderIdx) < interval ⊤ :=
    atZero_lt_interval_iff.mpr le_rfl
  refine (faceCoeff_apply (Y := triangulationCylinder τ hτ) (cyl i) _ hs hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (triangulationCylinder_faceIso_cyl_atZero τ hτ i ⊤) _ (PLCell.Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_comp _ _ (OrderIso.map_top _)
    (PLCell.Iso.idxIso _).map_top _) _).trans ?_
  refine (congrArg _ (PLCell.orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero _ _ _)).trans
    ?_
  refine (LinearEquiv.map_smul _ _ _).trans ?_
  refine congrArg₂ (· • ·) (congrArg (fun d => (-1 : ℤ) ^ (d + 1))
    (PLCell.PLTriangulation.toPLCell_dim _ ⊤)) ((τ.orientationEquiv_faceIso_comp_inv_cellIso i ⊤
      _).trans ?_)
  -- The cell of `zero i` and its face identification at `⊤` are `Y.cell i` and `Y.faceIso i ⊤`
  -- by definition (`triangulationCylinder_faceIso_zero` holds by `rfl`), and the two sides of the
  -- goal are not type-correct otherwise; so the transport is matched up to unfolding.
  refine Eq.trans ?_
    (faceOrientationEquiv_apply (Y := triangulationCylinder τ hτ) (zero i) ⊤ z).symm
  refine congrArg _ (congrArg _ ?_)
  rw [PLCell.Iso.orientationEquiv_inv _ (PLCell.Iso.idxIso _).map_top, LinearEquiv.symm_apply_apply]

/-- **The face of the cylinder generator at the end `0`.** The face of the cylinder generator of a
generator `g` of degree `n` at the stratum `⊤ × {0}` of the cylinder, on the coefficient of that
face applied to the orientation `w × [0, 1]`, for `w` the transport of `z` along
`τ.cellIso g.idx`, is `(-1) ^ (n + 1)` times the image of `g` under the inclusion
`triangulationCylinderι₀` of the end `0`, on `z`. -/
theorem intChainsLof_face_cylinderGenerator_atZero_top {n : ℕ} (g : Y.Generator X n)
    (hs : ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim
        (atZero ⊤ : (τ.cell g.idx).CylinderIdx) + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    (triangulationCylinder τ hτ).intChainsLof ((τ.cylinderGenerator hτ g).face (atZero ⊤) hs)
        ((triangulationCylinder τ hτ).faceCoeff (τ.cylinderGenerator hτ g).idx (atZero ⊤) hs
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ (n + 1) • (triangulationCylinder τ hτ).intChainsLof
        (g.pushforward (triangulationCylinderι₀ τ hτ))
        (PLCell.Iso.orientationEquiv ((triangulationCylinderι₀ τ hτ).iso g.idx)
          (PLCell.Iso.idxIso _).map_top z) := by
  refine (intChainsLof_congr (τ.face_cylinderGenerator_atZero_top hτ g hs) HEq.rfl).trans ?_
  refine (congrArg _ (τ.faceCoeff_cyl_atZero_top hτ g.idx hs z)).trans ?_
  refine (map_zsmul _ _ _).trans ?_
  exact congrArg₂ (· • ·) (by rw [g.dim_top])
    ((intChainsLof_faceAt_top (g.pushforward (triangulationCylinderι₀ τ hτ)) _ z).trans
      (congrArg _ (orientationEquiv_triangulationCylinderι₀_iso_apply τ hτ g.idx ⊤ _ z).symm))

/-- The face of the cylinder generator of a generator `g` of degree `n + 1` at the stratum
`s × Δ¹` of the cylinder, for a stratum `s` of codimension one of the cell of `g`, is the cylinder
generator of the face of `g` at `s`. -/
theorem face_cylinderGenerator_interval {n : ℕ} (g : Y.Generator X (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (τ.cylinderGenerator hτ g).face (interval s)
        (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs) =
      τ.cylinderGenerator hτ (g.face s hs) :=
  -- Both generators have the index `cyl (Y.faceIdx g.idx s)`, by definition. The point `x` lies
  -- in the cell of either index, and the face of a cell is a subtype only by unfolding, so the
  -- goal is not type-correct at the transparency of `rw`; each step is applied as a term.
  Generator.ext rfl fun x => by
    refine (Generator.face_map_apply (τ.cylinderGenerator hτ g) (interval s) _ x).trans ?_
    refine (cylinderGenerator_map_apply τ hτ g _).trans ?_
    refine (congrArg (τ.generatorMap g)
      (inv_triangulationCylinder_faceIso_cyl_interval_apply_coe_fst τ hτ g.idx s x)).trans ?_
    refine Eq.trans ?_ (congrArg (τ.cylinderGenerator hτ (g.face s hs)).map
      ((PLCell.eqToHom_apply _ x).trans (cast_eq _ x))).symm
    refine Eq.trans ?_ (cylinderGenerator_map_apply τ hτ (g.face s hs) _).symm
    have h := ContinuousMap.congr_fun (τ.generatorMap_face_comp_faceIso g s hs)
      (inv (τ.faceIso g.idx s) x.1)
    -- `h` applies continuous maps built with `ContinuousMap.mk`, whose cells agree with those
    -- of the goal only by unfolding, so it is used as a term.
    exact ((congrArg (τ.generatorMap (g.face s hs))
      (IsIso.inv_hom_id_apply (τ.faceIso g.idx s) x.1)).symm.trans h).symm

/-- The coefficient of the face of the cylinder `cyl i` at `s × Δ¹`, for a stratum `s` of
codimension one of `Y.cell i`, on the orientation `w × [0, 1]` given by
`PLCell.orientationCylinderInterval ⊤`, for `w` the transport of an orientation `z` of `Y.cell i`
along `τ.cellIso i`, is `w' × [0, 1]`, for `w'` the transport along `τ.cellIso` of the coefficient
of the face of `Y.cell i` at `s` applied to `z`. There is no sign. -/
theorem faceCoeff_cyl_interval (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (z : (Y.cell i).orientation ⊤) :
    (triangulationCylinder τ hτ).faceCoeff (cyl i) (interval s)
        (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell i) hs)
        ((τ.cell i).orientationCylinderInterval ⊤
          ((τ.cellIso i).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) =
      (τ.cell (Y.faceIdx i s)).orientationCylinderInterval ⊤
        ((τ.cellIso (Y.faceIdx i s)).orientationEquiv (PLCell.Iso.idxIso _).map_top
          (Y.faceCoeff i s hs z)) := by
  have hslt : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  have hsl : (interval s : (τ.cell i).CylinderIdx) < interval ⊤ :=
    interval_lt_interval_iff.mpr hslt
  have hS : (PLCell.Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s)
      (τ.realizes_faceIso i s)).idxIso (interval ⊤) =
      (interval ⊤ : (τ.cell (Y.faceIdx i s)).CylinderIdx) :=
    (PLCell.Iso.cylinder_idxIso_interval _ _ _ ⊤).trans (congrArg interval (OrderIso.map_top _))
  have hR : PLCell.Iso.idxIso (PLCell.cylinderFaceIntervalIso (τ.cell i) s ≫
      PLCell.Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)) ⊤ =
      (interval ⊤ : (τ.cell (Y.faceIdx i s)).CylinderIdx) := by
    rw [PLCell.comp_idxIso, OrderIso.trans_apply, PLCell.cylinderFaceIntervalIso_idxIso_top, hS]
  refine (faceCoeff_apply (Y := triangulationCylinder τ hτ) (cyl i) _ _ hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (triangulationCylinder_faceIso_cyl_interval τ hτ i s) _ hR) _).trans ?_
  -- The strata of the cell of `cyl i` are those of the cylinder on `τ.cell i` only by unfolding,
  -- so the goal is not type-correct at the transparency of `rw`; hence `erw`.
  erw [PLCell.Iso.orientationEquiv_comp _ _ PLCell.cylinderFaceIntervalIso_idxIso_top hS,
    LinearEquiv.trans_apply, PLCell.orientationEquiv_cylinderFaceIntervalIso_incidence_cylinder,
    PLCell.Iso.orientationEquiv_cylinder_orientationCylinderInterval _ _ _ (OrderIso.map_top _),
    τ.orientationEquiv_faceIso_incidence i s hs hslt]

/-- **The face of the cylinder generator along the interval.** For a generator `g` of degree
`n + 1` and a stratum `s` of codimension one of its cell, the face of the cylinder generator of `g`
at the stratum `s × Δ¹` of the cylinder, on the coefficient of that face applied to the
orientation `w × [0, 1]`, for `w` the transport of `z` along `τ.cellIso g.idx`, is the cylinder
generator of the face of `g` at `s`, on the orientation `w' × [0, 1]`, for `w'` the transport
along `τ.cellIso` of the coefficient of that face of `g` on `z`. There is no sign. -/
theorem intChainsLof_face_cylinderGenerator_interval {n : ℕ} (g : Y.Generator X (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    (triangulationCylinder τ hτ).intChainsLof
        ((τ.cylinderGenerator hτ g).face (interval s)
          (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs))
        ((triangulationCylinder τ hτ).faceCoeff (τ.cylinderGenerator hτ g).idx (interval s)
          (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs)
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (triangulationCylinder τ hτ).intChainsLof (τ.cylinderGenerator hτ (g.face s hs))
        ((τ.cell (Y.faceIdx g.idx s)).orientationCylinderInterval ⊤
          ((τ.cellIso (Y.faceIdx g.idx s)).orientationEquiv (PLCell.Iso.idxIso _).map_top
            (Y.faceCoeff g.idx s hs z))) :=
  (intChainsLof_congr (τ.face_cylinderGenerator_interval hτ g s hs) HEq.rfl).trans
    (congrArg _ (τ.faceCoeff_cyl_interval hτ g.idx s hs z))

/-- The face of the cylinder generator of a generator `g` of degree `n` at the stratum `c × {1}`,
for a cell `c` of dimension `n` of the triangulating complex of `τ.cell g.idx`, is the image under
the inclusion `triangulationCylinderι₁` of the end `1` of the generator `cellGenerator` of `c`
along the map of `g`. -/
theorem face_cylinderGenerator_atOne {n : ℕ} (g : Y.Generator X n)
    (c : AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
    (hs : ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim
        (atOne c.val : (τ.cell g.idx).CylinderIdx) + 1) :
    (τ.cylinderGenerator hτ g).face (atOne c.val) hs =
      (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c).pushforward
        (triangulationCylinderι₁ τ hτ) :=
  -- The two indices are `one (c.card - 1)` and `one n`, equal since `c` has `n + 1` vertices. The
  -- point `x` is read in the face of `cyl g.idx` at `c × {1}`. The goal is not type-correct at the
  -- transparency of `rw`, since the cell of the face is the standard simplex only by unfolding;
  -- so the steps are terms, and `h` computes the right side on the standard `n`-simplex.
  Generator.ext (congrArg one (by have := c.prop; rw [cellGenerator_idx]; dsimp only; omega))
    fun (x : (triangulationCylinder τ hτ).cell
        ((triangulationCylinder τ hτ).faceIdx (cyl g.idx) (atOne c.val))) => by
      have hc : Fintype.card c.val.val = n + 1 := (Fintype.card_coe _).trans c.prop
      have h (y : PLCell.simplex.{u} n) :
          ((cellGenerator (τ.cell g.idx) (τ.generatorMap g) c).pushforward
            (triangulationCylinderι₁ τ hτ)).map y = τ.generatorMap g
              (inv (PLCell.cylinderFaceAtOneIso c.val)
                (inv (PLCell.stdSimplexIsoSimplex hc) y)).val.1 := by
        refine (Generator.pushforward_map_apply (triangulationCylinderι₁ τ hτ)
          (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c) y).trans ?_
        refine (congrArg (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c).map
          (inv_triangulationCylinderι₁_iso_apply τ hτ _ y)).trans ?_
        rw [cellGenerator_map_apply_eq_fst, IsIso.inv_comp, CategoryTheory.comp_apply]
      refine (Generator.face_map_apply (τ.cylinderGenerator hτ g) (atOne c.val) hs x).trans ?_
      refine (congrArg (fun p => τ.generatorMap g p.1)
        (inv_triangulationCylinder_faceIso_cyl_atOne_apply_coe τ hτ g.idx c.val x)).trans ?_
      refine Eq.trans ?_ (h _).symm
      exact congrArg (fun y => τ.generatorMap g (inv (PLCell.cylinderFaceAtOneIso c.val) y).val.1)
        (PLCell.inv_stdSimplexIsoSimplex_apply_eqToHom _ (by have := c.prop; omega) hc x)

/-- The coefficient of the face of the cylinder generator of `g` at the stratum `σ × {1}`, on the
orientation `w × [0, 1]` given by `PLCell.orientationCylinderInterval ⊤`, is `(-1) ^ d` times the
coefficient of `σ` in `w`, read as a chain of the triangulating complex, times the standard
orientation of the standard simplex of dimension `σ.card - 1`, where `d` is the dimension of
`τ.cell g.idx`. -/
theorem faceCoeff_cylinderGenerator_atOne {n : ℕ} (g : Y.Generator X n)
    (σ : TauCeti.SetLike.Face (τ.cell g.idx).triangulation.K)
    (hs : ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim
        (atOne σ : (τ.cell g.idx).CylinderIdx) + 1)
    (w : (τ.cell g.idx).orientation ⊤) :
    (triangulationCylinder τ hτ).faceCoeff (τ.cylinderGenerator hτ g).idx (atOne σ) hs
        ((τ.cell g.idx).orientationCylinderInterval ⊤ w) =
      ((-1 : ℤ) ^ (τ.cell g.idx).dim ⊤ *
          OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell g.idx).dim ⊤) w.val σ.val) •
        (PLCell.stdSimplexOrientation ⊤ :
          (PLCell.simplex.{u} (σ.val.card - 1)).orientation ⊤) := by
  have hsl : (atOne σ : (τ.cell g.idx).CylinderIdx) < interval ⊤ :=
    atOne_lt_interval_iff.mpr (by rw [PLCell.subcomplex_top]; exact σ.prop)
  refine (faceCoeff_apply (Y := triangulationCylinder τ hτ) _ _ hs hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    ((triangulationCylinder_faceIso_cyl_atOne τ hτ g.idx σ).trans
      (congrArg (PLCell.cylinderFaceAtOneIso σ ≫ ·) (PLCell.stdSimplexIsoSimplex_def _)))
    _ (PLCell.Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_comp _ _ (PLCell.Iso.idxIso _).map_top
    (PLCell.Iso.idxIso _).map_top _) _).trans ?_
  rw [LinearEquiv.trans_apply]
  -- The incidence and the transport of orientations to the face are those of the cylinder on
  -- `τ.cell g.idx`, the cell of `cyl g.idx` by definition; they are restated on the cylinder
  -- before the incidence at `σ × {1}` is rewritten, since checking the rewritten goal against the
  -- cell of the cylinder MF-set directly does not terminate within the default limits.
  have h1 : ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).incidence hsl hs
      ((τ.cell g.idx).orientationCylinderInterval ⊤ w) =
      (τ.cell g.idx).cylinder.incidence hsl hs ((τ.cell g.idx).orientationCylinderInterval ⊤ w) :=
    rfl
  have h2 : ∀ x, (((triangulationCylinder τ hτ).cell
      (τ.cylinderGenerator hτ g).idx).faceOrientationEquiv (atOne σ) ⊤).symm x =
        ((τ.cell g.idx).cylinder.faceOrientationEquiv (atOne σ) ⊤).symm x :=
    fun _ => rfl
  erw [h1, h2]
  rw [PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne (X := τ.cell g.idx) hsl hs w]
  -- The vertices of `σ` form a nonempty type, which instance search does not find.
  have := AbstractSimplicialComplex.instNonemptyCoeSortFace _ σ
  refine (LinearEquiv.map_smul _ _ _).trans ?_
  rw [PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation]

/-- The face of the cylinder generator of a generator `g` of degree `n` at the stratum `c × {1}`,
for a cell `c` of dimension `n` of the triangulating complex of `τ.cell g.idx`, on the
coefficient of that face applied to `w × [0, 1]`, is `(-1) ^ n` times the coefficient of `c` in
`w` times the image under the inclusion `triangulationCylinderι₁` of the end `1` of the standard
generator of the summand of `cellGenerator` of `c` along the map of `g`. -/
theorem intChainsLof_face_cylinderGenerator_atOne {n : ℕ} (g : Y.Generator X n)
    (c : AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
    (hs : ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder τ hτ).cell (τ.cylinderGenerator hτ g).idx).dim
        (atOne c.val : (τ.cell g.idx).CylinderIdx) + 1)
    (w : (τ.cell g.idx).orientation ⊤) :
    (triangulationCylinder τ hτ).intChainsLof ((τ.cylinderGenerator hτ g).face (atOne c.val) hs)
        ((triangulationCylinder τ hτ).faceCoeff (τ.cylinderGenerator hτ g).idx (atOne c.val) hs
          ((τ.cell g.idx).orientationCylinderInterval ⊤ w)) =
      ((-1 : ℤ) ^ n * OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell g.idx).dim ⊤) w.val
          c.val.val) •
        intChainsPushforward (triangulationCylinderι₁ τ hτ) n
          (simplicial.intChainsLof (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c)
            (PLCell.stdSimplexOrientation ⊤)) := by
  have hn : (τ.cell g.idx).dim ⊤ = n := (PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top
  rw [τ.faceCoeff_cylinderGenerator_atOne hτ g c.val hs w]
  refine (map_zsmul _ _ _).trans ?_
  rw [intChainsPushforward_intChainsLof,
    show ((-1 : ℤ) ^ (τ.cell g.idx).dim ⊤) = (-1) ^ n by rw [hn]]
  refine congrArg (_ • ·) ?_
  -- The standard orientations of the standard simplices of dimensions `c.card - 1` and `n` are
  -- heterogeneously equal, as `c` has `n + 1` vertices.
  exact (intChainsLof_congr (τ.face_cylinderGenerator_atOne hτ g c hs)
    (congr_arg_heq (fun k => (PLCell.stdSimplexOrientation ⊤ :
      (PLCell.simplex.{u} k).orientation ⊤))
      (by have := c.prop; rw [cellGenerator_idx]; dsimp only; omega))).trans
    (congrArg _ (orientationEquiv_triangulationCylinderι₁_iso_apply τ hτ _ _ _ _).symm)

/-- **The faces of the cylinder generator at the end `1`.** For a generator `g` of degree `n` and
an orientation `z` of its cell, the sum, over the strata `σ × {1}` of codimension one of the
cylinder on `τ.cell g.idx`, of the faces of the cylinder generator of `g` at `σ × {1}`, on the
coefficients of those faces applied to `w × [0, 1]` for `w` the transport of `z` along
`τ.cellIso g.idx`, is `(-1) ^ n` times the image under the map of chains induced by the inclusion
`triangulationCylinderι₁` of the end `1` of the image of `g` on `z` under `intChainsToSimplicial`.
The strata of codimension one at the end `1` are those of the cells `σ` of the triangulating
complex with `n + 1` vertices, which index the terms of the fundamental simplicial chain
(`SymplecticGeometry.MFSet.fundamentalSimplicialChain_eq_finsum`). -/
theorem finsum_intChainsLof_face_cylinderGenerator_atOne {n : ℕ} (g : Y.Generator X n)
    (z : (Y.cell g.idx).orientation ⊤) :
    ∑ᶠ σ : {σ : TauCeti.SetLike.Face (τ.cell g.idx).triangulation.K //
        (τ.cell g.idx).cylinder.dim ⊤ =
          (τ.cell g.idx).cylinder.dim (atOne σ : (τ.cell g.idx).CylinderIdx) + 1},
      (triangulationCylinder τ hτ).intChainsLof
        ((τ.cylinderGenerator hτ g).face (atOne σ.val) σ.prop)
        ((triangulationCylinder τ hτ).faceCoeff (τ.cylinderGenerator hτ g).idx (atOne σ.val)
          σ.prop ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ n • intChainsPushforward (triangulationCylinderι₁ τ hτ) n
        (τ.intChainsToSimplicial n (Y.intChainsLof g z)) := by
  have hn : (τ.cell g.idx).dim ⊤ = n := (PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top
  let e := (τ.cell g.idx).codimOneAtOneCylinderEquiv.trans
    (Equiv.subtypeEquivRight fun σ => by rw [hn] :
      AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K
          ((τ.cell g.idx).dim ⊤) ≃
        AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
  rw [intChainsToSimplicial_intChainsLof, fundamentalSimplicialChain_eq_finsum,
    map_finsum _ (Set.toFinite _), smul_finsum' _ (Set.toFinite _), ← finsum_comp_equiv e]
  refine finsum_congr fun σ => ?_
  refine (τ.intChainsLof_face_cylinderGenerator_atOne hτ g (e σ) σ.prop _).trans ?_
  rw [map_zsmul, smul_smul, PLCell.toFinsetFinsupp_fundamentalChain]

/-! ### The cylinder map and its boundary -/

variable (X) in
open scoped Classical in
/-- The **cylinder map** of chains over `ℤ`, from degree `n` of a triangulated MF-set to degree
`n + 1` of its cylinder MF-set `triangulationCylinder τ hτ`: it sends the summand of a generator
`g` to that of its cylinder generator, through the transport of orientations along
`τ.cellIso g.idx` followed by `PLCell.orientationCylinderInterval ⊤`, `w ↦ w × [0, 1]`. -/
def intChainsCylinder (n : ℕ) :
    Y.intChains X n →ₗ[ℤ] (triangulationCylinder τ hτ).intChains X (n + 1) :=
  DirectSum.toModule ℤ (Y.Generator X n) _ fun g =>
    (triangulationCylinder τ hτ).intChainsLof (τ.cylinderGenerator hτ g) ∘ₗ
      ((τ.cell g.idx).orientationCylinderInterval ⊤).toLinearMap ∘ₗ
      ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top).toLinearMap

variable (X) in
open scoped Classical in
/-- The cylinder map is the map out of the direct sum that sends the summand of each generator `g`
to that of its cylinder generator, through the transport of orientations along `τ.cellIso g.idx`
followed by `PLCell.orientationCylinderInterval ⊤`. -/
theorem intChainsCylinder_def (n : ℕ) :
    τ.intChainsCylinder X hτ n =
      DirectSum.toModule ℤ (Y.Generator X n) _ fun g =>
        (triangulationCylinder τ hτ).intChainsLof (τ.cylinderGenerator hτ g) ∘ₗ
          ((τ.cell g.idx).orientationCylinderInterval ⊤).toLinearMap ∘ₗ
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top).toLinearMap :=
  (rfl)

/-- The cylinder map on the summand of a generator `g`: the summand of its cylinder generator, on
the orientation `w × [0, 1]`, for `w` the transport of `z` along `τ.cellIso g.idx`. -/
@[simp]
theorem intChainsCylinder_intChainsLof {n : ℕ} (g : Y.Generator X n)
    (z : (Y.cell g.idx).orientation ⊤) :
    τ.intChainsCylinder X hτ n (Y.intChainsLof g z) =
      (triangulationCylinder τ hτ).intChainsLof (τ.cylinderGenerator hτ g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) := by
  classical
  rw [intChainsCylinder_def, intChainsLof_def, DirectSum.toModule_lof]
  -- The summand of the cylinder generator is the orientation module of `interval ⊤` only up to
  -- unfolding the cylinder MF-set, so `LinearMap.comp_apply` is applied as a term.
  exact LinearMap.comp_apply ..

/-- The boundary of the cylinder generator of a generator `g` of degree `n`, on the orientation
`w × [0, 1]` for `w` the transport of `z` along `τ.cellIso g.idx`: `(-1) ^ n` times the
difference of the image under `triangulationCylinderι₁` of the image of `g` on `z` under
`intChainsToSimplicial` and the image of `g` on `z` under `triangulationCylinderι₀`, plus the sum,
over the strata `s` of codimension one of the cell of `g`, of the faces of the cylinder generator
at `s × Δ¹` on the coefficients of those faces. -/
theorem intDifferential_intChainsLof_cylinderGenerator {n : ℕ} (g : Y.Generator X n)
    (z : (Y.cell g.idx).orientation ⊤) :
    (triangulationCylinder τ hτ).intDifferential X n
        ((triangulationCylinder τ hτ).intChainsLof (τ.cylinderGenerator hτ g)
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ n • (intChainsPushforward (triangulationCylinderι₁ τ hτ) n
          (τ.intChainsToSimplicial n (Y.intChainsLof g z)) -
        intChainsPushforward (triangulationCylinderι₀ τ hτ) n (Y.intChainsLof g z)) +
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        (triangulationCylinder τ hτ).intChainsLof
          ((τ.cylinderGenerator hτ g).face (interval s.val)
            (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) s.property))
          ((triangulationCylinder τ hτ).faceCoeff (τ.cylinderGenerator hτ g).idx (interval s.val)
            (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) s.property)
            ((τ.cell g.idx).orientationCylinderInterval ⊤
              ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) := by
  refine (intDifferential_intChainsLof _ _).trans
    ((PLCell.finsum_codimOne_cylinder (τ.cell g.idx) _).trans ?_)
  refine congrArg₂ (· + ·) ?_ rfl
  refine (congrArg₂ (· + ·) (τ.intChainsLof_face_cylinderGenerator_atZero_top hτ g _ z)
    (τ.finsum_intChainsLof_face_cylinderGenerator_atOne hτ g z)).trans ?_
  rw [intChainsPushforward_intChainsLof (triangulationCylinderι₀ τ hτ), pow_succ, mul_neg_one,
    neg_smul, smul_sub]
  abel

variable (X) in
/-- **The boundary of the cylinder map in degree `0`.** The differential of the cylinder MF-set
after the cylinder map, from the chains of degree `0` of `Y`, is the difference of
`intChainsToSimplicial` followed by the map of chains induced by `triangulationCylinderι₁` and the
map of chains induced by `triangulationCylinderι₀`: `∂ ∘ P = ι₁ ∘ T - ι₀`. -/
theorem intDifferential_comp_intChainsCylinder_zero :
    (triangulationCylinder τ hτ).intDifferential X 0 ∘ₗ τ.intChainsCylinder X hτ 0 =
      intChainsPushforward (triangulationCylinderι₁ τ hτ) 0 ∘ₗ τ.intChainsToSimplicial 0 -
        intChainsPushforward (triangulationCylinderι₀ τ hτ) 0 := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  have hn : (Y.cell g.idx).dim ⊤ = 0 := g.dim_top
  -- A cell of dimension `0` has no stratum of codimension one.
  have : IsEmpty {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} :=
    ⟨fun s => by have := s.property; omega⟩
  simp only [LinearMap.comp_apply, LinearMap.sub_apply]
  rw [intChainsCylinder_intChainsLof, intDifferential_intChainsLof_cylinderGenerator, pow_zero,
    one_smul, finsum_of_isEmpty, add_zero]

/-- The boundary of the cylinder map in degree `0`, on a chain `x`:
`∂ (P x) = ι₁ (T x) - ι₀ x`. -/
theorem intDifferential_intChainsCylinder_zero (x : Y.intChains X 0) :
    (triangulationCylinder τ hτ).intDifferential X 0 (τ.intChainsCylinder X hτ 0 x) =
      intChainsPushforward (triangulationCylinderι₁ τ hτ) 0 (τ.intChainsToSimplicial 0 x) -
        intChainsPushforward (triangulationCylinderι₀ τ hτ) 0 x :=
  LinearMap.congr_fun (τ.intDifferential_comp_intChainsCylinder_zero X hτ) x

variable (X) in
/-- **The boundary of the cylinder map.** The differential of the cylinder MF-set after the
cylinder map, from the chains of degree `n + 1` of `Y`, is `(-1) ^ (n + 1)` times the difference
of `intChainsToSimplicial` followed by the map of chains induced by `triangulationCylinderι₁` and
the map of chains induced by `triangulationCylinderι₀`, plus the cylinder map after the
differential: `∂ ∘ P = (-1) ^ (n + 1) • (ι₁ ∘ T - ι₀) + P ∘ ∂`. -/
theorem intDifferential_comp_intChainsCylinder (n : ℕ) :
    (triangulationCylinder τ hτ).intDifferential X (n + 1) ∘ₗ τ.intChainsCylinder X hτ (n + 1) =
      (-1 : ℤ) ^ (n + 1) •
          (intChainsPushforward (triangulationCylinderι₁ τ hτ) (n + 1) ∘ₗ
              τ.intChainsToSimplicial (n + 1) -
            intChainsPushforward (triangulationCylinderι₀ τ hτ) (n + 1)) +
        τ.intChainsCylinder X hτ n ∘ₗ Y.intDifferential X n := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply]
  rw [intChainsCylinder_intChainsLof, intDifferential_intChainsLof_cylinderGenerator,
    intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  refine congrArg _ (finsum_congr fun s => ?_)
  exact (τ.intChainsLof_face_cylinderGenerator_interval hτ g s.val s.property z).trans
    (τ.intChainsCylinder_intChainsLof hτ _ _).symm

/-- The boundary of the cylinder map, on a chain `x` of degree `n + 1`:
`∂ (P x) = (-1) ^ (n + 1) (ι₁ (T x) - ι₀ x) + P (∂ x)`. -/
theorem intDifferential_intChainsCylinder {n : ℕ} (x : Y.intChains X (n + 1)) :
    (triangulationCylinder τ hτ).intDifferential X (n + 1) (τ.intChainsCylinder X hτ (n + 1) x) =
      (-1 : ℤ) ^ (n + 1) •
          (intChainsPushforward (triangulationCylinderι₁ τ hτ) (n + 1)
              (τ.intChainsToSimplicial (n + 1) x) -
            intChainsPushforward (triangulationCylinderι₀ τ hτ) (n + 1) x) +
        τ.intChainsCylinder X hτ n (Y.intDifferential X n x) :=
  LinearMap.congr_fun (τ.intDifferential_comp_intChainsCylinder X hτ n) x

/-! ### The cylinder homotopy -/

variable (X) in
/-- **The cylinder homotopy over `ℤ`.** For an ordered triangulation `τ` of `Y`, the chain
homotopy, on the chains over `ℤ` of `Y`, from `intChainComplexToSimplicial` followed by the
pushforward along the inclusion `triangulationCylinderι₁` of the end `1` of the cylinder MF-set,
to the pushforward along the inclusion `triangulationCylinderι₀` of the end `0`. From degree `n`
to degree `n + 1` it is `(-1) ^ n` times the cylinder map
`SymplecticGeometry.MFSet.Triangulation.intChainsCylinder`. -/
def intChainComplexCylinderHomotopy :
    Homotopy (τ.intChainComplexToSimplicial X hτ ≫
        intChainComplexPushforward X (triangulationCylinderι₁ τ hτ))
      (intChainComplexPushforward X (triangulationCylinderι₀ τ hτ)) :=
  Homotopy.equivSubZero.symm <|
    Homotopy.mkChainComplex _
      (fun n => ModuleCat.ofHom ((-1 : ℤ) ^ n • τ.intChainsCylinder X hτ n))
      (by
        rw [intChainComplex_d, HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f,
          intChainComplexToSimplicial_f, intChainComplexPushforward_f,
          intChainComplexPushforward_f]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.sub_apply, LinearMap.comp_apply, pow_zero, one_smul,
          intDifferential_intChainsCylinder_zero])
      (fun n => by
        rw [intChainComplex_d, intChainComplex_d, HomologicalComplex.sub_f_apply,
          HomologicalComplex.comp_f, intChainComplexToSimplicial_f, intChainComplexPushforward_f,
          intChainComplexPushforward_f]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        simp only [ModuleCat.hom_sub, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.map_smul, intDifferential_intChainsCylinder]
        rw [smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
          pow_succ, mul_neg_one]
        module)

variable (X) in
/-- The cylinder homotopy over `ℤ` from degree `n` to degree `n + 1` is `(-1) ^ n` times the
cylinder map. -/
theorem intChainComplexCylinderHomotopy_hom (n : ℕ) :
    (τ.intChainComplexCylinderHomotopy X hτ).hom n (n + 1) =
      ModuleCat.ofHom ((-1 : ℤ) ^ n • τ.intChainsCylinder X hτ n) := by
  simp only [intChainComplexCylinderHomotopy, Homotopy.equivSubZero, Equiv.coe_fn_symm_mk,
    Homotopy.mkChainComplex_hom_succ]

/-- The cylinder homotopy over `ℤ` on the summand of a generator `g` of degree `n`: `(-1) ^ n`
times the summand of the cylinder generator of `g`, on the orientation `w × [0, 1]`, for `w` the
transport of `z` along `τ.cellIso g.idx`. -/
@[simp]
theorem intChainComplexCylinderHomotopy_hom_intChainsLof {n : ℕ} (g : Y.Generator X n)
    (z : (Y.cell g.idx).orientation ⊤) :
    ((τ.intChainComplexCylinderHomotopy X hτ).hom n (n + 1)).hom (Y.intChainsLof g z) =
      (-1 : ℤ) ^ n • (triangulationCylinder τ hτ).intChainsLof (τ.cylinderGenerator hτ g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) := by
  rw [intChainComplexCylinderHomotopy_hom, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    intChainsCylinder_intChainsLof]

section Chains

variable (X) in
/-- **The cylinder homotopy over `R`.** For an ordered triangulation `τ` of `Y`, the chain
homotopy, on the chains over a commutative ring `R` of `Y`, from `chainsToSimplicial` followed by
the pushforward along `triangulationCylinderι₁` to the pushforward along
`triangulationCylinderι₀`: the base change of
`SymplecticGeometry.MFSet.Triangulation.intChainComplexCylinderHomotopy`, its image under
`ModuleCat.baseChange`. -/
def chainsCylinderHomotopy :
    Homotopy (τ.chainsToSimplicial X R hτ ≫ chainsPushforward X R (triangulationCylinderι₁ τ hτ))
      (chainsPushforward X R (triangulationCylinderι₀ τ hτ)) where
  hom i j :=
    ((ModuleCat.baseChange ℤ R).mapHomotopy (τ.intChainComplexCylinderHomotopy X hτ)).hom i j
  zero i j hij :=
    ((ModuleCat.baseChange ℤ R).mapHomotopy (τ.intChainComplexCylinderHomotopy X hτ)).zero i j hij
  comm i :=
    -- The chains over `R` and the maps between them are the images of those over `ℤ` under the
    -- base change, by definition, so the composite is matched with `Functor.map_comp`.
    Eq.trans (by
        rw [HomologicalComplex.comp_f]
        exact ((ModuleCat.baseChange ℤ R).map_comp _ _).symm)
      (((ModuleCat.baseChange ℤ R).mapHomotopy (τ.intChainComplexCylinderHomotopy X hτ)).comm i)

variable (X) in
/-- The cylinder homotopy over `R` is, in each pair of degrees, the base change of the cylinder
homotopy over `ℤ`. -/
@[simp]
theorem chainsCylinderHomotopy_hom (i j : ℕ) :
    (τ.chainsCylinderHomotopy X R hτ).hom i j =
      ModuleCat.ofHom (((τ.intChainComplexCylinderHomotopy X hτ).hom i j).hom.baseChange R) :=
  (rfl)

/-- The cylinder homotopy over `R` from degree `n` to degree `n + 1` on an element `x` is the
base change of `(-1) ^ n` times the cylinder map at `x`. -/
theorem chainsCylinderHomotopy_hom_apply (n : ℕ) (x : R ⊗[ℤ] Y.intChains X n) :
    ((τ.chainsCylinderHomotopy X R hτ).hom n (n + 1)).hom x =
      ((-1 : ℤ) ^ n • τ.intChainsCylinder X hτ n).baseChange R x := by
  rw [chainsCylinderHomotopy_hom, intChainComplexCylinderHomotopy_hom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom]

/-- **The cylinder homotopy over `R` on the summand of a generator.** It sends `r ⊗ z` in the
summand of a generator `g` of degree `n` to `(-1) ^ n` times `r` tensor the summand of the
cylinder generator of `g` on the orientation `w × [0, 1]`, for `w` the transport of `z` along
`τ.cellIso g.idx`. -/
theorem chainsCylinderHomotopy_hom_chainsLof_tmul {n : ℕ} (g : Y.Generator X n) (r : R)
    (z : (Y.cell g.idx).orientation ⊤) :
    ((τ.chainsCylinderHomotopy X R hτ).hom n (n + 1)).hom (chainsLof R g (r ⊗ₜ z)) =
      (-1 : ℤ) ^ n • (r ⊗ₜ (triangulationCylinder τ hτ).intChainsLof (τ.cylinderGenerator hτ g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) := by
  rw [chainsCylinderHomotopy_hom_apply, chainsLof_tmul, LinearMap.baseChange_tmul,
    LinearMap.smul_apply, intChainsCylinder_intChainsLof, TensorProduct.tmul_smul]

end Chains

end Cylinder

end Triangulation

end MFSet

end SymplecticGeometry

end
