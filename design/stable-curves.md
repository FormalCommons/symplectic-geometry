# Stable curves

This is the detailed design of part 72 of `DESIGN.md`, *Stable curves*. The
part has no milestone. It builds the spaces $\overline{\mathcal M}_{0,L}$ of
stable genus-zero curves whose marked points are labelled by a finite type
$L$, their universal curves and the maps that forget marked points, as
compact metrizable spaces, and it identifies their points with isomorphism
classes of stable trees of spheres. *Floer trajectories* (part 73) uses
them in the Gromov topology (`96N76`, `4YYDM@2`) and in the Hausdorff
property (`F4NH9`, `T14QM@1`). The construction by cross ratios follows
McDuff–Salamon [McDuffSalamon2012], Appendix D, which the plan suggests for
a formalization in the sources of *Gromov topology on the space of Floer
trajectories* (`QKXJT`).

Paths of new files are under `SymplecticGeometry/`. Tau Ceti paths are
relative to `.lake/packages/TauCeti/TauCeti/`. Every Tau Ceti declaration
named below was checked against Tau Ceti `ee9a02b7a01f`, the version pinned
when this file was written. All new
declarations are in the namespace `SymplecticGeometry.StableCurve`.

## Notation

- $S^2$ is `OnePoint ℂ`, with Tau Ceti's analytic manifold structure
  (`Geometry/Manifold/Instances/OnePoint/Basic.lean`) and the Möbius action
  of `PSL(2, ℂ)`.
- $L$ is a finite type of labels, `[Fintype L] [DecidableEq L]`. The plan's
  $\overline{\mathcal M}_{0,N}$ is $L=$ `Fin N`; the curves of *Floer
  trajectories*, whose marks are the two ends and $r$ further points, use
  $L=$ `Fin 2 ⊕ Fin r`. Labels rather than $\{1,\dots,N\}$ make the maps
  that forget points maps along embeddings `e : L' ↪ L`, with no
  renumbering.
- A *quadruple* is an embedding `q : Fin 4 ↪ L`, four distinct labels in
  order. The ambient space is `(Fin 4 ↪ L) → OnePoint ℂ`, a finite product
  of spheres.
- `cr a b c d` is Tau Ceti's `OnePoint.crossRatio a b c d`, the image of
  `d` under the Möbius map that sends `a`, `b`, `c` to `0`, `1`, `∞`.
  McDuff–Salamon normalize the cross ratio of $(z_1,z_2,z_3,z_4)$ so that
  $z_4\mapsto w$ sends $z_1,z_3,z_2$ to $0,1,\infty$; their $w_{ijkl}$ is
  `cr z_i z_k z_j z_l`. The library uses Tau Ceti's normalization
  throughout and translates the book's formulas by this permutation. No
  milestone depends on the choice.

## What there is, and what is missing

Tau Ceti has the cross ratio on the sphere, the Möbius group, and the
topological and combinatorial theory of nodal curves presented by their
normalizations. Its scheme-theoretic curves (`AlgebraicGeometry/Curves/`
outside `NodalGluing/` and `DualGraph/`: prestable and stable families over
schemes, stable maps, stable reduction) have no moduli space and no
analytic topology, so the part does not use them. Neither Mathlib nor Tau
Ceti has $\overline{\mathcal M}_{0,N}$.

- **Cross ratio.** `OnePoint.crossRatio` with its invariance
  `OnePoint.crossRatio_psl_smul`, the classification of ordered quadruples
  of distinct points up to Möbius maps `OnePoint.crossRatio_eq_crossRatio_iff`,
  the anharmonic relations, and its values at coincident points
  (`Topology/Compactification/OnePoint/CrossRatio/Basic.lean`); its
  continuity on quadruples of distinct points, `OnePoint.continuousOn_crossRatio`
  (`Geometry/Manifold/Instances/OnePoint/Quadruple/Basic.lean`).
- **Möbius maps.** The homeomorphism of `PSL(2, ℂ)` with the triples of
  distinct points, `OnePoint.pslHomeomorphDistinctTriples`
  (`DistinctTriples.lean`); the biholomorphisms of the sphere are the
  Möbius maps, `OnePoint.pslContinuousMulEquivDiffeomorph`
  (`BiholomorphismGroup.lean`); second countability through
  `OnePoint.diffeomorphProjectivization`.
- **Nodal curves** (`AlgebraicGeometry/Curves/NodalGluing/`, in the
  namespace `TauCeti.NodalGluing`). Gluing data `FlagPairData ι Flag X`
  for components `X i` and nodes indexed by `Flag`, the glued space
  `GluedCurve d` with its node set `nodeSet d`, marks `Marking d L` with
  the special points of a component `Marking.specialPoints` and
  `Marking.reindex` (`Basic.lean`); isomorphisms `Iso I n d d'`, given on
  the normalizations, with `Iso.gluedCurveHomeomorph` (`Iso.lean`); curves
  with ordered and unordered (auxiliary) marks, `AuxiliaryIso`,
  `AuxiliaryAut`, its subgroup `AuxiliaryAut.ordered` of automorphisms that
  fix every label, and the bundled `AuxiliaryMarkedCurve`
  (`AuxiliaryMarks.lean`); finiteness of automorphisms read off the
  components, `AuxiliaryAut.finite_ordered_iff` and
  `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard`
  (`FiniteAutomorphisms.lean`), and `AuxiliaryAut.two_lt_encard_specialPoints`
  (`UnstableComponent.lean`); the Serre graph `serreGraph d` and its
  `IsTree` (`SerreGraph.lean`, `ComponentCount.lean`); connectedness,
  `connectedSpace_gluedCurve_iff` (`Connected.lean`); the contraction of a
  tail or a bridge after a mark is forgotten,
  `FlagPairData.deleteComponent`, `contractTailMap`, `Marking.contractTail`,
  `FlagPairData.contractBridge`, `contractBridgeMap`,
  `Marking.contractBridge` (`Contraction.lean`); holomorphy of a
  node-preserving homeomorphism, `mdifferentiable_liftHomeomorph`
  (`HolomorphicLift.lean`); the dual graph `dualGraph` (`DualGraph.lean`).
- **Dual graphs.** `TauCeti.DualGraph` with `IsStable`,
  `arithmeticGenus` and `reindex`
  (`AlgebraicGeometry/Curves/DualGraph/Basic.lean`).
- **Topology.** Mathlib's `closure`, compactness of closed subsets of a
  compact space, and Urysohn's metrization theorem
  `TopologicalSpace.metrizableSpace_of_t3_secondCountable`.

What is missing is the space $\overline{\mathcal M}_{0,L}$ itself, the
cross ratios of a nodal curve, the two directions of the identification of
the space with isomorphism classes of stable trees, and the universal curve.

## Decisions

1. **The space is a closure.** For a configuration
   `p : L ↪ OnePoint ℂ` of distinct points, let
   `crossRatios p : (Fin 4 ↪ L) → OnePoint ℂ` be the map
   `q ↦ cr (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3))`. The library defines
   `moduliSet L` as the closure of the range of `crossRatios`, intersected
   with the condition `3 ≤ Fintype.card L` (so that it is empty when there
   are no stable curves), and `Moduli L` as its subtype. It is compact,
   Hausdorff and metrizable at once, as a closed subset of a finite product
   of spheres; the plan asks for no more structure on it. McDuff–Salamon
   define $\overline{\mathcal M}_{0,n}$ as the set of isomorphism classes
   of stable trees and prove that the cross ratios embed it as a closed
   subset in which the configurations are dense. The library proves the
   same, as the bijection of decision 3, so the two definitions agree; the
   closure makes the topology and compactness free and leaves the analytic
   work to two theorems.
2. **Forgetting points is a projection.** For `e : L' ↪ L` the map
   `forget e` sends `w` to `fun q ↦ w (q.trans e)`. It is continuous by
   definition, and it maps `moduliSet L` into `moduliSet L'` because it
   maps the range of `crossRatios` into the range (by `p ↦ e.trans p`) and
   closures into closures. Stabilization, the contraction of the
   components that become unstable, needs no definition on the space; it
   appears only on trees (decision 5).
3. **Points are trees of spheres.** A nodal genus-zero curve with marks in
   $L$ is Tau Ceti's gluing data with every component the sphere:
   `TreeCurve L` bundles finite types `V` and `Flag` (in `Type`), gluing
   data `data : FlagPairData V Flag (fun _ ↦ OnePoint ℂ)`, marks
   `marking : Marking data L`, and the condition that `serreGraph data` is
   a tree. Stability, `TreeCurve.IsStable`, is that every component has at
   least three special points (`Marking.specialPoints`), which by
   `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard` is the finiteness
   of the automorphisms that fix every mark. An isomorphism,
   `TreeCurve.Iso C C'`, is a Tau Ceti `Iso 𝓘(ℂ) ∞ C.data C'.data` that
   carries the mark of each label to the mark of the same label; if Tau
   Ceti's `AuxiliaryIso` with no auxiliary labels serves through
   `Marking.reindex`, the issue uses it instead of the structure. The
   *cross ratios* of a stable tree are defined through projections: for a
   component `v` and a label `i`, `C.pointToward v i` is the mark of `i` if it
   lies on `v`, and otherwise the flag point on `v` of the node that leads
   from `v` towards the component of `i`. For a quadruple `q`,
   `C.crossRatios q` is the cross ratio of the four projections onto a
   component on which at least three of them are distinct; such a
   component exists (the median of the components of `q 0`, `q 1`, `q 2`
   in the tree), and the value does not depend on the choice. Where two
   of the projections coincide, Tau Ceti's `cr` already gives the value
   of the limit when the coincidence involves the fourth point, and
   `crossRatioOfPair` gives it for the other three pairs ($\infty$, $1$
   and $0$ for the positions $\{0,1\}$, $\{0,2\}$ and $\{1,2\}$), which is
   the continuous extension of `cr` to quadruples with exactly one
   coincidence. The theorems that identify the space are
   `TreeCurve.crossRatios_mem_moduliSet` (every stable tree is a limit of
   configurations, by smoothing its nodes) and
   `TreeCurve.exists_crossRatios_eq` (every point of `moduliSet L` is the
   cross-ratio vector of a stable tree), with
   `TreeCurve.nonempty_iso_iff_crossRatios_eq` (two stable trees are
   isomorphic exactly when their cross ratios agree). Together they give
   `TreeCurve.isoClassEquiv L`, a bijection from the isomorphism classes
   of stable trees to `Moduli L`. These are the results of McDuff–Salamon,
   Appendix D, on the description of the compactification by cross
   ratios; the library proves them by their route: the reconstruction of
   the tree from the cross ratios that take the values $0$, $1$,
   $\infty$, and the convergence of configurations to trees by bubbling
   of points.
4. **The universal curve is the space with one more point.** The universal
   curve over `Moduli L` is `Moduli (Option L)` with
   `proj := forget Embedding.some`, as in McDuff–Salamon. The marks are
   the sections `markSection i : Moduli L → Moduli (Option L)`: the new
   point `none` collides with the mark `i`, so `markSection i w` takes on
   a quadruple without `none` the value of `w`, on a quadruple with `none`
   but not `i` the value of `w` at the quadruple with `none` replaced by
   `i`, and on a quadruple with both the value of `crossRatioOfPair` or of
   `cr` at the coincidence of their positions. It is continuous by its
   formula, and lies in `moduliSet` as the limit of configurations in which
   the new point tends to the mark. The fibre of `proj` over the class of a
   stable tree `C` is homeomorphic to the glued curve:
   `TreeCurve.fiberHomeomorph C : GluedCurve C.data ≃ₜ proj ⁻¹' {C.toModuli}`,
   which sends a point that is not special to the tree with that point as
   the mark `none`, and a mark or a node to the tree with a new component
   that carries `none` and the two branches there. It sends the mark of
   `i` to `markSection i C.toModuli`.
5. **Forgetting points on trees.** `TreeCurve.forget e C` is the
   stabilization of `C` after the marks outside the range of `e` are
   forgotten: it contracts tails with at most one remaining mark and
   unmarked bridges, one at a time, with Tau Ceti's `Marking.contractTail`
   and `Marking.contractBridge`, until the curve is stable. The composite
   of Tau Ceti's `contractTailMap` and `contractBridgeMap` is the
   contraction `TreeCurve.contraction e C : GluedCurve C.data →
   GluedCurve (C.forget e).data`. Its cross ratios are those of `C` on the
   remaining labels, `TreeCurve.crossRatios_forget`, so
   `forget e C.toModuli = (C.forget e).toModuli`. On universal curves,
   `forget (Option.map e)` covers `forget e`, and on the fibre of a tree it
   is the contraction: `TreeCurve.forget_fiberHomeomorph`.
6. **What *Floer trajectories* needs besides.** The proof of the
   Hausdorff property (`T7W5B`) uses that points of a fibre that are not
   nodes can be followed into nearby fibres, that contracting nothing is
   an open condition, and the compactness and the contraction maps above.
   The part states the first as `isOpenMap_proj_restrict_nodeLocusCompl`:
   `proj` restricted to the open complement of `nodeLocus L` is an open
   map, where `nodeLocus L` is the set of points of `Moduli (Option L)`
   whose tree carries `none` on a component with no other mark and two
   nodes (the images of nodes under `fiberHomeomorph`). The second is
   `isOpen_setOfPred_injective_contraction`: the set of `w : Moduli L`
   over which the contraction of a representing tree is injective (no
   component is contracted) is open. The metrics, graphs and Hausdorff
   distances of the Gromov topology are *Floer trajectories*' own.
7. **Folder.** The spaces have no manifold structure in this part, so the
   folder is not `Geometry/Manifold/`. They are built from Tau Ceti's
   `AlgebraicGeometry/Curves/NodalGluing/` and `DualGraph/`, whose analytic
   nodal curves they extend, so the part's folder is
   `AlgebraicGeometry/Curves/StableCurve/`, the place in Tau Ceti where the
   files could move unchanged.
8. **The Deligne–Mumford spaces of higher genus are not built.** The plan
   takes the existence of $\overline{\mathcal M}_{g,n}$ as a complex
   orbifold with its universal curve as given (the sources of *Implicit
   atlas on the space of stable maps*, `6BGWG`), and Pardon quotes it
   [Pardon2016]; building it would need the deformation theory of nodal
   curves and the gluing of their unfoldings, far beyond what the items
   ask. What *Gromov–Witten atlas* uses of it is the data of item 4 of
   its thickening data (`Q40JG`, `KS994@1`): a manifold with a finite
   group action, a family of nodal curves over it, and an orbifold chart
   of $\overline{\mathcal M}_{g,n+r}/S_r$. The nodal curves of type
   $(g,n)$ with $r$ unordered extra marks are already Tau Ceti's: an
   `AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r)` with finitely many compact
   connected Riemann surfaces as components and a connected glued curve,
   of arithmetic genus `(dualGraph g m).arithmeticGenus` for the
   component genera `g` (Tau Ceti's `surfaceGenus`), with isomorphisms
   `AuxiliaryIso`, whose permutations of the extra marks give the quotient
   by $S_r$, and stable when its dual graph is (`TauCeti.DualGraph.IsStable`). So this
   part adds no higher-genus definition. The design of *Gromov–Witten
   atlas* (#17340) defines the families and charts with the thickening data
   that use them and takes their existence as a hypothesis of its
   milestones; as the closing paragraph of `DESIGN.md`'s section on the
   items of #17329 says, the pull request that states those milestones
   adds the entry to `ERRATA.md`. In genus zero, *Gromov–Witten atlas* may
   use the trees of decision 3 for its curves.

## Files and their contents

All files are under `SymplecticGeometry/AlgebraicGeometry/Curves/StableCurve/`.

### `Moduli.lean`

- `crossRatios (p : L ↪ OnePoint ℂ) : (Fin 4 ↪ L) → OnePoint ℂ`, with
  `crossRatios_apply` and invariance under Möbius maps,
  `crossRatios_smul` (from `OnePoint.crossRatio_psl_smul`).
- `OnePoint.crossRatioOfPair` (decision 3), outside this folder in
  `SymplecticGeometry/Geometry/Manifold/Instances/OnePoint/Quadruple/Coincidence.lean`;
  `OnePoint.tendsto_crossRatio_crossRatioOfPair`, the lemma that it is
  the limit of `cr` at a quadruple with exactly one coincidence, is in
  `SymplecticGeometry/Geometry/Manifold/Instances/OnePoint/Quadruple/Cluster.lean`,
  a special case of `OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto`.
- `moduliSet L : Set ((Fin 4 ↪ L) → OnePoint ℂ)` and
  `Moduli L := ↥(moduliSet L)`, with `moduliSet_def`, `isClosed_moduliSet`,
  `crossRatios_mem_moduliSet` (for `3 ≤ Fintype.card L`),
  `moduliSet_eq_empty_iff` (exactly when `Fintype.card L < 3`), and the
  instances `CompactSpace`, `T2Space`, `MetrizableSpace` on `Moduli L`.
- `smoothLocus L`, the range of `crossRatios` in `Moduli L`, with
  `dense_smoothLocus`.
- `forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') : Moduli L → Moduli L'`,
  with `forget_apply`, `continuous_forget`, `forget_refl`, `forget_trans`,
  `forget_crossRatios` and `surjective_forget` (a compact image that
  contains the dense smooth locus).
- `proj : Moduli (Option L) → Moduli L`, `forget Embedding.some`, and
  `markSection i` with `continuous_markSection`, `proj_markSection` and
  `disjoint_range_markSection` (sections of distinct marks are disjoint).

### `Tree.lean`

- `TreeCurve L` (decision 3), `TreeCurve.IsStable` with
  `isStable_iff_finite_ordered` (through
  `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard`), and
  `TreeCurve.Iso` with `refl`, `symm`, `trans`.
- `TreeCurve.ofConfig (p : L ↪ OnePoint ℂ)`, the curve with one component,
  stable when `3 ≤ Fintype.card L`.
- `TreeCurve.pointToward v i` with its characterization by the path in the tree,
  the existence of a component where three of four projections are
  distinct, and `TreeCurve.crossRatios` with the lemma that its value does
  not depend on that component.
- `crossRatios_ofConfig` and `crossRatios_eq_of_iso`.

### `Smoothing.lean`

- `TreeCurve.crossRatios_mem_moduliSet`: the cross ratios of a stable
  tree are a limit of configurations. The configurations place the
  components of the tree at scales that tend to zero around the nodes,
  following McDuff–Salamon. Defines `TreeCurve.toModuli`.

### `Reconstruction.lean`

- `TreeCurve.nonempty_iso_iff_crossRatios_eq`: the components, nodes and
  marks of a stable tree, up to isomorphism, are determined by which cross
  ratios take the values $0$, $1$, $\infty$, and the positions of the
  special points on each component by the other values
  (on each component, by `OnePoint.existsUnique_psl_smul_eq_of_injective` and
  `OnePoint.crossRatio_psl_smul`).

### `Compactness.lean`

- `TreeCurve.exists_crossRatios_eq`: every point of `moduliSet L` is the
  cross-ratio vector of a stable tree. A sequence of configurations whose
  cross ratios converge has, after renormalizing by Möbius maps on the
  clusters of points that come together, a stable tree as its limit.
- `TreeCurve.isoClassEquiv L`, from the setoid of isomorphism to
  `Moduli L`, with `isoClassEquiv_mk`.

### `Forget/Basic.lean`

- `TreeCurve.forget e C`, `TreeCurve.contraction e C`,
  `TreeCurve.crossRatios_forget`, `toModuli_forget`; the characterization
  of the contracted components is in `Forget/Components.lean`.

### `UniversalCurve.lean`

- `TreeCurve.fiberHomeomorph C`, `fiberHomeomorph_mark` (marks go to
  `markSection`), `nodeLocus L` with `isClosed_nodeLocus` and
  `fiberHomeomorph_symm_mem_nodeSet_iff` (the node locus meets the fibre
  in the image of the nodes).
- `TreeCurve.forget_fiberHomeomorph` (decision 5).

### `ProjOpen.lean`

- `isOpenMap_proj_restrict_nodeLocusCompl` (decision 6).

### `InjectiveContraction.lean`

- `isOpen_setOfPred_injective_contraction` (decision 6).

## What the part uses

Mathlib and Tau Ceti only (decisions 1–5): Tau Ceti's cross ratio, Möbius
maps and `NodalGluing`. It uses no other part.

## What other parts take from it

- *Floer trajectories* (`Trajectory/`, `GromovTopology.lean`,
  `Hausdorff.lean`): `Moduli`, `proj`, `forget`, `markSection`,
  `TreeCurve` with `IsStable`, `toModuli`, `isoClassEquiv`,
  `fiberHomeomorph`, `forget_fiberHomeomorph`, `contraction`, compactness
  and metrizability, `isOpenMap_proj_restrict_nodeLocusCompl` and
  `isOpen_setOfPred_injective_contraction`. A marked trajectory's curve, with
  $x^\pm$ and the points $P$, is a `TreeCurve (Fin 2 ⊕ Fin r)`, and its
  graph lies in `Moduli (Option (Fin 2 ⊕ Fin r))` times the target through
  `fiberHomeomorph`.
- *Gromov–Witten atlas*: nothing of this part; it uses Tau Ceti's nodal
  curves in every genus, as decision 8 says.

## Building issues

In this order. All are sub-issues of #17345, *Build the part Stable
curves*. Sizes are estimates.

| # | Issue | Files | Blocked by | Size |
|---|---|---|---|---|
| 1 | The space $\overline{\mathcal M}_{0,L}$, forgetful maps, the universal curve and its sections | `Moduli.lean` | — | 350 |
| 2 | Stable trees of spheres, their isomorphisms and cross ratios | `Tree.lean` | 1 | 400 |
| 3 | Smoothing: the cross ratios of a stable tree lie in the space | `Smoothing.lean` | 2 | 350 |
| 4 | Reconstruction of a stable tree from its cross ratios | `Reconstruction.lean` | 2 | 450 |
| 5 | Every point of the space comes from a stable tree | `Compactness.lean` | 3, 4 | 450 |
| 6 | Forgetting marks on trees and the contraction map | `Forget/Basic.lean` | 2, 3 | 300 |
| 7 | The fibres of the universal curve | `UniversalCurve.lean` | 5, 6 | 400 |
| 8 | Openness of the projection off the nodes and of the locus where nothing is contracted | `UniversalCurve.lean` | 7 | 350 |

Issue 1 can start at once; issues 3 and 4 can run side by side once
issue 2 is merged, and issue 6 once issue 3 is.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*,
  2nd ed.][McDuffSalamon2012], Appendix D (stable curves of genus zero and
  their description by cross ratios).
* [J. Pardon, *An algebraic approach to virtual fundamental
  cycles on moduli spaces of pseudo-holomorphic curves*][Pardon2016],
  Section 9.2 (the use of Deligne–Mumford spaces in the atlas on stable
  maps).
