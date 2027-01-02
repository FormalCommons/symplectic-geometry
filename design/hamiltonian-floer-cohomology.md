# Hamiltonian Floer cohomology

This is the detailed design of part 75 of `DESIGN.md`, *Hamiltonian Floer
cohomology*. It states and proves the five items of #17329 that the part
owns:

| Item | Statement | Main declaration | File |
|---|---|---|---|
| *Hamiltonian Floer cohomology for closed symplectic manifolds* (`PW3VE`) | `6XYWZ@2` (#17329 took `6XYWZ@1`) | `Floer.floerCohomology`, with `Floer.trajectoryAtlas`, `Floer.exists_coherentOrientation`, `Floer.free_floerModule`, `Floer.finrank_floerModule`, `Floer.floerCohomologyIso` | `Cohomology/Basic.lean` |
| *The circle action for small Hamiltonian functions* (`WYMZB`) | `EZVVT@3` (#17329 took `EZVVT@2`) | `Floer.SmallHamiltonian.exists_pos` (and the four theorems it collects) | `Cohomology/SmallHamiltonian.lean` |
| *Calculation of Hamiltonian Floer cohomology* (`YK817`) | `ZZGDX@2` (#17329 took `ZZGDX@1`) | `Floer.nonempty_floerCohomologyEquiv`, `Floer.free_floerCohomology`, `Floer.finrank_floerCohomology`, `Floer.subsingleton_floerCohomology` | `Cohomology/Calculation.lean` |
| *The Arnold conjecture for nondegenerate Hamiltonian functions* (`DJ9XR`) | `JBC45@1` | `TauCeti.SmoothTwoForm.IsSymplectic.sum_bettiNumber_le_ncard_contractibleFixedPoints` | `Floer/Arnold.lean` |
| *Rank of the homology of a free module with a differential* (`V8GAY`) | `T3M1K@1` | Mathlib's `le_of_fin_injective` (first statement); `LinearMap.finrank_homology_le` (second) | `LinearAlgebra/Dimension/HomologyRank.lean` |

All five follow Pardon [Pardon2016], §10: Proposition 10.3.3, Theorem
10.3.5 and Definition 10.4.1; Definitions 10.5.1, 10.6.1 and 10.6.3,
Proposition 10.5.2, Lemmas 10.5.3–10.5.5, Proposition 10.6.2 and Lemma
10.6.4; Theorem 10.7.1; Corollary 10.7.3; Lemmas 10.8.1 and 10.8.2. They
were compared with the arXiv source of arXiv:1309.2370.

All names below are in the namespace `SymplecticGeometry` unless they are
written with another one. Paths of new files are under `SymplecticGeometry/`;
Tau Ceti paths are relative to `.lake/packages/TauCeti/TauCeti/`. Tau Ceti
declarations named below were checked, when they were added here, at the
version then pinned: at first `ee9a02b7a01f`. The parts this
part builds on (*Flow category diagrams*, *Circle actions on implicit
atlases*, *Floer trajectories*) have no merged design file yet: what is
used from them is named below by the file `DESIGN.md` gives and by what it
provides, and the building issue that uses it takes the Lean name from that
part's design file once it is merged.

## Classes of loops (the revisions of #23446)

#23446 releases `6XYWZ@2`, `EZVVT@3` and `ZZGDX@2`, which replace the
revisions in the table above. They are stated for each free homotopy class
`c : ZerothHomotopy C(AddCircle (1 : ℝ), M)` of loops, with the group
$\Gamma_c$ = `torusClasses c` and the capped orbits
`Floer.LoopCappedOrbit R H c` for reference loops `R` that *Floer
trajectories* adds (its section *Classes of loops and of cylinders*). What
this part states changes as follows; the sections below on the other
files keep their content, with `Floer.orbitGenerators R c` in place of
`Floer.orbitGenerators`, $\Gamma_c$ in place of $\pi$ and
$\mathbb Q[[\Gamma_c]]$ in place of $\mathbb Q[[\pi]]$.

- **`Cohomology/Diagram.lean`, `Atlas.lean`, `Orientation.lean`,
  `Degenerate.lean`.** `Floer.trajectoryDiagram ω R c`, the
  flow category diagram $\overline{\mathcal M}_c$, equivariant under
  $\Gamma_c$, over $\mathcal{JH}$ on the generators
  `Floer.orbitGenerators R c`, with
  its $\Gamma_c$-equivariant atlas and $\Gamma_c$-invariant coherent
  orientations. The flow spaces are the capped spaces of *Floer
  trajectories*, which depend only on $(\sigma,x,y,\beta)$, so the
  equivariance is `Floer.cappedTrajectoryModuli_vadd`.
- **`Cohomology/Basic.lean`.** `Floer.floerComplex ω R c`,
  `Floer.floerModule ω R c z`, free over $\mathbb Q[[\Gamma_c]]$ of rank
  the number of solutions in `TauCeti.periodicSolutions X 1` whose loop lies
  in `c` (`Floer.free_floerModule`, `Floer.finrank_floerModule`), and
  `Floer.floerCohomology ω R c`, the plan's $HF^\bullet_c(M)$, with its
  invariance. Two further statements give the closing remarks of
  `6XYWZ@2`: `Floer.floerCohomologyChangeReference`, an isomorphism between
  the cohomologies for two choices `R`, `R'` that shifts degrees by an even
  integer, from `LoopCappedOrbit.changeReference`; and, for a path connected
  `M` and the class of constant loops, `torusClasses_const` with
  `LoopCappedOrbit.toDiscCappedOrbit`, which identify the group with $\pi$
  and the generators with the contractible solutions capped by discs. The
  milestone line of `PW3VE` names `6XYWZ@2`.
- **`SmallHamiltonian/`.** `SmallHamiltonian/Generators.lean`: for small
  $\varepsilon$, `LoopCappedOrbit R H c` is empty when `c` contains no
  constant loop; for the class that the constant loops of a component
  $M_0$ form, it is $\operatorname{Crit}(H|_{M_0})\times\Gamma_c$, with the
  grading of $(x,h)$ the Morse index plus $2\langle c_1,h\rangle$.
  `Circle.lean`, `Regular.lean`, `Thickening.lean`, `Atlas.lean`: the
  circle action, its fixed points (empty between different classes of
  $\Gamma_c$) and the $\Gamma_c$- and $S^1$-equivariant atlas, for the
  classes of constant loops only. `Floer.SmallHamiltonian.exists_pos`
  collects them, and its milestone line names `EZVVT@3`.
- **`Cohomology/Calculation.lean`.** For a component $M_0$ of $M$, given
  as a point `m` with $M_0$ its path component, and $c$ the class of the
  constant loop at `m`: `Floer.nonempty_floerCohomologyEquiv`, an
  isomorphism of graded $\mathbb Q[[\Gamma_c]]$-modules of degree zero
  from $HF^\bullet_c(M)$ to $H^\bullet(M_0;\mathbb Z)\otimes\mathbb
  Q[[\Gamma_c]]$, with $H^\bullet(M_0)$ the singular cohomology of the
  subtype `pathComponent m`; `Floer.free_floerCohomology` and
  `Floer.finrank_floerCohomology`, of rank $\sum_i\dim H^i(M_0;\mathbb Q)$.
  The proof is that of the section below, run on the fixed sub-diagram of
  the class $c$, whose generators lie over $M_0$; the Morse complex is that
  of $H_0$ restricted to the open and closed $M_0$. New:
  `Floer.subsingleton_floerCohomology`: $HF^\bullet_c(M)=0$ when `c`
  contains no constant loop, since by `SmallHamiltonian/Generators.lean`
  the module of a small Hamiltonian has no generators, and by invariance.
  The corollary for a connected `M`, $HF^\bullet(M)\cong
  H^\bullet(M;\mathbb Z)\otimes\mathbb Q[[\pi]]$, follows with
  `torusClasses_const`. The milestone line of `YK817` names `ZZGDX@2` and
  is on `Floer.nonempty_floerCohomologyEquiv`,
  `Floer.finrank_floerCohomology` and `Floer.subsingleton_floerCohomology`.
- **`Floer/Arnold.lean`.** `JBC45@1` is unchanged. Its proof applies the
  calculation to the class of constant loops of each component and sums
  over the finitely many components; the contractible solutions of $H$ are
  the generators of these classes.

Pardon's §10 [Pardon2016], read in the TeX source of arXiv:1309.2370,
treats only the null-homotopic loops of a connected $M$, the case above
that the revisions contain. The vanishing for the other classes is the
continuation argument that Ginzburg–Gürel [GinzburgGurel2016], §3.2, read
in the TeX source of arXiv:1503.07145v2, give: a small autonomous
Hamiltonian has only contractible one-periodic orbits.

## Setting and notation

- **The manifold.** $(M,\omega)$ is a closed symplectic manifold: `M`
  compact, boundaryless, Hausdorff and second countable over a model
  `I : ModelWithCorners ℝ E E` with `E` finite-dimensional, and
  `ω : TauCeti.SmoothTwoForm I M` with `ω.IsSymplectic`. $M$ need not be
  connected, and $\dim M=0$ is allowed (then every statement is about
  finitely many points, and the Floer complex is the free module on them).
- **Signs.** As the convention *Signs* of `DESIGN.md` says, the plan's
  $X_H$, with $\iota(X_H)\omega=-dH$, is
  `ω.hamiltonianVectorField (-H)` in Tau Ceti. For a time-dependent
  `H : ℝ → M → ℝ`, 1-periodic in time, the field is
  `X t := ω.hamiltonianVectorField (-(H t))`, its flow
  `TauCeti.timeDependentFlowOf X 0 t`, and the time-one map
  `φ := TauCeti.timeDependentFlowOf X 0 1`. Functions on
  $M\times\mathbb R/\mathbb Z$ are such `H` with `Function.Periodic H 1`
  and joint smoothness of the uncurried map.
- **Nondegeneracy.** A fixed point `x` of `φ` is nondegenerate when
  `TauCeti.IsNondegenerateFixedPt I φ x`
  (`Geometry/Manifold/MFDeriv/FixedPoint.lean`), and `H` is nondegenerate
  when every fixed point of `φ` is. No new predicate is introduced; the
  statements write the hypothesis out. Contractible one-periodic solutions
  are Tau Ceti's `TauCeti.contractiblePeriodicSolutions X 1`
  (`Geometry/Manifold/Flow/Periodic.lean`), in bijection with the fixed
  points of `φ` through `TauCeti.periodicSolutionsEquivFixedPoints`; the
  contractible fixed points are the images of these solutions at time `0`.
  Finiteness of the fixed points of a nondegenerate `H` is
  `IsCompact.finite_of_isNondegenerateFixedPt`.
- **The Morse–Smale condition for $g_J$.** For a compatible `J`, the
  metric $g_J$ is fixed, and the negative gradient of a Morse function for
  it is in general not an adapted pseudo-gradient in Tau Ceti's sense
  (`TauCeti.not_isAdaptedPseudoGradient_sq_real_neg_mgradient`), so Tau
  Ceti's `IsMorseSmale`, which takes an `IsAdaptedPseudoGradient` proof,
  cannot state the hypothesis of `EZVVT`. The hypothesis is
  `IsMorseSmaleGradient g f` of `Morse/Gradient/MorseSmale.lean` (Decision
  10), stated with the flow of $-\nabla f$ alone.
- **The group $\pi$ and the ring $\mathbb Q[[\pi]]$.** $\pi$ is Tau Ceti's
  `TauCeti.sphericalClasses M 1`
  (`AlgebraicTopology/Homotopy/Hurewicz/Spherical.lean`; Tau Ceti's index
  `n` gives a subgroup of $H_{n+1}$), the subgroup of
  $H_2(M;\mathbb Z)$ generated by the Hurewicz images at all base points;
  for a disconnected $M$ this is the image of $\pi_2$ of all components.
  Its action and grading homomorphisms (area and $2c_1$) and its free
  action on capped orbits $\mathcal P_H$ are those of *Floer trajectories*
  (`Moduli/Orbit.lean`). $\mathbb Q[[\pi]]$ is the completion
  $R[[T]]$ of *Flow category diagrams* (`Novikov.lean`) for $R=\mathbb Q$:
  `novikovCompletion ℚ …` on capped orbits, and `novikovRing` over
  $T=\pi$ for the ring itself. That part compares it with Tau Ceti's
  `TauCeti.NovikovSeries`; this part defines no ring. Tau Ceti's
  `TauCeti.Floer.NovikovRing` is not this ring: it is built on the period
  group `TauCeti.Floer.PeriodGroup`, the quotient of $\pi$ by the joint
  kernel of area and $c_1$, and it has no condition on the number of
  degrees in a support. The plan's statements are over $\pi$ itself, so
  the library uses $\pi$.
- **Rational homology.** $\dim H_i(M;\mathbb Q)$ is Tau Ceti's
  `TauCeti.bettiNumber ℚ M i` (`AlgebraicTopology/Singular/BettiNumber.lean`),
  which asks `M` to live in `Type` with `ℚ`; the milestones take
  `M : Type`. Sums over all degrees run over
  `Finset.range (Module.finrank ℝ E + 1)`, outside of which the Betti
  numbers vanish (a lemma of `Calculation.lean`, from Tau Ceti's finite CW
  model `TauCeti.IsMorse.exists_finite_cwComplex_homotopyEquiv` and the
  vanishing of singular homology above the dimension of a CW complex).

## Decisions

1. **The diagram, the atlas and the orientations are separate files.**
   `DESIGN.md` gives `Cohomology/Basic.lean` for all of `6XYWZ`. Its three
   statements rest on four large steps: the flow category diagram (product
   and face maps, strata, compactness), the implicit atlas (compatibility
   and covering), the gluing proposition (openness, submersion, local
   models) and the coherent orientations. Each step is its own file under
   `Cohomology/`, and `Basic.lean` keeps the definition of $HF^\bullet(M)$,
   its invariance and the milestone theorem that collects the three
   statements, so that what `DESIGN.md` says of `Basic.lean` stays true.
2. **The gluing proposition is proved, not assumed.** The plan quotes it
   from Pardon (Proposition 10.3.3, proved in his Appendix C), and the same
   for its equivariant form (Proposition 10.6.2). The part proves both in
   `Cohomology/Gluing/`, from Tau Ceti's Floer analysis: Fredholm theory
   of the linearized operator on cylinders with nondegenerate ends
   (`Geometry/Symplectic/Floer/SemiFredholm.lean`,
   `AsymptoticOperator.lean`, `EndLinearization.lean`,
   `ExponentialDecay.lean`), pregluing and the Newton iteration at one
   orbit (`Floer/Pregluing/`, `Floer/Gluing.lean`, which glues two
   cylinders in a symplectic vector space), charts on manifolds
   (`Floer/Chart.lean`, `Floer/Manifold.lean`), and determinant lines
   (`Floer/Cap/OrientationLine/`, `Floer/Plane/Orientation.lean`). What
   Tau Ceti does not have, and the part adds: gluing at several orbits and
   at nodes at once, with the parameters of the flow line on the simplex,
   on a manifold, with the thickening parameters $e_\alpha$, and the
   resulting local model $[0,\infty)^G\times\mathbb R^N$ compatible with the
   strata. No milestone takes the gluing proposition as a hypothesis. If a
   building issue shows that a step of Pardon's Appendix C fails, it
   follows *Errors in the plan and its sources* of `AGENTS.md`; that
   entry, if any, is made there and not here.
3. **The coherent orientations** come from the canonical isomorphism of
   the orientation sheaf of a flow space with the tensor product of the
   orientation line of the flow lines on the simplex and the determinant
   line of the operators between the two orbits (Pardon, Proposition
   C.13.2), and the gluing isomorphisms of determinant lines of Floer and
   Hofer [FloerHofer1993], Theorem 10. They are a file of their own,
   `Cohomology/Orientation.lean`, built on Tau Ceti's determinant lines
   of Fredholm operators.
4. **The quoted theorems of the small-Hamiltonian file are proved.** The
   plan quotes three results for `EZVVT`: surjectivity of the linearized
   Floer operator at the gradient lines of a small Morse–Smale function
   (Salamon–Zehnder [SalamonZehnder1992], Theorem 7.3), the structure of
   the spaces of broken gradient lines as compact topological manifolds
   with corners (Wehrheim [Wehrheim2012]; Pardon's Proposition 10.5.2),
   and the equivariant gluing proposition (Decision 2). The first two are
   files of their own under `Cohomology/SmallHamiltonian/`, and the third
   is `Cohomology/Gluing/Equivariant.lean`, after the modified thickenings
   of `SmallHamiltonian/Thickening.lean` that it is stated for, so that
   the milestone takes none of them as a hypothesis. For the corners, the
   building issue first checks Tau Ceti's compactified trajectory spaces
   (`Geometry/Manifold/Morse/Boundary/Compactification.lean` and
   `Boundary/Gluing.lean` in index difference two, and
   `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`,
   `Geometry/Manifold/Morse/Stable/Broken/TrajectorySpace.lean`) and extends
   them rather than starting anew. Those Tau Ceti files take an adapted
   pseudo-gradient, and the negative gradient of $H_0$ for $g_J$ is in
   general not one (Decision 10). So the Morse theory of that field for
   any metric (its stable and unstable manifolds, its broken trajectories
   as manifolds with corners, and the orientations of its unstable
   manifolds) is a file of its own,
   `Geometry/Manifold/Morse/GradientTrajectories.lean`, which the
   regularity, the corners and the Morse orientations of the equivariant
   atlas use. Invariance of domain, which the
   openness of the fixed points needs, is looked up in Mathlib and Tau
   Ceti (`Topology/EuclideanNeighborhood.lean`) before it is proved.
5. **Morse cohomology computes singular cohomology.** The calculation uses
   that the cohomology of the integral Morse cochain complex of a
   Morse–Smale pair is $H^\bullet(M;\mathbb Z)$. The plan quotes it. Tau
   Ceti has the complex
   (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`,
   `Geometry/Manifold/Morse/Boundary/SignedCochainComplex.lean`), its
   change of coefficients (`Boundary/Bockstein.lean`), and the CW model of
   a Morse function with one cell per critical point
   (`Geometry/Manifold/Morse/CWModel.lean`,
   `CWModel/Relative.lean`), but no isomorphism of Morse with singular
   (co)homology in general; its comparisons are for lacunary functions
   (`CWModel/Cohomology.lean`). The part proves it in
   `Geometry/Manifold/Morse/SingularCohomology.lean`, by the filtration
   by sublevels at regular values: the relative homology of consecutive
   sublevels is free on the critical points of one index (Tau Ceti's
   relative CW model), and the connecting maps are the signed trajectory
   counts. The last step is the hard one; its issue may be split again.
   The file is Morse theory and uses nothing symplectic, so it is placed
   with Tau Ceti's Morse files' topic, under the library's own path (it is
   not a copy of a Tau Ceti file).
6. **The rank lemma is stated for any homology of any rank.**
   Pardon's Lemma 10.8.1 has free modules of any rank, and the plan's
   second statement has finite rank. The library proves the inequality of
   `Module.rank` for any ring, any module $F$ and any square-zero $d$,
   since the proof (`rank_quotient_le`, then `Submodule.rank_le`) needs
   no more, and derives the finite-rank form of the plan with
   `Module.finrank` for a ring with the strong rank condition and $F$
   finitely generated. The first statement of `T3M1K` is Mathlib's
   `le_of_fin_injective` with the instance `commRing_strongRankCondition`,
   and needs no new declaration; Pardon's Lemma 10.8.2, for index sets of
   any cardinality, is Mathlib's `LinearMap.lift_rank_le_of_injective`
   with `rank_finsupp_self`.
7. **The Arnold conjecture goes through `HomologyRank.lean`.** Tau Ceti's
   `TauCeti.Floer.sum_finrank_homology_le_card_of_chern_eq_zero` and
   `TauCeti.NovikovSeries.sum_finrank_homology_le_card_of_homotopyEquiv`
   (`Floer/ChainRank.lean`, `RingTheory/NovikovSeries/ChainRank.lean`)
   need $c_1=0$ on spherical classes and a Novikov field. $\mathbb Q[[\pi]]$
   is in general neither a field nor ungraded, so they do not apply.
8. **The Arnold theorem stays in `Geometry/Symplectic/Floer/Arnold.lean`.**
   The review of #17332 suggested placing it next to Tau Ceti's
   `Geometry/Symplectic/Hamiltonian/Arnold.lean`. The library's path
   `Geometry/Symplectic/Hamiltonian/Arnold.lean` is reserved by *Files* of
   `AGENTS.md` for a copy of that Tau Ceti file, so the theorem keeps the
   path of `DESIGN.md`. Its statement is in the namespace of Tau Ceti's
   type, `TauCeti.SmoothTwoForm.IsSymplectic`, as *Layout and names* asks;
   its module docstring points to Tau Ceti's file and to its degenerate
   form, `TauCeti.SmoothTwoForm.DegenerateArnoldCriticalNumberStatement`.
9. **The underlying module of a complex.** $\mathbb Q[[\pi]]$ is graded by
   $2c_1$, and a differential graded module over it is not a complex of
   $\mathbb Q[[\pi]]$-modules (Pardon's remark after Definition 10.4.1).
   The Arnold proof uses only the underlying ungraded module $F$ of the
   complex of a vertex, with its $\mathbb Q[[\pi]]$-linear differential.
   This part needs from *Flow category diagrams* the forgetful map from
   its differential graded modules to a module with a linear endomorphism
   of square zero, and the identification of its homology with the
   underlying module of the cohomology; if that part's design gives
   neither, `Cohomology/Basic.lean` defines them for the complexes it
   uses.
10. **Morse–Smale gradients, and the vertex of the calculation.** `EZVVT`
    holds for every compatible `J` and every Morse $H_0$ whose negative
    gradient for $g_J$ is Morse–Smale, so its hypothesis is stated in that
    generality, with `IsMorseSmaleGradient`
    (`Morse/Gradient/MorseSmale.lean`), and no entry in `ERRATA.md` is
    needed. At such a vertex $-\nabla_{g_J}H_0$ is in general not an
    adapted pseudo-gradient, so Tau Ceti's broken trajectory spaces
    (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) and
    Morse orientations (`TauCeti.MorseOrientation`) do not apply to it.
    Tau Ceti does have the stable and unstable sets of a hyperbolic zero,
    locally as graphs and globally as unions of flow images of an
    injectively immersed ball (`VectorField/HyperbolicZero.lean`,
    `VectorField/HyperbolicZero/Global.lean`), but it leaves their
    embeddedness open, since it assumes no Lyapunov function. The
    regularity, the corners and the Morse orientations of `EZVVT` need
    embedded stable and unstable manifolds, broken trajectories with
    corners and orientations, so `Morse/GradientTrajectories.lean`
    supplies them for the negative gradient of a Morse function for any
    smooth metric, and its
    issue blocks those of `Regular.lean`, `Corners.lean` and
    `SmallHamiltonian/Atlas.lean`.
    Tau Ceti's Morse complex needs an adapted pseudo-gradient. The calculation may use any vertex, since
    $HF^\bullet(M)$ does not depend on it (`Floer.floerCohomologyIso`), and
    the plan's proof leaves `J` free. So it takes a vertex $(J,\varepsilon
    H_0)$ for which $g_J$ is Euclidean in a Morse chart of $H_0$ at each
    critical point (`TauCeti.MorseChart.IsEuclidean`). Then Tau Ceti's
    `TauCeti.isAdaptedPseudoGradient_neg_mgradient`
    (`Geometry/Manifold/Morse/PseudoGradient/Gradient.lean`) makes
    $-\nabla_{g_J}H_0$ an adapted pseudo-gradient, `IsMorseSmaleGradient`
    gives its `IsMorseSmale`, and the comparison with
    `signedMorseCochainComplex` applies. That such a pair $(J,H_0)$ exists
    is a step of its own (`SmallHamiltonian/Existence.lean`): Tau Ceti has
    no existence theorem for Morse–Smale pseudo-gradients or metrics.
11. **The atlas takes a family of genus-zero charts, with a hypothesis on
    it; the milestones take the universal curves.** A thickening datum of
    *Floer trajectories*
    (`Floer.ThickeningDatum`, `Thickening/`) carries a `CurveChart 0 2 r`
    whose group is identified with `Equiv.Perm (Fin r)` and whose
    `classify` is onto, and nothing more is asked of that chart. The
    covering axiom (`Atlas.lean`) builds a datum at every stable
    trajectory, with an `r` that the trajectory and its divisor decide, so
    it needs such a chart for every `r ≥ 1`. Pardon takes for it the
    universal curve over $\overline{\mathcal M}_{0,2+r}$, a complex
    manifold that he quotes. The library has these spaces only as compact
    metrizable spaces (*Stable curves*), and its only chart of curves,
    `threePointedSphereChart`, lies over a point, with three ordered marks
    and no auxiliary one. A smooth structure on
    $\overline{\mathcal M}_{0,2+r}$ and on its universal curve, with the
    local model of a smoothed node at each node, is a construction of the
    size of a part: *Stable curves* builds it, in the section *Smooth
    structure and the charts `CurveChart 0 2 r`* of
    `design/stable-curves.md`, as the chart
    `StableCurve.genusZeroChart r` for every `r ≥ 1`.

    Asking only for the existence of one chart for each `r` is not
    enough, because the atlas would still be indexed by every datum, and
    the regular loci and the gluing of `Gluing/` fail for some of them.
    The auxiliary marks are the points where `u` meets the divisor, so
    they move with `u`, and the linearization of the regular locus
    carries the derivative of the base point of the chart in the marks.
    A datum whose chart has no unfolding at its base point has no
    regular point, which breaks the compatibility of the regular loci
    with the footprint maps; and the example of #21934, a genuine chart
    pulled back along a homeomorphism of its base that is smooth with a
    non-smooth inverse, has an unfolding at every point, but their
    derivative in the marks is unbounded as the base point varies, so that
    the regular locus is not open. Both
    arguments are those of *Which unfolding* and *Which charts* in
    `design/gromov-witten-atlas.md`, and neither uses more than the
    genus-zero chart and the moving marks. So the part follows the route
    of *Gromov–Witten atlas*:

    - **The family.** The atlas and every declaration that uses it take
      `𝒞 : ∀ r, Set (CurveChart 0 2 r)`. The atlas is indexed only by
      `Floer.UnfoldableThickeningDatum 𝒞 ω n`, the data whose chart lies
      in `StableMap.unfoldableCharts 𝒞 r` (`DeligneMumford.lean`): in
      `𝒞 r`, with `HasUnfoldings`.
    - **The hypothesis.** `Floer.GenusZeroChartHypothesis 𝒞 : Prop`
      (`Atlas.lean`) has two clauses. The covering clause: for every
      `r ≥ 1` there are `c ∈ 𝒞 r` with `c.HasUnfoldings` and
      `e : c.Γ ≃* Equiv.Perm (Fin r)` with
      `∀ γ b, (c.fibreIso γ b).perm = e γ` and
      `Function.Surjective c.classify`, so that `c` is the chart of a
      datum of the index set; since `classify` is onto, one chart meets
      every curve, and this is the genus-zero form of
      `StableMap.IsUnfoldingCover`. The gluing clause: every `c ∈ 𝒞 r`
      satisfies `CurveChart.IsGluingChart c` (`StableMap/GluingChart.lean`,
      decision 15 of `design/stable-curves.md`), what
      the gluing of `Gluing/` uses of a chart: unfoldings that depend
      smoothly on the base point and the marks jointly, and near each
      nodal fibre a smooth chart of the base by the stratum and one
      gluing parameter per node, over which the curve is the standard
      smoothing of the node; and regluings (`CurveChart.Regluing`):
      near each fibre, for Möbius coordinates at the branches of its
      nodes, the curve made from it by moving the nodes along their
      branches, smoothing them as `z w = τ` in those coordinates and
      moving the auxiliary marks has a point of the base and an
      identification with the fibre over it, continuous in all
      parameters on the thick domain (off the discs of radius
      `√‖τ‖` at the smoothed nodes), nodes included, smooth, for fixed node moves and
      gluing parameters `(σ, τ)`, in the marks and the point off the
      nodes that stay, and an unfolding when nothing is moved or
      smoothed. The chart points of
      the glued trajectories (`Gluing/ChartPoint.lean`) are read from
      them. The smoothness off the flag points of the
      lift of each fibre's normalization (`CurveChart.normalizationLift`)
      is not part of it, since every chart has it
      (`CurveChart.contMDiffAt_normalizationLift`).
      `CurveChart.IsGluingChart c` is a condition on
      the chart `c` alone: on the family over its base, its marks and the
      action of `c.Γ`, never on `ω`, `J`, `H` or trajectories. A building
      issue of `Gluing/` whose proof needs more of the charts may add to
      it only a condition of that kind, and only with an argument, with
      its sources, that the universal curve over
      $\overline{\mathcal M}_{0,2+r}$ satisfies it. Such an addition
      changes the hypothesis of every milestone, so it is a change of the
      design, proposed in an issue labelled `proposed`; that change
      writes the argument in the paragraph *Why it holds* below and
      updates the ERRATA entry *Floer thickening data carry their own
      chart of genus-zero curves*, which lists the content of the clause.
      Everything the proof uses of `ω`, `J`, `H` and the trajectories
      stays proved, as Decision 2 asks.
    - **Why it holds.** `Floer.genusZeroCharts : ∀ r, Set (CurveChart 0 2 r)`
      (`Atlas.lean`) takes for `𝒞 r` the single chart
      `StableCurve.genusZeroChart r`, the universal curve over
      $\overline{\mathcal M}_{0,2+r}$ with its action of $S_r$, for
      `r ≥ 1`, and the empty set for `r = 0`.
      `Floer.genusZeroChartHypothesis_genusZeroCharts` proves both
      clauses for it, from `genusZeroChartPermEquiv`,
      `genusZeroChart_fibreIso_perm`,
      `surjective_classify_genusZeroChart` and
      `isGluingChart_genusZeroChart` of *Stable curves*, with
      `CurveChart.IsGluingChart.hasUnfoldings` for `HasUnfoldings`.
      For the regluings, Pardon [Pardon2016] (Appendix C, §C.1, the
      linear map λ) takes the point of the chart of a glued curve, and
      its identification with the fibre, from the universal property of
      the universal curve; McDuff–Salamon [McDuffSalamon2012],
      Appendix D, describe that curve by cross ratios, and Robbin–Salamon
      [RobbinSalamon2006], Theorems 5.4–5.6, give the universal property
      in the analytic model. *Stable curves* proves it in coordinates
      instead (decisions 15 and 16 of `design/stable-curves.md`):
      plumbing spheres in Möbius coordinates gives a sphere with
      explicit coordinates, so the cross ratios of the marks of the
      plumbed curve are rational functions of the node positions, the
      gluing parameters and the positions of the marks, with denominators
      that do not vanish near the fibre, and they give the point of
      $\overline{\mathcal M}_{0,2+r}$ and the map to its fibre. The
      data of the index set are then Pardon's data of Definition 10.3.1,
      so the index set is his.
    - **Why a condition on the charts here.** *Gromov–Witten atlas*
      takes no condition on single charts, since its gluing proposition
      is a hypothesis quoted from Pardon, who proves it only for his
      charts. Here the gluing is proved (Decision 2), so its proof
      states what it uses of the charts, and the example of #21934 fails
      the gluing clause, since its unfoldings are not smooth jointly in
      the base point.

    `𝒞` and the hypothesis are arguments, never fields of a structure, of
    `Floer.trajectoryAtlas` and of the declarations about the atlas that
    the milestones use: its axioms (`Atlas.lean`), the coherent
    orientations (`Orientation.lean`), the degenerate simplices
    (`Degenerate.lean`) and the subatlas of `SmallHamiltonian/Atlas.lean`;
    the gluing (`Gluing/`) takes the conditions on single data instead.
    The four milestones take neither: `Floer.floerComplex ω` and every
    declaration built on it, `Floer.floerCohomology ω` and the theorems of
    `Basic.lean`, `SmallHamiltonian.lean` (whose fourth statement
    compares with this atlas), `Calculation.lean` and `Floer/Arnold.lean`,
    use the atlas `Floer.trajectoryAtlas ω Floer.genusZeroCharts
    Floer.genusZeroChartHypothesis_genusZeroCharts`, and nothing about
    `ω`, `J`, `H` or the trajectories becomes a hypothesis in their
    place. The atlas keeps `𝒞` rather than being stated for the universal
    curves alone for two reasons: the building issues of the atlas, the
    gluing and the orientations go on before the charts are built, as
    #22569 asks, and the hypothesis records, as one statement, what their
    proofs use of the charts. Since the milestones fix one family, no
    independence of the cohomology from the family is to be proved. The
    data of `4CBV7`, the
    thickened trajectories and their isomorphisms stay those of *Floer
    trajectories*, defined for every finite set of data; the atlas uses
    them at the images `↑I := I.map (Function.Embedding.subtype _)` of
    finite sets of `Floer.UnfoldableThickeningDatum 𝒞`. ERRATA entry:
    *Floer thickening data carry their own chart of genus-zero curves*.
    Once `Floer.genusZeroChartHypothesis_genusZeroCharts` is proved and
    the milestones are stated as above, that entry no longer describes a
    hypothesis of the milestones: the pull request that proves it rewrites
    the entry to say that the milestones use the universal curves of
    *Stable curves*, whose data are Pardon's, and keeps only what still
    differs from the source, the thickening data of *Floer trajectories*
    being defined for every chart and their perturbations taking all real
    linear values.

## Files

### `LinearAlgebra/Dimension/HomologyRank.lean`

Imports Tau Ceti's `Algebra/Homology/SquareZero.lean`. For a ring `R`, an
`R`-module `F` and `d : F →ₗ[R] F` with `hd : d ∘ₗ d = 0`, the homology
is Tau Ceti's `LinearMap.homology d hd`, with no new definition.

- `LinearMap.rank_homology_le`: its `Module.rank` is at most that of
  `F`.
- `LinearMap.finrank_homology_le`: for a ring with the strong rank
  condition and `F` finitely generated, its `Module.finrank` is at most
  that of `F`. Milestone: *Rank of the homology
  of a free module with a differential* (`V8GAY`, `T3M1K@1`), the second
  statement. The docstring says that the first statement is Mathlib's
  `le_of_fin_injective`.

### `Geometry/Manifold/Morse/SingularCohomology.lean`

Morse theory only (Decision 5). For a Morse function `f` on a compact
boundaryless manifold, a Morse–Smale adapted pseudo-gradient `X` and
orientations `𝔬 : TauCeti.MorseOrientation f X`:

- `IsMorseSmale.signedMorseCohomologyIsoSingular`: the cohomology of
  `signedMorseCochainComplex` with coefficients in `ℤ` in degree `n` is
  isomorphic to $H^n(M;\mathbb Z)$, through the sublevel filtration.
- `IsMorseSmale.signedMorseHomologyIsoSingular`, the homology version, on
  which the cohomology version rests if that is shorter.
The issue that writes this file may split it into the sublevel step and
the identification of the connecting maps with the trajectory counts.

### `Geometry/Manifold/Morse/Gradient/MorseSmale.lean`

Morse theory only (Decision 10). For a smooth function `f` on a compact
boundaryless manifold with a smooth Riemannian metric, the field
$-\nabla f$ (`-mgradient 𝓘(ℝ, E) f`) is complete
(`TauCeti.isCompleteVectorField_of_compactSpace`) and has the flow
`TauCeti.globalFlow`.

- `IsMorseSmaleGradient g f`, for a metric `g` given as an argument: `f`
  is smooth, and for all critical points `a`, `b` of `f` and
  each point `y` of the unstable set of `a` and the stable set of `b` for
  that flow (`Flow.unstableSet`, `Flow.stableSet`), the spans of the
  tangent cones of the two sets at `y` together are the whole tangent
  space: the formula of Tau Ceti's `IsMorseSmale`, with the flow of
  $-\nabla f$ in place of that of a pseudo-gradient. It needs no
  adaptedness.
- `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleGradient_iff`: for any
  proof `hX` that $-\nabla f$ is an adapted pseudo-gradient, such as the
  one that Tau Ceti's `TauCeti.isAdaptedPseudoGradient_neg_mgradient`
  gives when the metric is Euclidean in a Morse chart at each critical
  point, `IsMorseSmaleGradient g f ↔ hX.IsMorseSmale`, both flows being
  `TauCeti.globalFlow` of the same field. With Tau Ceti's sufficient
  conditions for `IsMorseSmale` (such as
  `IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank`) this gives
  examples of the predicate.

### `Geometry/Manifold/Morse/GradientTrajectories.lean`

Morse theory only (Decisions 4 and 10). For a Morse function `f` on a
compact boundaryless manifold and any smooth Riemannian metric, for the
global flow of $-\nabla f$, with no adaptedness and no Euclidean Morse
charts:

- the stable and unstable sets of each critical point are embedded
  submanifolds, of dimension the coindex and the index, whose tangent
  spaces are the spans of the tangent cones used in
  `IsMorseSmaleGradient`. The sets themselves, and their local and
  global description, come from Tau Ceti: a nondegenerate critical point
  is a hyperbolic zero of $-\nabla f$ for every metric
  (`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_projection_exponential_bounds_neg_mgradient`,
  in `Morse/Linearization.lean`), so
  `ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`,
  `exists_localUnstableGraph_of_contMDiffAt`,
  `exists_stableSet_globalFlow_eq_iUnion_image` and
  `exists_unstableSet_globalFlow_eq_iUnion_image` apply to
  `TauCeti.globalFlow`. What the file proves is their embeddedness on a
  compact `M`, with `f` as a Lyapunov function, as
  `TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient`
  does on a vector space, together with their dimensions and the
  identification of their tangent spaces ([BanyagaHurtubise2004],
  Chapter 4);
- if `IsMorseSmaleGradient g f` holds, the spaces of broken trajectories
  between two critical points are compact topological manifolds with
  corners, the corner strata being the breakings ([Wehrheim2012]), by the
  route of *Corners for any metric* below;
- orientations of the unstable manifolds, and from them orientations of
  the spaces of trajectories, the data behind Tau Ceti's
  `TauCeti.MorseOrientation` for this field.

The building issue first checks how far Tau Ceti's files extend: the
adapted versions (`Stable/Broken/TrajectorySpace.lean`,
`Boundary/Integral.lean`), the hyperbolic zeros
(`Geometry/Manifold/VectorField/HyperbolicZero.lean` and
`HyperbolicZero/Global.lean`), the gradient flow
(`Geometry/Manifold/Morse/GradientFlow.lean`) and the metric gradient
(`Analysis/Calculus/Morse/MetricGradient/`). It may split the file into
these three steps.

#### Corners for any metric

[Wehrheim2012] (arXiv 1205.0713v1) builds charts only when the metric is
Euclidean in Morse coordinates near each critical point (Theorem 2.7, and
Remark 2.4), and deduces Theorem 2.3 for an arbitrary Morse–Smale pair
from a topological conjugacy with such a pair (Remark 1.2 (ii)); the proof
of the conjugacy that Remark 3.6 sketches uses structural stability of
Morse–Smale flows. Tau Ceti's charts for an adapted pseudo-gradient
(`Stable/Broken/Face/Chart.lean`, `Face/TwiceBroken.lean`,
`Face/Corner.lean`, `Gluing/Corner.lean`) cover one break in every index
difference and two breaks in a model, and read the flow in Morse boxes
where it is linear. The arbitrary metric is needed even at the vertex of
the calculation: `SmallHamiltonian/Corners.lean` works with the sum of $H$
and a function on the simplex, for a product metric that is not Euclidean
in a Morse chart (see *For `SmallHamiltonian/Corners.lean`* below).

Routes weighed:

1. *Conjugacy, as Wehrheim.* Needs structural stability of Morse–Smale
   gradient flows, which neither Tau Ceti nor the library has (no
   conjugacy, Hartman–Grobman or structural stability results), and then
   still charts at every corner for adapted fields. Several thousand lines
   before the first chart. Not taken.
2. *Topological linearization at each critical point* (Hartman–Grobman).
   A homeomorphism does not carry the transversality and the Lipschitz
   graphs that the box gluing reads, and a $C^1$ linearization does not
   exist in general (Tau Ceti's `Dynamics/LambdaLemma.lean` notes this).
   Not taken.
3. *Analytic gluing* with Fredholm theory of the linearized operator on the
   line. It proves more than the topological statement needs, with more
   analysis. Not taken.
4. *Straightened boxes and the nonlinear λ-lemma* (taken). Near a critical
   point, straighten the local stable and unstable manifolds onto two
   coordinate subspaces instead of linearizing the field, and replace the
   explicit passage map of Tau Ceti's split box (`TauCeti.splitPassage`,
   `TauCeti.splitPassage_toLp_smul`) by the graph transform of Tau Ceti's
   λ-lemma for maps that are not linear
   (`TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`,
   `Dynamics/LambdaLemma/Nonlinear.lean`, and its `C¹` form
   `ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`,
   in the root namespace).
   About 2500 lines in four files, below.

**The model.** The space of broken trajectories from `x` to `y` is the set
of records on countably many regular levels, Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryRecords` and
`morseBrokenTrajectorySpace` generalized to a flow along which `f`
decreases and whose critical points are hyperbolic, and applied to
`SymplecticGeometry.negGradientFlow g hf`
(`Morse/Gradient/BrokenTrajectory.lean`, #18095), with the number of breaks
of a record, the number of critical points other than `x` and `y` that it
passes through. Its unbroken stratum is `Morse/Gradient/Trajectory.lean`
(#18096).

**Manifolds with corners.** Tau Ceti has the depth of a point of a model
with corners (`ModelWithCorners.depthAt`, the number of vanishing
coordinates for the quadrant by
`ModelWithCorners.depthAt_modelWithCornersEuclideanQuadrant`), but it is
independent of the chart only on a `C¹` manifold
(`ModelWithCorners.depthAt_extend_eq_depth`), and it has no predicate for a
topological manifold with corners. So the statement gives the charts
themselves, in a form that says which coordinate belongs to which break
and how the others read the trajectory, and a charted space built from
them. No new predicate is introduced.

*Level charts.* Let `γ` be a broken trajectory from `x` to `y`, broken at
$c_1,\dots,c_k$ (in the order of the flow; $c_0=x$, $c_{k+1}=y$). Choose
for each segment $s=0,\dots,k$ a regular value
$b_s\in(f(c_{s+1}),f(c_s))$. Every broken
trajectory near `γ` meets each regular level once, so it has a point
$\gamma'(b_s)$ on $\{f=b_s\}$. Fix at `γ` the homeomorphism `e` of
`BoxChainData.exists_homeomorph_brokenEndChains`, read on levels as in
`IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`:
a broken trajectory $\gamma'$ near `γ` is the record of a chain $e(q)$ for
exactly one point `q` of its cube, and its box parameter
$\tau_j(\gamma')\in[0,a]$ at the break $c_j$ is the coordinate of `q.1`
that belongs to $c_j$, the box parameter of that chain at the box of
$c_j$, which vanishes exactly when $\gamma'$ breaks at $c_j$ (*The corner coordinates*, below).
For each `s`, let $\varphi_s$ be a `C¹`
map from a neighbourhood of $\gamma(b_s)$ in $\{f=b_s\}$ to
$\mathbb R^{d_s}$, $d_s=\operatorname{ind}c_s-\operatorname{ind}c_{s+1}-1$,
whose derivative at $\gamma(b_s)$ is invertible on the tangent space of
$W^u(c_s)\cap W^s(c_{s+1})\cap\{f=b_s\}$. Then

$$
\gamma'\mapsto\bigl((\tau_j(\gamma'))_{j\le k},\
(\varphi_s(\gamma'(b_s)))_{s\le k}\bigr)
$$

is a homeomorphism from a neighbourhood of `γ` onto a neighbourhood of its
image in $[0,\infty)^k\times\mathbb R^{n-k}$, with
$n=\operatorname{ind}x-\operatorname{ind}y-1$ (indeed $k+\sum_s d_s=n$).
So the corner coordinate of $c_j$ vanishes exactly at the trajectories
broken at $c_j$, and the other coordinates may be any `C¹` functions of the
points on the levels $b_s$ that are coordinates on the stratum of `γ`. The
charted space on `EuclideanQuadrant n` is built from such charts,
translated into the quadrant, so every chart of its atlas sends a broken
trajectory to a point whose depth is its number of breaks.

**Files** (under `Geometry/Manifold/Morse/Gradient/`):

- `Box.lean`: a box at a critical point `c` for any metric. A chart at `c`
  in which the local stable and unstable sets are the two factors of
  $E_s\times E_u$, from Tau Ceti's local graphs
  (`ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`,
  `exists_localUnstableGraph_of_contMDiffAt`, which are `C^n` with zero
  derivative at `c`). The Hessian of `f` at `c` is self-adjoint for $g_c$,
  so for the norm of $g_c$ on its positive and negative eigenspaces the
  derivative of the time-one map at `c` contracts $E_s$ and expands $E_u$,
  and the time-one map satisfies the hypotheses of the `C¹` λ-lemma. An
  orbit enters the box near the stable factor at most once, for norms such
  as those of $g_c$ for which the field crosses the faces transversally:
  `f` alone does not give this, since Tau Ceti's
  `TauCeti.IsAdaptedPseudoGradient.eq_of_flow_eq_of_norm_fst_eq` uses the
  linear flow of a Morse chart; here `f > f(c)` on the entrance face keeps
  the orbit near `c` between two entrances, and a cone condition for the
  field near its zero makes the stable norm strictly decrease along it.
  About 400 lines.
- `Passage.lean`: gluing through one box. It uses the λ-lemma in
  continuous time, for the flow and for the reversed flow, uniformly over
  the discs with a common Lipschitz bound, of
  `Dynamics/LambdaLemma/Flow.lean`, proved from Tau Ceti's graph
  transform since Tau Ceti states it for one disc. With it, for
  entrance discs that are Lipschitz graphs over $E_u$ and exit discs that
  are Lipschitz graphs over $E_s$, and each long transit time `t`, there is
  exactly one orbit segment of time `t` between them, depending
  continuously on `t` and on the discs, and tending to the broken pair as
  `t → ∞`: the form of Tau Ceti's
  `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs` for a field
  that is not linear, with $e^{-t}$ as gluing parameter. The contraction of
  Tau Ceti's proof stays; the exit point comes from the λ-lemma instead of
  `splitPassage_toLp_smul`.
- `CornerModel/`: gluing through `k` boxes. The exits of the glued
  segments of one box, together with the unstable set at $t=\infty$, form
  a family of Lipschitz graphs whose constants tend to zero; the flow
  between levels carries them into the next box, where the Morse–Smale
  condition makes the limit transverse to the stable factor, so they are
  again entrance discs with uniform constants. By induction on `k`, the
  closure of the chains with box parameters near a trajectory broken `k`
  times, with a box at each end that is not a maximum or a minimum, is
  homeomorphic to
  $[0,r_0]^k\times S$, the broken ones at the faces (*The base chart, the
  induction and the closing off*, below; the fixed discs, the exit disc and
  the level of `gluedChains` do not enter it). Tau Ceti's two-box model
  (`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`)
  uses the strict derivative of the explicit passage map
  (`TauCeti.hasStrictFDerivAt_toLp_smul_smul`), which the nonlinear case
  does not have; the Lipschitz control replaces it. About 700 lines.
- `Corners.lean`: the charts. Read a trajectory near one broken `k` times
  by its point on one level $b_s$ in each segment and by the box
  parameters $\tau_j$ of the chart of
  `BoxChainData.exists_homeomorph_brokenEndChains` (*Level charts*,
  above): near it, every broken trajectory breaks only at some of its
  critical points, and the points on the levels determine it (as
  `TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_eq_of_morseLevelPoint_eq`).
  The reading is then a homeomorphism onto a neighbourhood in the corner
  model, by `TauCeti.exists_homeomorph_cornerBall_of_injOn` (*The corner
  coordinates*, point 3, below). Injectivity off
  the stratum comes from the joint graph (a) and the injectivity (b) of
  that point, in `ParamChainNear/LevelGraph.lean`: the records of the
  chains on all the levels together form a graph of small slope over the
  product of the strata, and the joint record
  $F_\tau=(\varphi_s\circ R_s)_s$ is injective on it by the condition on
  the derivatives, though no single $\varphi_s$ need be. The map `Λ`
  comes from (c) of that point, in `ParamChainNear/LevelInverse.lean`.
  The data at the broken trajectory, the coordinates, and the hypotheses
  of (b) and (c) are built in files of their own (*The data at a broken
  trajectory and the assembly of the level charts*, below). Main
  statements:
  `SymplecticGeometry.IsMorseSmaleGradient.exists_levelChart` (the level
  charts above, for every choice of the levels and of the maps
  $\varphi_s$),
  `SymplecticGeometry.IsMorseSmaleGradient.exists_chartedSpace_brokenTrajectorySpace`
  (a charted space of level charts, for critical points `x`, `y` with
  `ind y < ind x`), and
  `SymplecticGeometry.IsMorseSmaleGradient.closure_trajectorySpace` (the unbroken
  trajectories are dense, the depth-zero points of a quadrant being dense).
  About 600 lines in `Corners.lean` itself, besides the files of that
  paragraph.

**The step through one more box (`ParamChainChart/`).** The induction of
the entry for `CornerModel/` runs on the chains with free last exit,
`SymplecticGeometry.BoxChainData.paramChains`. The step from the first
`k + 1` boxes to the first `k + 2` (#21546) assembles what
`Morse/Gradient/ParamChainExits.lean` proves
(`BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs`,
`BoxChainData.exists_eq_of_mem_paramChains_succ`,
`BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ_of_discs`)
with `ContinuousOn.exists_homeomorph_closure_image_of_injOn`
(`Topology/Homeomorph/Closure.lean`). It goes in new files under
`Morse/Gradient/ParamChainChart/` that build on `ParamChainExits.lean`,
since that file is past 1000 lines, as `CornerModel.lean` was. Below,
`Chains n` is `M × (Fin n → ℝ) × (Fin n → M × M)`, the initial part of a
chain `x` is `(x.1, Fin.init x.2.1, Fin.init x.2.2)`, the data `z`, `z'`,
`V`, `C`, `hC`, `A`, `m`, `h`, `ν`, `Γ'`, `h₁`, `τ₀`, `τ₁`, `δ₁'`, `ρ₂` are
those of `exists_continuousOn_mem_paramChains_succ`, and
`W = V.comap (LinearMap.inl ℝ _ _)` is its space of slices.

1. *The chains near the broken trajectory.* The step takes a set
   `G : Set (Chains (k + 1))` of chains with box parameters in `(0, a]`,
   given together with a map `P` that parametrizes it (point 4 below), and
   builds the next set from `G` alone, without `P` or `P'`:

   ```lean
   def BoxChainData.succChains (G : Set (Chains (k + 1)))
       (Γ : ∀ j, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable)
       (a δ : ℝ) (pr : (D.B (k + 1)).stable → W) : Set (Chains (k + 2)) :=
     {x | x ∈ D.paramChains Γ (Ioc 0 a) (k + 2) ∧
       x.init ∈ G ∧
       ‖pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)‖ ≤ δ}
   ```

   with `mem_succChains_iff`. So a chain of `succChains` continues a chain
   of `G`, and its last piece enters box `k + 1` at a point whose slice
   coordinate has norm at most `δ`. It needs no bound on the unstable
   coordinate of that point: a piece of box `k + 1` enters on its disc over
   the ball of radius `D.ρ₀ (k + 1)`, which the step sets to `ρ₂`. Here
   `NegGradientBoxChart.readStable x` is
   `B.stableEquivRange.symm ⟨B.P (B.q x), LinearMap.mem_range_self _ _⟩`,
   the stable coordinate of a point of `M` in a box chart, in
   `Gradient/Box/Basic.lean` next to `stableEquivRange`, with
   `readStable_read (hy : B.addL y ∈ B.q.target) : B.readStable (B.read y) = y.1`.
   The step takes for `pr` the slice coordinate that the first clause of
   `exists_continuousOn_mem_paramChains_succ` reads,
   `w ↦ Submodule.projectionOnto _ C hC ((D.B (k + 1)).stableEquivRange w - ⟨z', hPz'⟩)`.
   The induction of #21283 iterates `succChains`, starting from a set of
   chains through the first box that a chart parametrizes; the step itself
   holds for any such `G`.

2. *The disc at box `k + 1`.* It is fixed on every chain through the first
   `k + 1` boxes, from a member map `μ : Chains (k + 1) → X` on chains
   (point 4) and the discs `Γ'`:

   ```lean
   def BoxChainData.succDisc (μ : Chains (k + 1) → X) (Γ' : ℝ → X → W →
       (D.B (k + 1)).unstable → (D.B (k + 1)).stable) (pr : (D.B (k + 1)).stable → W) :
       M → (Fin (k + 1) → ℝ) → (Fin (k + 1) → M × M) → ℝ →
         (D.B (k + 1)).unstable → (D.B (k + 1)).stable :=
     fun x₀ τ p _ ↦ Γ' (τ (Fin.last k)) (μ (x₀, τ, p))
       (pr ((D.B (k + 1)).readStable (negGradientFlow g hf (D.T (k + 1)) (chainEnd x₀ p))))
   ```

   That is, the disc `Γ'` of the slice of the point to which the transition
   carries the exit of the chain. The disc family of the new chains is
   `Function.update Γ (k + 1) (D.succDisc μ Γ' pr)`; a lemma
   `paramChains_update_of_le`, like `paramChains_updateBox`, says that its
   chains through the first `j ≤ k + 1` boxes are those of `Γ`.
   - *The tie* (`succDisc_eq`): on a chain `P (τ, y, ν (τ k) (m (τ, y)) s u)`
     with `‖s‖ ≤ δ₁'` and `‖u‖ ≤ ρ₂`, the transition clause of `ν` carries
     the exit to `read (Γ' (τ k) (m (τ, y)) s u, u)`, `readStable_read`
     gives back `Γ' (τ k) (m (τ, y)) s u`, and the slice clause gives `s`
     from it. So the disc there is `Γ' (τ k) (m (τ, y)) s`, which is the
     hypothesis on `Γ` of `exists_continuousOn_mem_paramChains_succ`.
   - *Every chain is reached.* Let `x ∈ succChains G _ a' δ₁' pr`. Its
     initial part is `P (Fin.init τ', y, v)` with `y ∈ S` and
     `‖v‖ ≤ D.r k`, as `G` is the image of the positive part. Its last piece
     enters at `e = read (Γ' (τ' k) (m (Fin.init τ', y)) s u, u)`, where
     `s = pr (readStable e)` has `‖s‖ ≤ δ₁'` and `‖u‖ ≤ ρ₂`. The transition
     clause of `ν` sends the exit read from `ν (τ' k) _ s u` to the same
     point. The time-`D.T (k + 1)` map is injective, and so is `read` on the
     box `k` balls, into which `h` maps at `τ' k`
     (`IsBoxExitGraphs.mapsTo_closedBall`, which needs
     `τ' k ≤ Real.exp (-T₀)`; this holds as `τ' k ≤ a'`, by the choice of
     `a'` in point 3). So `v = ν (τ' k) _ s u`, and
     `exists_eq_of_mem_paramChains_succ` gives `x = P' (τ', (y, s), v')`.
   - Conversely, `P'` sends the positive part of its cube into
     `succChains`: its initial parts are values of `P` at positive
     parameters, and its last piece enters at a point read from
     `(Γ' _ _ s u, u)`, of slice `s`. These two inclusions are a lemma
     `image_eq_succChains`, which takes the exit graphs along `P` as
     `HasChainExitGraphs`, the facts about `σ` and `P'` as
     `BoxChainData.IsSuccOfDiscs`, and its other hypotheses in the form of
     those of `exists_eq_of_mem_paramChains_succ`.

3. *The new cube.* The parameter space of the step is `Y × W`, with
   `S' = S ×ˢ closedBall (0 : W) δ₁'`, and the free coordinate
   `v' ∈ closedBall 0 (D.r (k + 1))`: the cube is
   `(univ.pi fun _ ↦ Icc 0 a') ×ˢ (S' ×ˢ closedBall 0 (D.r (k + 1)))`, and
   its positive part has `Ioc 0 a'`. `S'` is compact when `S` is, as `W` is
   finite-dimensional. The bound is
   `a' = min (min a τ₃) (min (Real.exp (-T₀)) (Real.exp (-T₁)))`,
   which lies in `Ioc 0 a`. The term `Real.exp (-T₀)` is there because
   `IsBoxExitGraphs` bounds `h p τ` only for `τ ≤ Real.exp (-T₀)`, and
   neither `exists_continuousOn_mem_paramChains_succ` nor
   `HasChainExitGraphs` ties `a` to `T₀`. The statement uses the bounds
   `a`, `a'` on the box parameters, and `T' = -Real.log a' ≥ T = -Real.log a` is not
   written. The broken trajectory sits at `τ = 0`: for every `y ∈ S` and
   every `v'`, the chain `P' (0, (y, 0), v')` has the first point and the
   first `k + 1` pieces of `P (0, y, z)`. At `τ' (k + 1) = 0` the entrance
   coordinate `u` is `0`, and `ν 0 p 0 0 = z` by the transition clause,
   `Γ' 0 p 0 0 = stableEquivRange.symm ⟨z', hPz'⟩`, the hypothesis `hT`,
   `IsBoxExitGraphs.apply_zero` and the injectivity of `read`. This is the
   sense in which `S'` is a neighbourhood of the broken trajectory in its
   stratum: `S'` is a neighbourhood of `(y, 0)` whenever `S` is one of `y`
   (`prod_mem_nhds`, `closedBall_mem_nhds`), and by the faces the face
   `τ' = 0` of the cube goes to the chains of the closure that are broken
   at all `k + 2` boxes.

4. *The statement.* Two `Prop` structures bundle the hypothesis of the
   induction, for `P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains (k + 1)`
   and the cube `K = (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))`,
   with positive part `K⁺` (`Ioc 0 a` in place of `Icc 0 a`):
   - `BoxChainData.IsParamChart D Γ k a S G P`: `IsCompact S`, `0 < a`,
     `ContinuousOn P K`, `InjOn P K`, `P q ∈ D.paramChains Γ (Icc 0 a) (k + 1)`
     and `(P q).2.1 = q.1` for `q ∈ K`, `P '' K⁺ = G`, and the faces in the
     form of the hypothesis `hP` of
     `eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ_of_discs`.
     Its theorem `IsParamChart.exists_homeomorph` gives
     `e : K ≃ₜ closure G` with `e q = P q`, from
     `ContinuousOn.exists_homeomorph_closure_image_of_injOn` and the closure
     of the positive part of the cube;
   - `BoxChainData.HasChainExitGraphs D k a S P A m μ γ h T₀`: `IsCompact A`,
     `0 ≤ T₀`, `IsBoxExitGraphs (D.Φ k) (D.r k) (D.ρ₀ k) T₀ γ A h`,
     `ContinuousOn m`, `MapsTo m` into `A`, the exit clause `hPh` of
     `exists_continuousOn_mem_paramChains_succ`, and
     `μ (P (τ, y, v)) = m (τ, y)` on `K`.

   The theorem `BoxChainData.IsParamChart.exists_succ` takes the
   hypotheses of `exists_continuousOn_mem_paramChains_succ` on the boxes
   `k`, `k + 1`, with the two structures in place of their hypotheses on
   `P`, `m`, `h` and `A`, and, as that theorem does, those on the critical
   points and the charts as one structure `BoxChainData.IsSuccStep` (in
   `ParamChainSlope.lean`), and keeps its order of choices: there are `L'`
   and `T₂` such that for every time `T ≥ T₂`, every `z'` and `V` that `T`
   gives, there are `C` and `pr`, and then for every radius
   `r' ≤ D.r (k + 1)` at which `hread'`, `hΦ'`, `hΦc'`, the hypotheses
   `hS`, `hU` of the faces lemma (its `hread` follows from `hread'`) and
   `stableEquivRange.symm ⟨z', hPz'⟩ ∈ ball 0 r' \ {0}` hold, and for every
   neighbourhood `O` of the point that the flow for time `T` makes of the
   point read from `z`, it hides the
   rest: there are `δ₁' > 0` and `δ₂' > 0` such that for every
   `ρ₂ ∈ Ioc 0 (min δ₂' r')` and every box estimate at box
   `k + 1` of radius `r'` with slope bound at least `L'`, there are `τ₁ > 0`,
   `a' ∈ Ioc 0 a` with `a' ≤ τ₁`, `Γ'`, `P'`, `h₁`, `T₁` with
   `a' ≤ Real.exp (-T₁)`,
   `ε' > 0` and `ν` such that, for `D' = D.updateBox (k + 1) ρ₂ r' T` and
   `Γ₁ = Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)`, the structure
   `BoxChainData.IsSuccChart` (in `ParamChainChart/Succ.lean`) holds, with
   `S' = S ×ˢ closedBall 0 δ₁'` and the chains `D'.succChains G Γ₁ a' δ₁' pr`,
   whose named fields give, among others:
   `D'.IsParamChart Γ₁ (k + 1) a' S' (D'.succChains G Γ₁ a' δ₁' pr) P'`;
   `D'.HasChainExitGraphs (k + 1) a' S' P' (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') m' μ' γ' h₁ T₁`,
   with `m' (τ', (y, s)) = (τ' (Fin.last k).castSucc, m (Fin.init τ', y), s)`,
   `γ' q = Γ' q.1 q.2.1 q.2.2`,
   and `μ' x` the triple of `x.2.1 (Fin.last k).castSucc`,
   `μ x.init` and
   `pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)`;
   the clause on the broken trajectory of point 3; the transition clause of
   `ν` and the slice clause `pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2` for
   `q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁'` and `‖u‖ ≤ ρ₂`; the bound
   `MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (ball 0 r' \ {0})` of
   the discs for the same `q`; the covering of
   `closedBall z ε'` by `ν τ p` over `‖s‖ ≤ δ₁'`, `‖u‖ ≤ ρ₂` for
   `τ ∈ Icc 0 a'` and `p ∈ A`; and the reachability
   clause of `exists_continuousOn_mem_paramChains_succ` for the chains of
   `D'.paramChains Γ₁ (Icc 0 a') (k + 2)`, with the slice `s` of the
   chain equal to `pr` of the stable reading of its last entrance point.
   Besides the structure, every chain `P' q`, for `q` in
   `(univ.pi fun _ ↦ Icc 0 a') ×ˢ (S' ×ˢ closedBall 0 r')`, enters box
   `k + 1` at a point of `O`. So the conclusion
   has the form of the hypothesis at the next box. Its proof applies
   `exists_continuousOn_mem_paramChains_succ` with `I = Icc 0 a`
   (and
   moves the chains to `Icc 0 a'` by a lemma that a chain of `pieceChains`
   with parameters in `I` whose parameters lie in `J` is a chain with
   parameters in `J`), the tie
   `succDisc_eq`, `image_eq_succChains`, and the faces lemma. If it goes over
   the 200 lines of the `longDeclaration` linter, the construction of the
   two structures from the data that the step gives goes into a lemma of its
   own.

**The base chart, the induction and the closing off (#21283).** The
theorem for every `k` puts a box at each critical point of the broken
trajectory, its two ends included, unless the start `x` is a maximum or the
end `y` a minimum of `f` (point 4 treats those ends). For a trajectory from
`x` to `y` broken at `k` critical points, box `0` sits at `c 1 = x`, boxes
`1, …, k` at the breaks `c 2, …, c (k + 1)`, and box `k + 1` at
`c (k + 2) = y`; `c 0` is not used. No break is a maximum or a minimum,
since an orbit runs into it and another leaves it. The chains start at the
first box instead of on a level, so the conditions `f x₀ = a` and
`x₀ ∈ unstableSet (c 0)` of `gluedChains` do not occur, and they are
closed off at `y` by the face `τ (k + 1) = 0` instead of the exit disc
`η`. The chains are those of `paramChains`; `gluedChains`,
`closedChains` and `closedParamChains` stay in `CornerModel/` but the
final theorem does not use them.

1. *The base chart* (`BoxChainData.exists_isParamChart_zero`). Fix a
   compact set `S` of stable vectors `y` of box `0` with
   `0 < ‖y‖ ≤ D.r 0`, and give box `0` the horizontal disc through the
   stable coordinate of the entrance point,
   `Γ 0 p _ _ _ _ = (D.B 0).readStable (negGradientFlow g hf (D.T 0) p)`.
   Point 4 takes `S = {y₀}` for one vector `y₀`, unless `x` is a maximum.
   The text below writes `y₀` for a point of `S`. The
   hypotheses are those of `exists_continuousOn_mem_boxPieces_univ` at box
   `0`, with the estimates of `D.Φ 0` taken as one `FlowSlabEstimates`, the
   hypotheses `hS`, `hU` and the injectivity of `read` of
   `eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces` at box
   `0`, and `D.ReadsFlow`. Apply `exists_continuousOn_mem_boxPieces_univ`
   with `X = (D.B 0).stable`, `A = S` and `γ' y = fun _ ↦ y` (Lipschitz
   with constant `0`); it gives `T`, `F`, `h`, `w`. Then, with
   `Y = (D.B 0).stable`, `a = Real.exp (-T)`, `T₀ = T`,
   `P (τ, y, v) = (negGradientFlow g hf (-D.T 0) (F (τ 0, y, v)).1, τ,
   fun _ ↦ F (τ 0, y, v))`, `m q = q.2`,
   `μ x = (D.B 0).readStable (x.2.2 0).1`, `γ y = fun _ ↦ y` and
   `G = {x ∈ D.paramChains Γ (Ioc 0 a) 1 | μ x ∈ S}`, the
   conclusion is `D.IsParamChart Γ 0 a S G P ∧
   D.HasChainExitGraphs 0 a S P S m μ γ h T` together with the broken
   chain `P (0, y₀, v) = (negGradientFlow g hf (-D.T 0) e, 0, fun _ ↦ (e,
   (D.B 0).read (0, v)))`, `e = (D.B 0).read (y₀, 0)`, and that every
   `x ∈ D.paramChains Γ (Icc 0 a) 1` with `μ x ∈ S` is `P q` for a point
   `q` of the cube. So the first point
   is the image of the entrance point under the flow for time `-D.T 0`,
   which makes the transition clause of `pieceChains` hold by definition.
   The disc `Γ 0` on the chain `P (τ, y, v)` is `γ y`, by `readStable_read`.
   The image of the positive part is all of `G` by the clause of
   `exists_continuousOn_mem_boxPieces_univ` that reaches every piece;
   injectivity reads `τ` from `snd_fst` and `v` from the exit point, as
   `read` is injective on the box; the faces are
   `eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces`, which
   needs `γ' y₀ 0 = y₀ ≠ 0`; `apply_eq` is `readStable_read`. About 200
   lines, in a new file `Morse/Gradient/ParamChainBase.lean` that imports
   `ParamChainChart/Basic.lean`, and through it `ParamChainChart/ExitGraphs.lean`.

2. *The induction* (`BoxChainData.exists_isParamChart_of_brokenChain`, for
   every `n`, in a new file `Morse/Gradient/ParamChainInduction.lean`). It
   applies the base chart and then `IsParamChart.exists_succ` at the boxes
   `0, …, n`. It takes what it asks, but the conditions on `D.ρ₀ 0` and
   on the base set, as one hypothesis `BoxChainData.IsBrokenChainSetup`.
   What it asks at box `j + 1`:
   - the Morse data: `c (j + 1)`, `c (j + 2)` critical, the chart
     hypotheses at box `j` and at box `j + 1`, the reading of box `j + 1`
     and of its axes, and `IsBoxFlow (D.Φ (j + 1)) δ` for every small
     enough `δ > 0`, apart from the box estimates below; these and the
     box estimates form one hypothesis on box `j`, which
     `IsBrokenChainSetup` holds for every `j < n` and
     `exists_succ_of_brokenChain` takes. No continuity hypothesis on `Φ`
     is taken: the `continuousOn` field of `IsBoxFlow` gives it;
   - the broken trajectory: a point of the orbit from `c (j + 1)` to
     `c (j + 2)`, for each `j`. The induction picks on it the exit vector
     `z j` of box `j`, close enough to `c (j + 1)` for `hzδ` and `hzρ`,
     and gives `hz`, that the orbit through `z j` tends to `c (j + 2)`.
     It takes `L'` and `T₂` from `exists_succ`, chooses the radius
     `r (j + 1)`, and then a time `T ≥ T₂` at which the entrance vector
     `z' (j + 1)` has `‖z' (j + 1)‖ < ρ'` and meets `hR` at that radius;
     the transition equation and these two bounds are premises inside the
     conclusion of `exists_succ`, not its hypotheses. The data `Ψ`, `V`
     are determined by their equations, and the complement `C` and `pr`
     come out of the conclusion of `exists_succ`, so they are not
     hypotheses either;
   - the box estimates of box `j + 1` in the form that
     `exists_flowBoxEstimates_comp_negGradientFlow_comp_symm` and
     `exists_box_estimates_comp_negGradientFlow_one_comp_symm` give them:
     for every slope bound `σ` there are constants with slope bound
     `S₁ ≥ σ` and `r₀ > 0` such that the estimates hold on every box of
     radius `r ∈ Ioc 0 r₀`. The step picks `L'` itself, and the estimates
     at that slope only hold on small boxes, so the induction also picks
     the radius `r (j + 1)` after `L'`.

   This last point fixes an order of choices that the first merged step did
   not have: it picked `L'` after the whole of `D`,
   radius `D.r (j + 1)` included, while the box estimates for slope `L'`
   need a radius chosen after `L'`. The slope bound comes from
   `exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow`, which
   does not see `D.r (j + 1)`, but it depends on the entrance vector
   `z' (j + 1)`, and `hR` asks `‖z' (j + 1)‖ < D.r (j + 1)`. So the
   induction needs a slope bound that serves every entrance vector on the
   broken orbit near `c (j + 2)`: the tangent spaces of the unstable set of
   `c (j + 1)` carried along the stable set of `c (j + 2)` towards it have
   linear slices of bounded slope (the slope decreases under the linear
   flow of the box). The first building part below proves this and states
   `exists_succ` in the order `∃ L', ∀ r'`, with the radius of box `j + 1`
   updated together with `ρ₀ (j + 1)`. The order at box `j + 1` is then:
   the slope bound, the radius `r (j + 1)`, the time `D.T (j + 1)` long
   enough that the orbit through `z j` (chosen before) enters that radius
   at `z' (j + 1)`, the step, and the exit vector `z (j + 1)` on the next
   orbit inside that radius.

   How the data change from box to box: the step at box `j + 1` updates
   `ρ₀ (j + 1)`, `r (j + 1)` and `T (j + 1)` of `D` (all three at once, by
   `BoxChainData.updateBox`) and `Γ` at `j + 1` by `succDisc`; the boxes
   `i > j + 1` are not touched, and `paramChains_updateBox` and
   `paramChains_update_of_le` say that the chains through the first
   `j + 1` boxes do not change. The parameter
   spaces are `Y 0 = (D.B 0).stable` and `Y (j + 1) = Y j × W j`, with `W j`
   the slice space of box `j + 1`, all in the universe of `E`; the
   statement quantifies `∃ Y : Type u` with `E : Type u`. The set of chains
   is the iterate: `G 0` the set `G` of the base chart and
   `G (j + 1)` the set `succChains (G j) Γ a' δ₁' pr` of the step, cut by
   the hyperplane condition of point 3. The conclusion is, for the data
   `D'`, `Γ'` at the end: `D.IsGluingTower x S₀ w ρ₀' r' T' Γ' n a S G P …`,
   with `S₀` the stable vectors of the base chart and `w j` the exit
   points from which the steps start,
   which makes the chart through the first `k + 2` boxes, for each
   `k < n`, the step from the chart through the first `k + 1` boxes, with
   what `IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds` asks of
   them but the reading of the flow, and gives
   `D'.IsGluingChart Γ' n a S G P …` (which bundles
   `D'.IsParamChart Γ' n a S G P` and `D'.HasChainExitGraphs n a S P …`);
   the broken chain at `τ = 0`; and that `D'` agrees with `D` but for
   `ρ₀`, `r` and `T` at the boxes `1, …, n`, and `Γ'` with `Γ` at box `0`.
   The field `a ≤ Real.exp (-T₀)` is not added to `HasChainExitGraphs`:
   the base chart has `a = Real.exp (-T)` and the step gives
   `a' ≤ Real.exp (-T₁)`, so the `min` in `a'` costs nothing.

3. *The slices along the flow.* Each slice space `W j` contains the
   direction of the field at the entrance point `z' (j + 1)`: the field is
   tangent to both the unstable set of `c (j + 1)` and the stable set of
   `c (j + 2)`. So the slices of one segment overcount by the shift along
   the orbit, and the closure of `succChains` has one dimension more for
   each slice space than the trajectories. The induction takes at box
   `j + 1` the compact set `B j = closedBall 0 δ₁' ∩ H j` of slices, `H j`
   a complement in `W j` of the line spanned by that direction, in place of
   `closedBall 0 δ₁'`. This needs only that a chart restricts:
   `IsParamChart.mono` (for a compact
   `S₀ ⊆ S`, with `G` replaced by the image of the positive part over
   `S₀`), in `ParamChainChart/Basic.lean`, and `HasChainExitGraphs.mono`, in
   `ParamChainChart/ExitGraphs.lean`. The chains left out are those
   whose slice coordinate is moved along the flow out of `H j`; point 4
   says how the induction accounts for them.

4. *The final theorem* (`BoxChainData.exists_homeomorph_brokenEndChains`,
   in `ParamChainEnds.lean`). Take a trajectory from `x` to `y` broken
   at `k` critical points. Each of its critical points gets a box, except
   `x` if it is a maximum and `y` if it is a minimum, so there are `k + 2`,
   `k + 1` or `k` boxes, numbered along the trajectory and sitting at
   `c 1, c 2, …`. Apply the induction with that many boxes and restrict the
   homeomorphism of `IsParamChart.exists_homeomorph` to the compact subset
   of the cube that the ends below describe:
   - `x` not a maximum, so `manifoldMorseIndex 𝓘(ℝ, E) f x <
     Module.finrank ℝ E` and box `0` sits at `x`: the base chart has
     `S = {y₀}` for a stable vector `y₀ ≠ 0`, and the subset asks
     `τ 0 = 0`. The first piece is then broken at `x`, so the chain leaves
     the first box on the unstable set of `x`.
   - `x` a maximum: box `0` sits at the first break, or at `y` if `k = 0`.
     A maximum has no stable vector, which the faces of the base chart
     need, and a box at it is not wanted either: its unstable set is open,
     so every chain near the given one starts on an orbit from `x`. The
     base chart takes for `S` a compact neighbourhood of the stable
     coordinate `y₀` of the entrance point of the given orbit into box `0`
     in `y₀ + H₀`, `H₀` a complement in the stable space of box `0` of
     the line along which the field points at that entrance point, as
     point 3 does for the slices. It is small enough that `0 ∉ S` and that
     the first points of the chains of `P` lie in the unstable set of `x`.
   - `y` not a minimum, so `0 < manifoldMorseIndex 𝓘(ℝ, E) f y` and the
     last box sits at `y`: the subset asks that its box parameter and the
     last free coordinate `v'` be `0`. The last piece is then broken at `y`,
     so the chain enters the last box on the stable set of `y`.
   - `y` a minimum: the last box sits at the last break, or at `x` if
     `k = 0`, and a box at `y` is not needed, since the stable set of `y` is
     open. The subset asks that `v'` lie in a compact neighbourhood of the
     exit vector `z₀` of the given orbit in `z₀ + H₁`, `H₁` a complement
     in the unstable space of the last box of the line along which the
     field points at that exit point, small enough that every exit point it
     gives lies in the stable set of `y`.

   The conclusion: there are `a > 0`, compact sets `S` and `K` and a homeomorphism
   `e` from `(univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K)` onto that set of
   chains, with the properties of `BoxChainData.IsBrokenEndChainsChart`,
   such that `e (τ, s, v)` is the value at `(τ', s, v)` of the
   chart `P` of the induction, which the theorem returns with its
   `IsGluingTower`, where the box parameters `τ'` are `τ` with a `0`
   put first if `x` has a box and last if `y` has one, so that for
   `τ j > 0` the piece of the `j`-th break is an orbit segment of box time
   `-Real.log (τ j)` (`boxPieces_of_pos`), and `τ j = 0` exactly when that
   piece is broken at that break (the faces of `IsParamChart`). The given
   broken chain is a value of `e` at `τ = 0`. The case
   of no break, `k = 0`, is covered when `x` or `y` has a box: the base
   chart and at most one step, and `e` is a homeomorphism from `S ×ˢ K` onto
   unbroken chains from `x` to `y` near the given one. When `x` is a
   maximum, `y` a minimum and `k = 0`, there is no box: the trajectories
   from `x` to `y` meet a level between `f y` and `f x` in an open subset
   of it, which `Corners.lean` reads directly.

   The image of `e` is not a neighbourhood of the broken chain among
   chains: the cut of point 3 and the ends above keep one chain for each
   nearby broken trajectory and leave out the chains moved along the flow.
   So the induction carries the reachability clause of
   `exists_continuousOn_mem_paramChains_succ` up to that move. Every chain
   of the final `D'` near the broken one, with box parameters in
   `[0, a]`, has a partner on the same orbits: its first point and its
   entrance points moved along their orbits by small times, its box
   parameters changed to match, so that each slice coordinate lies in
   `H j`, and at an end without a box the coordinate of `S` lies in
   `y₀ + H₀` or `v'` in `z₀ + H₁`. The partner is a value of `P`. It is
   unique near the broken chain, since the field at `z' (j + 1)` is not in
   `H j` (nor in `H₀`, `H₁` at the ends), and comes from the clause for the
   slices in `closedBall 0 δ₁'`, which the restated step keeps. What `Corners.lean` gets: the map from the cube to broken
   trajectories, sending `(τ, s, v)` to the orbits that `e (τ, s, v)` runs
   along, is a homeomorphism onto a neighbourhood of the given broken
   trajectory among the broken trajectories from `x` to `y`. It is
   injective by the uniqueness of the partner, its image is a
   neighbourhood by the clause, and its inverse is continuous as the cube
   is compact.

5. *The split of #21283*, in this order, each about 150 to 400 lines:
   - the order of choices of point 2: the slope bound along the broken
     orbit, and `IsParamChart.exists_succ` with `L'` before the radius of
     box `k + 1`, keeping the reachability clause of
     `exists_continuousOn_mem_paramChains_succ` (in `ParamChainSlope.lean`,
     and `IsParamChart.exists_succ` in `ParamChainChart/Succ.lean`);
   - the base chart of point 1 (`ParamChainBase.lean`);
   - the restriction lemmas of point 3 and the induction of point 2, with
     the reachability up to the move along the flow of point 4
     (`ParamChainInduction.lean`), blocked by the first two;
   - the final theorem of point 4, with its four kinds of ends and the
     neighbourhood of broken trajectories (`ParamChainInduction.lean`, or
     a file of its own if that one passes 800 lines), blocked by the third.
   `CornerModel/` and `ParamChainChart/` take
   none of it but the restated step.

**The corner coordinates (#26945).** The corner coordinate that the level
charts give the break $c_j$ is the box parameter of the chain that records
the trajectory at the box of $c_j$, as *Level charts* says: $e^{-t}$ for
the time `t` that the chain spends in that box. It is the analogue, for any
metric and the boxes of the library, of the gluing parameter $e^{-T_i}$ of
[Wehrheim2012], Theorem 2.7 (iv), where $T_i$ is the time that the
trajectory spends in a fixed neighbourhood of $q_i$ on which the metric is
Euclidean in Morse coordinates. The library considered, and does not take,
the transit time between two regular levels on either side of $c_j$
(point 2).

1. *The coordinates.* Let `e` be the homeomorphism of
   `BoxChainData.exists_homeomorph_brokenEndChains` at `γ`, on the cube
   `(univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K)`. By
   `IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`
   (`ParamChainNear/Chart.lean`), the map that sends a point `q` of the
   cube to the record of `e q` on the levels is a homeomorphism onto a
   neighbourhood of `γ` among the broken trajectories from `x` to `y`.
   Write `q(γ')` for its inverse, and $\tau_j(\gamma')$ for the
   coordinate of `q(γ').1` at $c_j$. It is continuous, lies in `[0, a]`,
   and vanishes exactly when $\gamma'$ breaks at $c_j$: at a zero, the
   piece of that box is broken at $c_j$ (the field `eq_zero_iff` of
   `IsParamChart`), and at a positive value it is an orbit segment of box
   time `-Real.log τ` (`boxPieces_of_pos`), which does not pass through
   $c_j$. The transit time $T_j$ between the levels of the entrance and the
   exit point of that box on the chain of `γ`, read through
   `chainLevelPoints` and `Flow.brokenTrajectoryTransitTime`, keeps the
   properties that `ParamChainNear/Basic.lean` gives it: $e^{-T_j}$ is
   continuous near `γ`, tends to `0` at `γ`
   (`IsGluingTower.tendsto_expNeg_brokenTrajectoryTransitTime_entrance_exit`),
   and $T_j$ is infinite exactly at the trajectories broken at $c_j$
   (`IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff`).
   The charts do not use it.
2. *Why not the transit times.* In the logarithmic box times
   $t_i=-\log\tau_i$, the transit time is $T_j=t_j+\kappa_j$, with a
   correction $\kappa_j$ that reads the entrance and the exit point of the
   box of $c_j$ and is continuous and bounded (`LevelTransit.lean`). For
   $e^{-T}$ to be a coordinate, $t\mapsto t+\kappa(t,w)$ must be injective
   at each point `w` of `S ×ˢ K`, which holds when $\kappa(\cdot,w)$ is
   $\theta$-Lipschitz for the sup norm with $\theta<1$; for the level
   chart, the coordinates $\varphi_s$ must moreover separate points at
   equal transit times, which needs $\kappa$ to be Lipschitz in `w` too.
   The entrance and exit points of a box move with every box time and with
   `w`. The one-box estimates
   (`exists_forall_norm_sub_le_mul_abs_sub_of_mem_boxGluingPairs`,
   `NegGradientBoxChart.eventually_exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs`)
   control the motion in the box's own time, uniformly over the discs; but
   the entrance disc of a box follows the earlier boxes through the member
   map of `HasChainExitGraphs` and `succDisc`, which are only continuous,
   and its exit point follows the next box through `ν`. A bound would need
   a new field of `IsGluingTower`: the entrance and exit points of each
   box Lipschitz in the logarithmic box times, with constants that tend to
   `0` as the times grow, and Lipschitz in `w`. Each step of
   `IsParamChart.exists_succ` would have to prove it, from a Lipschitz
   bound on the exit graphs of `IsBoxExitGraphs` in the box parameter,
   which that structure does not state, and on `ν`. That restates the
   whole induction for a property that the library does not use: it gives
   topological charts only (the entry of `ERRATA.md` cited under
   *Differences from [Wehrheim2012]*, below), and any continuous coordinate
   that vanishes exactly at the break serves as a corner coordinate. Not
   taken. At fixed box parameters, the control in `w` alone needs no such
   field (point 3).
3. *The statement for `Corners.lean`.* No new homeomorphism is needed:
   the one of point 1 is the chart in the corner coordinates, for every
   `k`. For `k = 0` the cube is `S ×ˢ K` and there is no corner coordinate.
   `Corners.lean` applies `TauCeti.exists_homeomorph_cornerBall_of_injOn`
   with `ι = Fin k`, `F` the product of the spaces $\mathbb R^{d_s}$, the
   point `γ`, the map
   $\Xi(\gamma')=((\tau_j(\gamma'))_j,(\varphi_s(\gamma'(b_s))-\varphi_s(\gamma(b_s)))_s)$,
   and for `N` the image of a smaller cube about the point of `γ`, a
   compact neighbourhood of `γ` by point 1. Continuity comes from point 1
   and the continuity of the points on levels, `hnonneg` from
   $\tau_j\ge0$, `hw0` from `γ` being the value of `e` at `τ = 0`. Since
   the first component of $\Xi$ is the box parameter, `hinj` and `hΞΛ`
   are statements at fixed box parameters. Notation: $d_s$ is the
   dimension of the stratum $\Sigma_s$ of `γ` on the level $b_s$, the
   points of that level on trajectories from $c_s$ to $c_{s+1}$ (so
   $d_s=\operatorname{ind}c_s-\operatorname{ind}c_{s+1}-1$ and
   $\sum_s d_s=\dim(S\times K)$); `w₀` is the point of `S ×ˢ K` with
   `e (0, w₀)` the chain of `γ`; $R_s(\tau,w)$ is the point of the chain
   `e (τ, w)` on the level $b_s$ (`chainLevelPoints`), read in the
   extended chart at $\gamma(b_s)$; and $F_\tau(w)=(\varphi_s(R_s(\tau,w)))_s$.
   What #20641 provides, in this order:
   - *(a) The joint graph.* For every `δ > 0` there are `a' > 0` and a
     neighbourhood `W` of `w₀` in `S ×ˢ K` such that for every `τ` in
     `[0, a'] ^ k`, every `w, w'` in `W` and every `s`, the difference
     $R_s(\tau,w)-R_s(\tau,w')$ lies within
     $\delta\max_{s'}\lVert R_{s'}(\tau,w)-R_{s'}(\tau,w')\rVert$ of the
     tangent cone (`TauCeti.mtangentConeAt`) of $\Sigma_s$ at
     $\gamma(b_s)$. The bound on the right is the joint one,
     over all levels: for `k ≥ 1` the points on one level do not form a
     graph over $\Sigma_s$ by themselves, since at fixed `τ` the chains
     form a family of dimension $\sum_s d_s$; it is the record
     $(R_s)_s$ that is a graph over $\prod_s\Sigma_s$, with slope at most
     `δ`. At `τ = 0` the records lie on the strata, and (a) holds as
     they are `C¹` submanifolds of the levels.
   - *(b) Injectivity.* If each $\varphi_s$, read in the chart at
     $\gamma(b_s)$, has a strict derivative at that point whose norm on
     the tangent cone of $\Sigma_s$ is bounded below by some `c > 0`, then
     there are `a' > 0` and a neighbourhood `W` of `w₀` such that
     $F_\tau$ is injective on `W` for every `τ ∈ [0, a'] ^ k`. On each
     level, apply `HasStrictFDerivAt.exists_eq_of_infDist_le_of_apply_eq`
     (`Analysis/Calculus/FDeriv/ConeLowerBound.lean`) to $\varphi_s$ at
     the image of $\gamma(b_s)$, with `C` the tangent cone of $\Sigma_s$,
     which contains `0` and on which the derivative is bounded below by
     `c`. It gives $\delta_s > 0$ and a neighbourhood $U_s$ of the image
     of $\gamma(b_s)$ in which two points with the same value of
     $\varphi_s$ are equal once their difference lies within $\delta_s$
     times its norm of `C`. Take `a'` and `W` from (a) for a `δ` below
     every $\delta_s$, and shrink them, by the continuity of the points on
     levels, so that the records of `[0, a'] ^ k ×ˢ W` lie in the $U_s$.
     On the level where the difference of two records is largest, (a)
     puts it within `δ` times its own norm of the tangent cone, so it
     vanishes when the values of $\varphi_s$ agree; hence the records
     agree on every level. The constant behind it is that of
     `HasStrictFDerivAt.exists_mul_norm_sub_le_norm_sub_of_infDist_le`:
     for $c'<c$, the norm of a difference grows by at least $c'$ when
     $(c+\lVert D\varphi_s\rVert)\delta_s$ plus the remainder of the
     strict derivative on $U_s$ is at most $c-c'$; a $\delta_s$ chosen
     from $\lVert D\varphi_s\rVert$ alone leaves the $c\delta_s$ term.
     Records equal on every level come from one point of the cube by
     `BoxChainData.IsGluingTower.exists_forall_eq_of_chainLevelPoints_eq`.
     This gives `hinj` on the image of `[0, a'] ^ k ×ˢ W`.
   - *(c) The map `Λ`.* If $F_0$, the record of the broken chains
     `e (0, w)` read through the $\varphi_s$, is injective on a compact
     neighbourhood `W` of `w₀` and maps it onto a neighbourhood of
     $F_0(w_0)$, which holds when each $\varphi_s$ restricts to a chart
     of $\Sigma_s$ near $\gamma(b_s)$, since the face
     `τ = 0` of the chart is a neighbourhood of `γ` among the trajectories
     broken at every $c_j$ (point 1), then for `(τ, ξ)` near `0` with all
     $\tau_j\ge0$ there is `w` in `W` with $F_\tau(w)=F_0(w_0)+\xi$, and
     `w → w₀` as `(τ, ξ) → 0`. `Λ (τ, ξ)` is the broken trajectory of
     `e (τ, w)`; so $\tau(\Lambda(\tau,\xi))=\tau$ by point 1, $\Xi$
     of it is `(τ, ξ)`, and it tends to `γ`, which are `hΞΛ` and `hΛ`.
     The existence needs no graph: $F_\tau\to F_0$ uniformly on the
     compact `W` as `τ → 0`, by the continuity of `e`, and $F_0$ is a
     homeomorphism of `W` onto its image, which contains a closed ball of
     radius `2ρ` about $F_0(w_0)$. For $\lVert F_\tau-F_0\rVert<\rho$ and
     $\lVert\xi\rVert\le\rho$, the map
     $v\mapsto v-F_\tau(F_0^{-1}(v))+F_0(w_0)+\xi$ sends that ball into
     itself, and a fixed point, by Tau Ceti's
     `TauCeti.brouwerFixedPoint_closedBall`
     (`AlgebraicTopology/Singular/BrouwerFixedPoint.lean`), is
     $F_0(w)$ for a solution `w`. The choice of `w` need not be
     continuous: the Tau Ceti theorem asks none of `Λ`. This replaces the
     transit times $e^{-T_j(\Lambda s)}=s_j$ of #20641 by
     $\tau(\Lambda(\tau,\xi))=\tau$.

   *Where the slope bound of (a) comes from.* Not from the tower: the
   member map of `HasChainExitGraphs` and `succDisc` are only continuous,
   and `eventuallyFlatOn` of `IsBoxExitGraphs` bounds the slope of each
   exit graph in the unstable coordinate of its own box only. (a) is a
   property of the chains as sets: every chain `e (τ, w)` with $\tau_j>0$
   runs through box `j` along an orbit segment of box time
   $-\log\tau_j$ (`boxPieces_of_pos`), and through a box with
   $\tau_j=0$ along a broken pair, whose entrance point lies on the stable
   axis and whose exit point on the unstable axis. So no field of
   `IsGluingTower`, `IsBoxExitGraphs` or `IsParamChart.exists_succ` is
   added, and the induction is not restated. Two estimates give (a):
   - *One box, boundary data* (a new file
     `Analysis/Calculus/Morse/Gluing/BoundaryData.lean`, theorem
     `SymplecticGeometry.exists_forall_norm_sub_le_of_flow_mem_box`). For a
     flow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` with the box and slab
     estimates of the forward flow and, through `Prod.swap`, of the
     reversed flow (the last two clauses of
     `exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`,
     `Box/LambdaLemma.lean`), whose time-`h` maps move a point by `O(h)`
     in `Eᵤ` and by `O(h ‖x‖)` in `Eₛ` (the hypothesis of
     `TransitTime.lean`): for every `θ > 0` there is `T₀` such that any
     two orbit segments from `p` over `[0, t]` and from `p'` over
     `[0, t']` that stay in the box, with `t, t' ≥ T₀`, satisfy
     $\lVert p_u-p'_u\rVert+\lVert(\Phi_tp)_s-(\Phi_{t'}p')_s\rVert\le
     \theta(\lVert p_s-p'_s\rVert+\lVert(\Phi_tp)_u-(\Phi_{t'}p')_u\rVert+|t-t'|)$,
     with the subscripts `s`, `u` for the two factors: the free data of
     the boundary value problem, the stable coordinate at the entrance and
     the unstable one at the exit, control the other two with a small
     constant. For `t = t'` the proof runs the cone recursions of
     `norm_fst_flow_sub_le_and_norm_snd_sub_le` forward and backward in
     time; with slope bounds `S`, `S'` such that `1 ≤ S S'`, the
     difference at a whole time near either end lies in one of the two
     cones, and either one cone half gives the estimate, or the other
     does after a bounded number of steps of a time-one map, Lipschitz on
     the box. The term in
     `|t - t'|` then comes as in
     `exists_forall_norm_sub_le_mul_abs_sub_of_mem_boxGluingPairs`. It is
     the estimate in the boundary data of the orbits of
     `exists_forall_flow_mem_box_and_flow_mem_graph`, whose existence and
     uniqueness the library has.
   - *All boxes at once* (a new file
     `Morse/Gradient/ParamChainNear/LevelGraph.lean`, theorem
     `BoxChainData.IsGluingTower.exists_forall_infDist_sub_mtangentConeAt_le`,
     statement (a)). Both ends of each box lie on hypersurfaces that are
     fixed for that box, transverse to the flow and independent of `τ`.
     The entrance point into box `j + 1` lies on its slice of *The base
     chart, the induction and the closing off*, point 3: the points near
     the entrance point of `γ` whose slice coordinate
     `pr ∘ readStable` lies in `H`. That coordinate is `C¹` there, and its
     derivative along the field spans a complement of `H` (the hypotheses
     `hπ`, `hK` of the step of `IsGluingTower`). The exit point of box `j`
     is carried to that entrance point by the fixed map
     `negGradientFlow g hf (T (j + 1))` (the transition clause of
     `pieceChains`). So it lies on the preimage of that slice under this
     map, a fixed hypersurface through the exit point of `γ`, transverse
     to the flow. At the ends, point 4 puts the entrance into box `0`
     on `y₀ + H₀` when `x` is a maximum, and the exit from the last box on
     `z₀ + H₁` when `y` is a minimum; the other end boxes are broken. Two
     chains with the same `τ` cross box `j` in the same box time
     $-\log\tau_j$, so the first estimate is needed only at `t = t'`, in
     the form `exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le` of
     `BoundaryData.lean`, and no term in `|t - t'|` occurs. The library
     does not carry the exit points to a transversal along their orbits
     in a time that depends on the point: the part of the exit difference
     along the orbit would go into that time, and no bound by the carried
     points holds, not even in the linear model (#27202).
     The flow of the segment `j` carries the chain from the exit
     hypersurface of box `j` through the level $b_j$ to the slice of box
     `j + 1`, by maps between transverse hypersurfaces that are fixed,
     `C¹` near the broken orbit and independent of `τ`. So the exit point,
     the point on the level and the next entrance point determine each
     other `C¹`. Near $\gamma(b_j)$ the level has
     coordinates in which $\Sigma_j$ is the set where the stable exit
     coordinate of box `j` and the unstable entrance coordinate of box
     `j + 1` vanish (the transversality of $W^u(c_j)$ and $W^s(c_{j+1})$
     in the level, `MorseSmale.lean`, of two `C¹` submanifolds,
     `StableManifold.lean`); the remaining coordinates run along
     $\Sigma_j$. For two chains with the same `τ`, the differences of these
     normal coordinates are, box by box, the quantities that the first
     estimate bounds by `θ` times the free ones, and the free ones are
     bounded by the full differences of the records on the two adjacent
     levels. At the ends the normal coordinates vanish: the first point
     lies in $W^u(x)$ and the last exit in $W^s(y)$ (the field `ends` of
     `BoxChainData.IsBrokenEndChainsChart`), and a box at an end, with
     box parameter `0`, is broken, as is every box with $\tau_j=0$. So the
     joint normal difference is at most $C\theta$ times the joint
     difference, which is (a) once $C\theta\le\delta/2$ and `W` is small
     enough that the strata, `C¹` submanifolds of the levels, lie within
     `δ/2` of their tangent spaces in the same sense.
   (b) follows (a) in `LevelGraph.lean`, as
   `BoxChainData.IsBrokenEndChainsChart.exists_injOn_levelCoords`, and
   (c) is in a new file `Morse/Gradient/ParamChainNear/LevelInverse.lean`,
   as `BoxChainData.IsBrokenEndChainsChart.exists_levelCoords_eq`. For
   `k = 0` with a box at `x` or `y`, (a) and (b) hold with no box
   parameter, and (c) is the Brouwer argument at `τ` fixed to the empty
   family. When `x` is a maximum, `y` a minimum and `k = 0`, there is no
   chart `e` and #20641 provides nothing: the trajectories from `x` to `y`
   meet the level in an open subset of it (*The base chart, the
   induction and the closing off*, point 4), $\varphi_0$ is a chart of
   the level, and `Corners.lean` takes its inverse as `Λ`.
4. *Files and issues.* The step of #21103, the transit times in place of
   the box parameters, is not built, and `CornerModel/` gets no part of
   this. The three files of point 3 are new. #20641 is split into these
   building issues, each of 150 to 400 lines:
   - the estimate for one box in its boundary data
     (`Gluing/BoundaryData.lean`);
   - the joint graph (a) (`ParamChainNear/LevelGraph.lean`), blocked by
     the first;
   - the injectivity (b) (`ParamChainNear/LevelGraph.lean`), blocked by
     the second;
   - the map `Λ` of (c) (`ParamChainNear/LevelInverse.lean`), which needs
     neither estimate and can start at once.
   #18848 builds the charts from (b) and (c). The module docstring of
   `Corners.lean` credits [Wehrheim2012], Theorem 2.7 (iv), for the time
   spent near the critical point, through $e^{-T_i}$, as corner
   coordinate; the box parameter is that coordinate for the library's
   boxes. In Wehrheim's setting the metric is Euclidean in Morse
   coordinates, the flow in each neighbourhood is linear, and the
   estimate of `BoundaryData.lean` is explicit; the library proves it
   for a flow with box and slab estimates, which is the route to any metric
   that the entry of `ERRATA.md` cited under *Differences from
   [Wehrheim2012]* records.

**The data at a broken trajectory and the assembly of the level charts
(#28194).** The merged theorems take their data as hypotheses: the chart
`e` of `BoxChainData.exists_homeomorph_brokenEndChains` needs
`D.IsBrokenEndChainsSetup`, and (b) and (c) of *The corner coordinates*,
point 3, need lower bounds and a neighbourhood that the *Level charts*
condition on the $\varphi_s$ does not state in that form. This paragraph
says where each comes from, how the charts are put together, and in which
order #18848 builds them. Throughout, `γ` is a broken trajectory from `x`
to `y` given by the data of `Flow.brokenTrajectoryRecords`: critical
points `c : Fin (k + 2) → M` with `c 0 = x`, `c (Fin.last _) = y`,
consecutive ones distinct, and points `z : Fin (k + 1) → M` with
`z s ∈ W^u(c s.castSucc) ∩ W^s(c s.succ)`. Put `bs = true` if `x` is not
a maximum and `be = true` if `y` is not a minimum, and `n` with
`n + 1 = bs.toNat + k + be.toNat`; box `j` sits at
`c (j + 1 - bs.toNat)`. Every critical point that gets a box has index
neither `0` nor `finrank ℝ E`: an orbit of `γ` enters each break and
leaves it; `x`, when it has a box, is not a maximum and an orbit leaves
it; and `y`, when it has one, is not a minimum and an orbit enters it.

1. *The data at `γ`.* Two new files.
   - `Morse/Gradient/Box/Setup.lean` (one box, about 200 lines).
     The reading of the stable and unstable *sets* that
     `exists_mem_maximalAtlas_negGradientFlow_mem_iff` gives (its last
     two clauses) is what `IsSaddlePair` asks for
     (`NegGradientBoxChart.ReadsInvariantSets`). So the file first states
     `exists_negGradientBoxChart_readsInvariantSets`: at a nondegenerate
     critical point `c` of a `C³` function there are a box chart `B` and
     `R₀ > 0` with `closedBall 0 R₀ ⊆ B.q.target` on which
     `B.q.symm w ∈ W^s(c) ↔ w ∈ range B.P` and
     `B.q.symm w ∈ W^u(c) ↔ B.P w = 0`, that is
     `B.ReadsInvariantSets B R₀ R₀`; it replaces the former
     `nonempty_negGradientBoxChart`, keeping those clauses. Then
     `NegGradientBoxChart.exists_boxSetup`: for such `B` and `R₀`, and
     `0 < ind c < finrank ℝ E`, there are `Φ` and `r₀ > 0` such that for
     every `r ∈ (0, r₀]`, `B.IsBoxSetup R₀ Φ r`: `B.addL` maps the box of
     radius `r` into `closedBall 0 R₀`; `B.ReadsFlowOn r Φ`; `IsBoxFlow Φ r`;
     `StableSetOnFactor r`, `UnstableSetOnFactor r`,
     `StableFactorInStableSet r`, `UnstableFactorInUnstableSet r`; and,
     for every `θ > 0`, a time `T₁` with `B.HasEqualTimeEstimate r θ T₁`;
     besides, box and slab estimates at every such radius `r` for one
     set of constants of the form of `IsBrokenChainSetup.estimates_zero`,
     and
     the estimates clause of `IsBrokenChainStep` holds for `Φ` as it
     stands. Sources: `Φ`, its two reading clauses, `IsBoxFlow` and both
     families of estimates are the clauses of
     `exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`, which
     already bundles what `exists_isBoxRead` and
     `exists_box_estimates_comp_negGradientFlow_one_comp_symm` give, so
     these two are not applied separately; `ReadsFlowOn` is its second
     clause for `t ≥ 0`, once `Φ` is the identity off the box of radius
     `r₀`, since `ReadsFlowOn` also reads orbits from points off the box;
     the four factor readings come from the ball
     readings, by `stableSetOnFactor_of_mapsTo`,
     `unstableSetOnFactor_of_mapsTo` and, for the converse inclusions,
     `B.addL (x, 0) ∈ range B.P`; the equal-time estimate is
     `NegGradientBoxChart.exists_hasEqualTimeEstimate`, whose radius
     `δ₀` bounds `r₀`. Each `∀ᶠ δ in 𝓝[>] 0` of these clauses holds on
     an interval `(0, r₁)`, and `r₀` is below all of them.
   - `Morse/Gradient/ParamChainSetup.lean` (the boxes along `γ`, about
     350 lines). `BoxChainData.exists_isBrokenTrajectorySetup`: for
     `IsMorseSmaleGradient g f`, `IsMorse 𝓘(ℝ, E) f`, `γ` as above and
     `n + 1 = bs.toNat + k + be.toNat` (which leaves out the case of
     point 4), there are `D`, `Γ`, `ρ`, `ρ'`, points
     `xp : ℕ → M`, `y₀` and `H₀` with
     `D.IsBrokenEndChainsSetup Γ bs be n ρ ρ' xp y₀ x H₀ y`,
     `D.c (j + 1) = c (j + 1 - bs.toNat)` for `j ≤ n`,
     `xp j = z (j + 1 - bs.toNat)` whenever `j + 1 - bs.toNat ≤ k`,
     `bs = false → ∃ t, negGradientFlow g hf t (z 0) = (D.B 0).read (y₀, 0)`,
     and the hypotheses that (b) and
     `IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`
     ask beyond the setup: radii `R j` with `D.r j < R j`, the reading of
     the box of radius `R j` in the target and of the invariant sets on
     its factors (`hread`, `hU`, `hU'`, `hS`, `hS'` of
     `exists_injOn_levelCoords`), the equal-time estimate at every radius
     at most `D.r j` (`hest`), and the nondegeneracy of `D.c 1`
     (`nondegenerate_zero`); that of the other `D.c (j + 1)` and
     `D.c (j + 1) ≠ D.c (j + 2)` follow from the steps of the setup.
     These extra facts form a structure
     `BoxChainData.IsBrokenTrajectorySetup` that extends
     `IsBrokenEndChainsSetup`, so that `Corners.lean` takes one
     hypothesis. The choices, in this order:
     1. for each box `j ≤ n`, `B j` and `R₀ j` from
        `exists_negGradientBoxChart_readsInvariantSets` (with
        `IsMorseSmaleGradient.contMDiff` for `C³`), and `Φ j`, `r₀ j`
        from `exists_boxSetup`;
     2. `ρ j = R₀ j`, `ρ' j = R₀ (j + 1)`, `R j = r₀ j` and
        `D.r j = r₀ j / 2`; then `mapsTo_ρ`, `mapsTo_ρ'`,
        `mapsTo_ρ_last`, `mapsTo_target`, the factor readings of
        `IsBrokenChainStep` and of box `0`, `isBoxFlow_zero` and
        `estimates_zero` all hold at `D.r j`, and the readings on `R j`
        hold with `D.r j < R j`; `ReadsInvariantSets` of
        `IsSaddlePair` is the ball readings at `R₀ j` and `R₀ (j + 1)`,
        and its index fields are those of the boxes;
     3. `xp j = z (j + 1 - bs.toNat)`, the point of the segment between
        box `j` and box `j + 1`, which gives `x_mem_unstableSet` and
        `tendsto_x`;
     4. `y₀`: if `bs`, any nonzero stable vector of norm less than
        `D.r 0` (the stable space of box `0` is not `0`, as
        `ind x < finrank ℝ E`); if not, the orbit of `z 0` tends to
        `c 1`, so by
        `NegGradientBoxChart.eventually_negGradientFlow_mem_box_of_tendsto`
        one of its points is `(D.B 0).read (y₀, 0)` with
        `0 < ‖y₀‖ < D.r 0`; then `maximum_start` holds, the velocity of
        `slice_start` is nonzero by
        `deriv_comp_readStable_negGradientFlow_ne_zero_of_mem_stableSet`,
        and `H₀` is any complement of its line
        (`Submodule.exists_isCompl`);
     5. `ρ₀ 0 = D.r 0`, `Γ 0 = D.baseDisc`, and every other field of `D`
        and value of `Γ` arbitrary (`0`): the induction replaces
        `ρ₀ j`, `r j`, `T j` for `j ≥ 1` and `Γ j`, and does not read
        `ρ₀'`, `γ`, `η`;
     6. if `be` is false, `minimum_end` is the ball reading of box `n`
        at `R₀ n` for `ρ n`, with `xp n = z (Fin.last k)`.

     The radii `r' j` of the tower that
     `exists_homeomorph_brokenEndChains` returns are at most `D.r j`
     (`IsGluingTower.r_le`), so `r' j < R j`, as `hrR'` asks.
2. *The coordinates on the broken trajectory space*
   (`Morse/Gradient/ParamChainNear/CornerCoords.lean`, about 250 lines).
   The space is `brokenTrajectorySpace f lv x y` for one family of levels
   `lv`, dense between `f y` and `f x` with no critical value among them;
   the chart levels $b_s$ are any regular values with
   $f(c_{s+1})<b_s<f(c_s)$ and need not be levels of `lv`. Let
   `L q = chainLevelPoints (e q) lv _ _` on the cube; by
   `IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`
   it is a closed embedding whose range `N₀` is a neighbourhood of `γ`.
   The inverse $q(\gamma')$ is that of
   `Topology.IsEmbedding.toHomeomorph` on `N₀`. The file states it as
   `IsBrokenEndChainsChart.exists_cornerCoords`: there are a
   neighbourhood `N₀` of `γ` in the space and `τ : Fin k → (record) → ℝ`
   with `τ j (L q) = q.1 j` on the cube, `τ j` continuous on `N₀`, with
   values in `[0, a]` there, `τ γ = 0`, and `τ j γ' = 0` exactly when the
   level point of $\gamma'$ on $f(c_{j+1})$ is $c_{j+1}$ (from the faces of
   `IsParamChart`, read on records by
   `IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`
   and its converse
   `IsBrokenEndChainsChart.param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`).
   The point $\gamma'(b_s)$ is
   `brokenTrajectoryLevelPoint f x y lv γ' (b s)`, continuous in
   $\gamma'$ by
   `continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level`. For
   $\gamma'=L(q)$ it is the point of the chain `e q` on the level
   $b_s$: a lemma
   `IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`,
   for every point of the cube, proved from
   `Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit` as
   `IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq` is for
   the broken chain. The levels of the chains: (b) and (c) are applied
   with `Sum.elim lv b` on `ι ⊕ Fin (k + 1)`, whose points of a chain are
   those for `lv` on the left (`chainLevelPoints_def`) and the points on
   the $b_s$ on the right. The index map of (b) sends a level
   `j < n` to `inr` of its segment `j + 1 - bs.toNat`, with
   `iₛ = inr 0` and `iₑ = inr (Fin.last k)`, and the times `t j`, `tₛ`,
   `tₑ` are level crossing times on the orbits of `w j`, of the entrance
   point and of the exit point (`Flow.levelCrossingTime`, which exists by
   `Flow.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet`), so
   that the points at which (b) reads the $\varphi_s$ are the
   $\gamma(b_s)$.
3. *The hypotheses of (b) and (c)*, from the condition of *Level charts*
   (`Morse/Gradient/ParamChainNear/LevelCoords.lean`, about 350 lines,
   and `Dynamics/Flow/BrokenTrajectory/Through.lean`, about 250
   lines). In Lean the condition is, for each `s`, with
   $z_s=\gamma(b_s)$, $\Sigma_s=W^u(c_s)\cap W^s(c_{s+1})\cap\{f=b_s\}$
   and $T_s$ the span of `mtangentConeAt 𝓘(ℝ, E) Σ_s z_s`: a map
   `φ s : E → EuclideanSpace ℝ (Fin (d s))`, read in `extChartAt` at
   $z_s$, with `ContDiffAt ℝ 1 (φ s)` at the chart point of $z_s$ and
   `LinearMap.ker (fderiv ℝ (φ s) _) ⊓ T_s = ⊥`, where
   `d s + ind (c s.succ) + 1 = ind (c s.castSucc)`. By
   `exists_isSliceChart_unstableSet_inter_stableSet_level`,
   `IsSliceChart.span_mtangentConeAt_eq_comap` and
   `finrank_inf_ker_add_manifoldMorseIndex_add_one`, $T_s$ has
   dimension `d s`, so the derivative restricted to $T_s$ is a linear
   equivalence onto `EuclideanSpace ℝ (Fin (d s))`.
   - *For (b)* (`LinearMap.exists_mul_norm_le_of_ker_inf_eq_bot`, in
     `Analysis/Normed/Module/FiniteDimension.lean`, which the caller
     applies to `span (mtangentConeAt …)`): `ContDiffAt.hasStrictFDerivAt`
     gives the strict derivative, and that lemma
     applied to the derivative on $T_s$ gives `c s > 0` with
     `c s * ‖u‖ ≤ ‖φ' u‖` on $T_s$, hence on the tangent cone of the
     chart image of $\Sigma_s$, which is `mtangentConeAt`
     (`mtangentConeAt_def`, the model having no boundary) and lies in
     its span. (b) takes one constant: the minimum over the finitely many
     `s`. Its three forms of the hypothesis (`hφc` at the levels
     `j < n`, `hφₛ`, `hφₑ`) are the three kinds of segment.
   - *The bridge to the joint record.* (b) is stated level by level, an
     implication from equal values of each $\varphi_s$ to equal points
     of the cube; the joint record is
     $F_\tau(w)=(\varphi_s(R_s(\tau,w)))_s$ in
     `V = ∀ s, EuclideanSpace ℝ (Fin (d s))`, and equal values of
     $F_\tau$ are equal values on every level (`funext`, with the index
     shift of point 2). That gives `hinj` of
     `TauCeti.exists_homeomorph_cornerBall_of_injOn` on the image of
     `[0, a₁] ^ k ×ˢ N`, as the first component of $\Xi$ is `τ`.
     (c) reads the records through one map `φ` on all levels with
     `hφ` continuous on the records of the whole cube; but the
     $\varphi_s$ are only `C¹` near $z_s$. So the building issue
     restates `exists_levelCoords_eq` with a bound `a' ∈ (0, a]` and with
     `hφ` and `hF` asked only on the records of
     `(univ.pi fun _ ↦ Icc 0 a') ×ˢ W`, which is the set its proof
     already uses (`hFC.mono hAW`); its conclusion keeps `τ` near `0`.
     The bound `a'` and `W` are then taken so small, by
     `IsGluingTower.continuous_chainLevelPoints`, that all those records
     lie in the chart sources at the $z_s$.
   - *For (c)* (`IsBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero`,
     in `LevelCoords.lean`): a compact neighbourhood `W` of `w₀` in
     `S ×ˢ K`, inside the `N` of (b), on which $F_0$ is injective (by (b)
     at `τ = 0`) and with $F_0(W)$ a neighbourhood of $F_0(w_0)$. For
     the second part:
     - `Through.lean` defines the record through points of the strata,
       `Flow.brokenRecordThrough φ f lv c p`, for `p s` in
       $W^u(c_s)\cap W^s(c_{s+1})$: on a level of `lv` between
       $f(c_{s+1})$ and $f(c_s)$, the point of the orbit of `p s` on it,
       by `Flow.levelCrossingTime`. Its lemmas: it lies in
       `brokenTrajectorySpace`; its level point on $f(p_s)$ is $p_s$
       and on $f(c_j)$ is $c_j$; it is continuous in `p` on the product
       of the sets $W^u(c_s)\cap W^s(c_{s+1})$
       (`Flow.continuousOn_levelCrossingTime`, coordinate by
       coordinate in the product topology of records); and
       `Flow.eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem`:
       a record of the space whose level points on the $b_s$ lie in
       the $W^u(c_s)\cap W^s(c_{s+1})$ is the record through them, as
       the component of a broken trajectory through such a point runs
       from $c_s$ to $c_{s+1}$ (unstable sets of distinct critical
       points are disjoint). This is
       `Flow.brokenTrajectorySpaceConcat` of unbroken pieces, written
       for `k + 1` pieces at once.
     - For `p` near $(z_s)_s$ in $\prod_s\Sigma_s$, the record through
       `p` lies in `N₀` of point 2 and is broken at every $c_j$, so it
       is `L (0, w)` with `w` near `w₀` (the inverse of `L` is
       continuous), and $R_s(0,w)=p_s$. So $w\mapsto(R_s(0,w))_s$
       maps `W` onto a neighbourhood of $(z_s)_s$ in $\prod_s\Sigma_s$.
     - $\varphi_s$ restricted to $\Sigma_s$ is open at $z_s$: in the
       slice chart of
       `exists_isSliceChart_unstableSet_inter_stableSet_level`, the map
       $\varphi_s$ on the slice subspace has the invertible derivative
       above, and `HasStrictFDerivAt.toOpenPartialHomeomorph` gives a
       local homeomorphism
       (`TauCeti.IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt`,
       in `Geometry/Manifold/TangentCone/LocalHomeomorph.lean`). Composing,
       $F_0(W)$ contains a product of
       neighbourhoods of the $\varphi_s(z_s)$.
4. *The case with no box.* When `x` is a maximum, `y` a minimum and
   `k = 0`, $\Sigma_0=W^u(x)\cap W^s(y)\cap\{f=b_0\}$ is open in the
   level, as $W^u(x)$ and $W^s(y)$ are open
   (`isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank`,
   `isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero`).
   The records whose level point on $b_0$ lies in $\Sigma_0$ form an open
   neighbourhood of `γ` (continuity of the level point), and each is the
   record through that point
   (`Flow.eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem`
   with one piece). So $\gamma'\mapsto\gamma'(b_0)$ is a homeomorphism
   from it onto $\Sigma_0$, with inverse
   `Flow.brokenRecordThrough` (Tau Ceti's
   `Flow.levelSliceHomeomorph` is the same map between two levels). With
   `TauCeti.IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt`, which here reads
   $\varphi_0$ as a chart of the level, `Corners.lean` takes for `Λ` the
   record through the inverse of $\varphi_0$ at $\varphi_0(z_0)+\xi$ and
   applies `TauCeti.exists_homeomorph_cornerBall_of_injOn` with
   `ι = Fin 0`, as for every other `γ`.
5. *The statement and the split.* `exists_levelChart` gives, at `γ`, for
   the levels $b_s$ and maps $\varphi_s$ above: an open set `O ∋ γ` of
   the space, `δ > 0`, functions `τ j`, continuous on `O` and vanishing
   exactly where the level point on $f(c_j)$ is $c_j$, and
   `χ : O ≃ₜ TauCeti.cornerBall (Fin k) V δ` with
   `χ γ' = (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt z_s (γ'(b_s))) - φ s (extChartAt z_s z_s))`.
   The functions `τ j` are those of point 2 for the chart `e` that the
   proof chooses at `γ`, so they appear existentially and the statement
   does not mention `BoxChainData`; any such choice gives a chart. The
   building issues of #18848, in this order:
   1. one box (`Box/Setup.lean`, point 1), about 200 lines;
   2. the setup along `γ` (`ParamChainSetup.lean`, point 1), about 350
      lines, blocked by 1;
   3. the record through points of the strata (`Through.lean`, point 3),
      about 250 lines, which can start at once;
   4. the corner coordinates and level points
      (`ParamChainNear/CornerCoords.lean`, point 2), about 250 lines,
      which can start at once;
   5. the hypotheses of (b) and (c), with the restated
      `exists_levelCoords_eq` (`ParamChainNear/LevelCoords.lean` and
      `LevelInverse.lean`, point 3), about 350 lines, blocked by 3 and 4;
   6. `exists_levelChart`, the case of point 4 included
      (`Corners.lean`), about 350 lines, blocked by 2 and 5;
   7. the charted space and the density of the unbroken trajectories
      (`Corners.lean`), about 250 lines, blocked by 6.

**For `SmallHamiltonian/Corners.lean`.** The statements are for a compact
boundaryless manifold and any smooth metric. `Floer.simplexFlowField i` is
the negative gradient of $x\mapsto-\sum_k\cos(\pi x_k)$ for the flat metric
on the torus $(\mathbb R/2\mathbb Z)^i$, a function that is not quadratic
in the flat coordinates near its critical points. So `Corners.lean`
applies the theorem to the sum of $H=\varepsilon H_0$ and that function on
$M\times(\mathbb R/2\mathbb Z)^i$ with the product of $g_J$ and the flat
metric, proving the Morse–Smale condition of the product from those of the
factors, whose stable and unstable sets are products. The broken lines on
$M\times\Delta^i$ from $(q,(1,\dots,1))$ to $(p,0)$ are the records in
$M\times{}$`orderPolytope (Fin i)`, a closed subspace that the flow
preserves. Its strata are not only the breaks. A line on which two
consecutive coordinates coincide lies on a face of the simplex, but in the
torus space it may be unbroken, of depth zero in every chart: for $M$ a
point and $i=2$, the torus space is the interval $[-\infty,\infty]$ of
relative time shifts, the simplex part is $[0,\infty]$, and its end $0$ is
the diagonal line (compare the faces of
`Floer.brokenSimplexFlowLineHomeomorphCube`, at coinciding coordinates and
at breaks).

So `Corners.lean` builds the charts of the simplex part from level charts
of the torus space, choosing the maps $\varphi_s$. At a broken line `γ`,
each pair of consecutive coordinates $x_m=x_{m+1}$ that coincide on `γ`
moves during one segment `s`. On the stratum of `γ` at the level $b_s$,
the differentials of the functions $x_m-x_{m+1}$ of those pairs are
linearly independent: they vanish on each vector that moves a block of
coinciding coordinates together, and $d(H+F)$, $F$ the function on the
torus, is positive on it. So $\varphi_s$ can be chosen with these functions
among its coordinates. The flow moves each coordinate by the same
increasing map, so it preserves their order: near `γ`, the simplex part is
the set where these coordinates are nonnegative, the pairs that do not
coincide on `γ` staying strictly ordered. In these charts the simplex part
is a neighbourhood in $[0,\infty)^{k+e}\times\mathbb R^{n-k-e}$, with one
corner coordinate for each of the `k` breaks and one for each of the `e`
coincidences. The depth of a broken line is thus its number of breaks plus
its number of coinciding consecutive coordinates, the codimension of the
face of the simplex that it lies on. These are the strata that Step 3 of
`RES86@1` compares with those of the regular locus.

**Differences from [Wehrheim2012].** Theorem 2.3 gives a smooth structure,
also allows half-infinite and finite trajectories (an end on `X` instead of
a critical point), and topologizes them by a metric of its own. The
library gives a topological structure, between critical points only, on
the space of records. `ERRATA.md` records this (*Wehrheim's Theorem 2.3 only between
critical points and with topological corners*). The corner coordinate of a break is the
box parameter of a chart of `ParamChainEnds.lean`: $e^{-t}$ for the time
`t` spent in the library's box, as Theorem 2.7 (iv) takes $e^{-T_i}$ for
the time spent in Wehrheim's Euclidean neighbourhood (*The corner
coordinates*, above).

#### Orientations near a broken trajectory for any metric

This is the route to the third point of #29329: near a trajectory broken
once, the orientations `unstableSetInterStableSetLevelOrientation` of the
nearby unbroken trajectories compare with the two pieces by the sign
$(-1)^{m_1+1}$ of
`SymplecticGeometry.IsMorseSmaleGradient.eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken`
(`Orientation/Broken/Level/Basic.lean`). It replaces the convergence of
comparison maps that #29783 asked for, which fails for a general metric
(#29998 explains why: read through a fixed isomorphism, the maps
`negGradientTrajectoryComparison p q yₙ` grow without bound, and after
rescaling, the limits of their kernels depend on the eigenvalues of the
Hessian at the break).

*Setting.* `p`, `r`, `q` are critical points with
$\operatorname{ind}p=m_1+1+\operatorname{ind}r$ and
$\operatorname{ind}r=m_2+1+\operatorname{ind}q$, with orientations `op`,
`or`, `oq` of their unstable tangent spaces; $y_0$ lies on a trajectory
from `p` to `r` and $z_0$ on one from `r` to `q`; $y_n\in W^u(p)\cap
W^s(q)$ tend to $y_0$, and $z_n=\varphi_{T_n}(y_n)$ tend to $z_0$ with
$T_n\to\infty$, where $\varphi$ is `negGradientFlow g hf`. The break `r` is
neither a maximum nor a minimum, so
`exists_flowBoxEstimates_comp_negGradientFlow_comp_symm` applies at `r`.
Write $U_n=T_{y_n}W^u(p)$, $S_n=T_{z_n}W^s(q)$, $D_n$ for the derivative of
$\varphi_{T_n}$ at $y_n$, $K_0=T_{y_0}(W^u(p)\cap W^s(r))$, and $\tau_y$
for the trivialization of
`SymplecticGeometry.exists_trivialization_span_mtangentConeAt_unstableSet`
at $y_0$. Fix a complement $C$ of $\tau_{y_0}^{-1}K_0$ in
`unstableTangent g hf p`, and put $C_n=\tau_{y_n}C$ and
$K_n=\tau_{y_n}\tau_{y_0}^{-1}K_0$, so that $U_n=K_n\oplus C_n$. Give $C_0$
the orientation that `stableCoorientation g hf hr or` at $y_0$ induces
through the isomorphism $C_0\cong T_{y_0}M/T_{y_0}W^s(r)$ (transversality),
and $C_n$ its image under $\tau_{y_n}\tau_{y_0}^{-1}$.

*Why no limit is needed.* The orientation of $T_{y_n}(W^u(p)\cap W^s(q))$
is read on bases made of two blocks:

1. vectors $k-c(k)$, for $k$ in a basis of $K_n$ and $c(k)\in C_n$ with
   $D_n(k-c(k))\in S_n$;
2. vectors $c'\in C_n$ with $D_nc'\in S_n$.

Lifts $e\in C_n$ of a positive basis of $T_{z_n}M/S_n$ (through $D_n$; the
flow carries the coorientation of $W^s(q)$ at $y_n$ to that at $z_n$,
`stableCoorientation_negGradientFlow`) complete them to a basis of $U_n$.
Subtracting the $c(k)$ is unitriangular, so the sign of that basis of $U_n$
is the sign of $(k)$ in $K_n$ times the sign of $(c',e)$ in $C_n$. The
first sign is read at $y_0$, by the continuity of $\tau$. The second is the
sign of $(D_nc',D_ne)$ in $G_n=D_nC_n$ for the orientation pushed forward
from $C_n$, and the only analytic input is the comparison of that
orientation with `unstableSetOrientation g hf hr or` at $z_0$, together
with $G_n\to T_{z_0}W^u(r)$. Neither $c(k)$ nor $c'$ need converge, and no
isomorphism $\iota$ is chosen. The comparison is a homotopy: in a box chart
at `r`, the projection onto the unstable factor along the stable one is
injective on $d\varphi_t(C_n)$ at every time $t$ of the passage, so the
composite of that projection, $d\varphi_t$ and the inverse projection on
$C_n$ is a continuous family of automorphisms of the unstable factor,
starting at the identity, so its determinant stays positive. This is the
argument of `Flow.det_mapQ_mfderiv_comp_inverse_pos`
(`Geometry/Manifold/Flow/TangentCone.lean`), here with a family of
subspaces that is not invariant, held transverse by the cones of
`Box/Derivative.lean`.

Routes weighed:

1. *Rescaled convergence* (#29998, point 1). The rescaled limits depend on
   the eigenvalues at `r`, and the sign that #29784 needs is exactly that
   the rescaling keeps the coorientation of $W^s(q)$; the homotopy above
   proves that sign without a limit map. Of the sketch's three estimates
   only the first is used (step 2 below); the growth of the minimal
   expansion and the domination of the directions along $T W^s(r)$ are
   not. Not taken in its limit form.
2. *Deformation to an adapted field.* It needs Morse–Smale flows and their
   spaces of broken trajectories to persist along a deformation of the
   metric, which is the structural stability that route 1 of *Corners for
   any metric* lacks. Not taken.
3. *The sign read off the charts of `Corners.lean`.* Those charts are only
   homeomorphisms, and nothing shows them, or the corner coordinate
   $e^{-t}$, to be `C¹` up to the face. Not taken.
4. *Two blocks and a homotopy* (taken), as above, in four steps.

**Step 1: the stable manifold near a point, `Orientation/Stable.lean`**
(about 200 lines). At $z_0\in W^s(q)$, take a slice chart `e` of the
maximal `C¹` atlas flattening $W^s(q)$ onto `L`
(`exists_submodule_forall_isSliceChart_stableSet_negGradientFlow`). For
$z\in W^s(q)$ near $z_0$, the differential of `e` at `z` carries
$T_zW^s(q)$ onto `L` (`TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap`),
and `SymplecticGeometry.eventually_map_stableCoorientation_eq`: the image
of `stableCoorientation g hf hq oq` at `z` in `E ⧸ L`, through that
differential, is eventually the same orientation as at $z_0$. Proof: by
`stableCoorientation_eq`, the coorientation at `z` is read in
`stableSliceChart` after the flow for one time `s` that serves all `z`
near $z_0$; the map from `E ⧸ L` to `E ⧸ stableSlice g hf hq` induced by
the derivative of `stableSliceChart ∘ φ s ∘ e.symm` at `e z` is
invertible and continuous in `z`, so its determinant keeps its sign. This
is the stable counterpart of `Orientation/UnstableTrivialization.lean`.

**Step 2: tangent spaces through a box, `Box/SlopeLimit.lean`** (about
400 lines). In a box chart `B` at `r`:

- the slope recursion: at a point of the open box where the derivative `D`
  of a time map has the box estimates with constants `k`, `m`, `ε`, `D`
  maps the graph of a linear map `B.unstable →L[ℝ] B.stable` of norm at
  most `S` onto the graph of one of norm at most `(k * S + ε) / m`, from
  `BoxEstimates.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt`
  and `BoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt`
  (`Dynamics/LambdaLemma/Derivative.lean`), and on the stable axis for
  every `S` with `BoxEstimates.mul_norm_snd_le_norm_snd_apply_of_hasFDerivAt`.
  The lemma goes in `Dynamics/LambdaLemma/Derivative.lean`;
- the box estimates with `ε` as small as wanted on small boxes: for every
  `ε₀ > 0`, the estimates of
  `exists_flowBoxEstimates_comp_negGradientFlow_comp_symm` hold with
  `ε ≤ ε₀` on every small enough box. The time maps are `C¹` and their
  derivatives at `r` are the hyperbolic linear maps, so the variation of
  the derivative over the box, which bounds `ε`, tends to `0` with the
  radius. If its proof does not give the bound, it is added in
  `Box/LambdaLemma.lean`;
- `SymplecticGeometry.NegGradientBoxChart.exists_tendsto_zero_and_eventually_map_range_prod_eq_of_tendsto`
  (the graphs at every `t` are
  `NegGradientBoxChart.exists_forall_eventually_map_range_prod_eq_of_tendsto`): let
  $w_n\to w_0$ with $w_0$ on the local stable disc, transit times
  $t_n\to\infty$ with $\varphi_{t_n}(w_n)\to x_0$ on the local unstable disc,
  and subspaces $V_n$ at $w_n$ that, read in `B`, converge to a complement
  $V_0$ of the stable factor. Then the readings of $d\varphi_{t_n}(V_n)$ are
  eventually graphs over the unstable factor of linear maps whose norms
  tend to `0`, and for every `t` between `0` and $t_n$ the reading of
  $d\varphi_t(V_n)$ meets the stable factor only in `0`. Proof: along the
  limit orbit of $w_0$, on the stable axis, the derivative carries the
  reading of $V_0$ to graphs (as in `SliceSlope.lean`, which bounds these
  slopes for the tangent space of an unstable manifold), and the recursion brings their
  slope below half a slope bound `L` that
  `NegGradientBoxChart.eventually_forall_mapsConeGraphs` keeps, after finitely many
  unit times $N$; by continuity of the derivative of the flow in the
  point, the same holds below `L` at $\varphi_N(w_n)$ for large `n`, and
  `NegGradientBoxChart.mapsConeGraphs_of_flowBoxEstimates` keeps it for
  the rest of the passage. Each unit step multiplies the stable coordinate
  by at most `k < 1`, so after a fixed time the passage stays in a thin
  slab around the unstable axis, where the slab estimates of the time-one
  map give the recursion with an error as small as wanted
  (`SlabBoxEstimates.exists_forall_mapsConeGraphs_mul_add_div_of_hasFDerivAt`),
  and the unit steps up to $t_n$ bring the slope below any $\delta>0$.

**Step 3: orientations through the box, `Orientation/BoxBroken.lean`**
(about 400 lines).
`SymplecticGeometry.NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`:
in the setting above, for a box chart `B` at `r` that reads $W^s(r)$ and
$W^u(r)$ on a closed ball, and with $C_n$ the range of a map `ι n` into
$T_{y_n}M$ whose readings in a chart at $y_0$ tend to that of `ι₀`, read
$T_{z_n}M$ through the differential of a chart of the maximal `C¹` atlas at
$z_0$, and fix a complement `H` of the reading
of $T_{z_0}W^u(r)$. Then eventually $D_n$ maps $C_n$ onto a subspace $G_n$
whose reading is the graph over that of $T_{z_0}W^u(r)$ of a linear map
into `H` tending to `0`, and $D_n$ followed by the projection along `H`
carries the orientation of $C_n$ to `unstableSetOrientation g hf hr or` at
$z_0$. Proof: flow from $y_n$ to the entrance of a box chart at `r` and
from its exit to $z_n$ for bounded times; step 2 for the passage, with
$V_n$ the image of $C_n$; the homotopy of *Why no limit is needed*, whose
invertibility at every time is the last clause of step 2. At the ends:
on the local stable disc the box chart is a slice chart of $W^s(r)$, and
the coorientation read there through the projection onto the unstable
factor is `or`, by `stableCoorientation_eq` and `stableCoorientation_self`
with the same homotopy along the stable axis; on the local unstable disc
the box chart reads `unstableSetOrientation` as `or`
(`orientation_map_unstableSetOrientation`).

**Step 4: the sign, `Orientation/Broken/Complement.lean`, the first point in
`Orientation/Broken/TwoBlocks.lean`** (about 400 lines), in the
namespace `SymplecticGeometry.IsMorseSmaleGradient`, for every `m₁ m₂ : ℕ`:

- `eventually_basis_orientation_eq_unstableSetInterStableSetOrientation_of_broken`
  (no sign): let $a_{n,i}=k_{n,i}-c_{n,i}$ for $i<m_1+1$, with
  $k_{n,i}\in K_n$ tending through $\tau$ to a positive basis of $K_0$ for
  `unstableSetInterStableSetOrientation` of `p`, `r` at $y_0$, $c_{n,i}\in
  C_n$ and $D_na_{n,i}\in S_n$; and let $c'_{n,j}\in C_n$, $j<m_2+1$, with
  $D_nc'_{n,j}\in S_n$ tending, read in a chart at $z_0$, to a positive
  basis of $T_{z_0}(W^u(r)\cap W^s(q))$ for the same orientation of `r`,
  `q`. Then eventually $(a_n,c'_n)$ is a basis of
  $T_{y_n}(W^u(p)\cap W^s(q))$, positive for
  `unstableSetInterStableSetOrientation` of `p`, `q`. Proof: the two blocks,
  with steps 1 and 3; the limits of $G_n\cap S_n$ and of the lifts come
  from $G_n\to T_{z_0}W^u(r)$, $S_n\to T_{z_0}W^s(q)$ and transversality at
  $z_0$;
- the existence of such vectors: eventually $G_n\cap S_n$ has dimension
  $m_2+1$ and tends to $T_{z_0}(W^u(r)\cap W^s(q))$, and the $c_{n,i}$
  exist, since eventually $G_n+S_n=T_{z_n}M$, transversality at $z_0$
  being an open condition;
- `eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken`
  (the sign): let $\pi_n$ be the projection of $U_n$ onto $\ker
  df_{y_n}$ along $-\nabla f(y_n)$. Take for the first block $k_{n,i}$
  tending to a positive basis $u$ of the level slice of $W^u(p)\cap W^s(r)$
  at $y_0$ (`unstableSetInterStableSetLevelOrientation`), $i<m_1$, and for
  $i=m_1$ the vector $-\nabla f(y_n)$ itself, split along $K_n\oplus C_n$;
  for the second block $c'_{n,j}$ with $D_nc'_{n,j}$ tending to a positive
  basis $v$ of the level slice of $W^u(r)\cap W^s(q)$ at $z_0$, $j<m_2$,
  and a gluing vector $\gamma_n\in C_n$ with $D_n\gamma_n\in S_n$ tending
  to a vector `w` of $T_{z_0}(W^u(r)\cap W^s(q))$ with $-df_{z_0}w>0$.
  Then eventually $\pi_n\gamma_n$, the $\pi_na_{n,i}$ for $i<m_1$ and the
  $\pi_nc'_{n,j}$ for $j<m_2$, in this order, form a basis of the tangent space of the level slice of
  $W^u(p)\cap W^s(q)$ at $y_n$ with orientation $(-1)^{m_1+1}$ times
  `unstableSetInterStableSetLevelOrientation`. Proof: by the first point,
  $(u,-\nabla f,v,w)$ read as above is positive, as the level orientations
  followed by the flow direction are the full ones
  (`unstableSetInterStableSetOrientation_eq_orientation_iff_level`, with
  `w` a positive multiple of $-\nabla f(z_0)$ up to the level slice);
  moving the flow direction of the first piece to the end and the gluing
  vector to the front is the permutation sign
  $(-1)^{m_2+1}(-1)^{m_1+m_2}=(-1)^{m_1+1}$, and $\pi_n$ changes nothing
  once $-\nabla f(y_n)$ is last.

**How this replaces #29783 and feeds #29784.** Steps 1, 2 and 3 take the
place of #29783, and step 4 is #29784 with the statements above in place
of the convergence to `G ∘ τ_{y₀}`; neither the limit map `G` nor an
isomorphism `ι` enters. The ends of #29330 read step 4 along the
trajectories that a corner chart of `Corners.lean` sends near the broken
one, with the gluing vector $\pi_n\gamma_n$.

### `Geometry/Symplectic/Floer/Cohomology/Diagram.lean`

The flow category diagram of the plan's Step 1 for `6XYWZ` (Pardon,
Definitions 10.2.1–10.2.3):

- `Floer.trajectoryDiagram ω`: the $\pi$-equivariant flow category diagram
  over the simplicial set $\mathcal{JH}$ of *Floer trajectories*
  (`Moduli/Simplex/Basic.lean`) whose generators are
  `Floer.orbitGenerators` of *Floer trajectories* (`Moduli/Generators.lean`),
  the capped orbits $\mathcal P_H$ (`Moduli/Orbit.lean`) over a vertex
  $(J,H)$, and whose flow space over the triple
  `Floer.trajectoryTriple σ p q h` (`Generators.lean`) is made of the stable
  trajectories of `Moduli/Trajectory/` with the Gromov
  topology (`GromovTopology.lean`), in the structure of a flow category
  diagram of *Flow category diagrams* (`Basic.lean`).
- The product and face maps, `Floer.trajectoryProduct`,
  `Floer.trajectoryFace`, with their compatibilities, and the strata by
  breaking and by the faces that meet the flow line.
- `Floer.isClosedEmbedding_trajectoryStratum`: the map of a stratum is a
  closed embedding, as a continuous injection of compact Hausdorff spaces
  (compactness and the finiteness conditions from *Floer trajectories*'
  `Compactness.lean`, Hausdorffness from `Hausdorff.lean`).

### `Geometry/Symplectic/Floer/Cohomology/Atlas.lean`

The implicit atlas (Pardon, Definitions 10.3.1 and 10.3.2, Lemma 10.3.4,
Theorem 10.3.5):

- `Floer.UnfoldableThickeningDatum 𝒞 ω n` (Decision 11), for
  `𝒞 : ∀ r, Set (CurveChart 0 2 r)`: the subtype of the data
  `α : Floer.ThickeningDatum ω n` with
  `α.chart ∈ StableMap.unfoldableCharts 𝒞 α.r`.
- `Floer.GenusZeroChartHypothesis 𝒞 : Prop` (Decision 11): for every
  `r ≥ 1`, a chart of `𝒞 r` with unfoldings, onto `classify`, and its
  group identified with `Equiv.Perm (Fin r)` compatibly with the
  permutations of `fibreIso`; and `CurveChart.IsGluingChart c` for every
  `c ∈ 𝒞 r`.
- `Floer.genusZeroCharts` and `Floer.genusZeroChartHypothesis_genusZeroCharts`
  (Decision 11): the family of the universal curves of *Stable curves*
  and the proof that it satisfies the hypothesis.
- `Floer.trajectoryAtlas ω 𝒞 (h𝒞 : Floer.GenusZeroChartHypothesis 𝒞)`:
  the thickened trajectories of *Floer
  trajectories* (`Thickening/`), over the finite sets of
  `Floer.UnfoldableThickeningDatum 𝒞`, as an implicit atlas on
  `Floer.trajectoryDiagram ω`, in the sense of *Flow category diagrams*
  (`ImplicitAtlas/`), built on Tau Ceti's `TauCeti.ImplicitAtlas` as
  the convention *Implicit atlases* of `DESIGN.md` says.
- `Floer.trajectoryAtlas_isEquivariant`: it is $\pi$-equivariant.
- `Floer.exists_stabilizing_divisor`: every unstable component of a stable
  trajectory has a point where the derivative of $(u,t,\ell)$ is injective
  (the plan's Step 3, Pardon's Lemma 10.3.4), and the covering axiom that
  follows from it as for stable maps. Both are proved in this file, for
  the thickening data `Floer.ThickeningDatum` that *Floer trajectories*
  states itself in `Thickening/`; that part leaves the axioms of the
  atlas to this one. The covering axiom takes the chart of the datum it
  builds, for the number `r` of points where the trajectory meets the
  divisor, from the covering clause of `Floer.GenusZeroChartHypothesis 𝒞`;
  its unfoldings put the trajectory in the regular footprint, as in
  `exists_datum_mem_footprint` of *Gromov–Witten atlas*. Of
  *Gromov–Witten atlas*, the data take only the curve charts, and this
  part only `CurveChart.HasUnfoldings` and `StableMap.unfoldableCharts`.
- The openness and submersion axioms, from `Gluing/` and the gluing
  clause of `Floer.GenusZeroChartHypothesis 𝒞`.

### `Geometry/Symplectic/Floer/Cohomology/Gluing/`

The gluing proposition (Decision 2): for the finite sets of data
`α : Floer.ThickeningDatum ω n` with `CurveChart.IsGluingChart α.chart`
(Decision 11), which gives `α.chart.HasUnfoldings`
(`CurveChart.IsGluingChart.hasUnfoldings`), a condition that every datum of
`Floer.UnfoldableThickeningDatum 𝒞` meets under the hypothesis on `𝒞`;
stated so, the folder does not use `Atlas.lean`: openness of the regular
loci of the thickenings, the local form of $s_{J\setminus I}$ (locally, the second
projection of a product $V\times B$, for some open $V$ in
$[0,\infty)^G\times\mathbb R^N$ stratified by its corners), and its
equivariant form for the modified thickenings of
`SmallHamiltonian/Thickening.lean`. The files, in order:

- `Gluing/Linear/`: the index of the weighted realization `x.sobolevL`
  of the linearized operator of a thickened trajectory on a simplex, with
  weights below the spectral gaps of the asymptotic operators: the grading
  difference plus the dimension `finrank ℝ x.flowLineDirections` of the
  faces that hold the flow lines (the dimension of the simplex when no line
  has two equal coordinates in `(0, 1)`) plus the dimensions of the
  obstruction spaces. The curve is fixed in that operator, so the
  translations of the cylinders, which the flow spaces divide out, are
  still among its solutions; the local model of `LocalModel.lean` takes
  them out. See *The index theorem of `Gluing/Linear/`* below.
- `Gluing/Pregluing.lean`: pregluing of a broken
  trajectory at its breaks and bubble nodes, with its flow lines, on a
  manifold, with the thickening parameters, extending `Floer/Pregluing/`;
  with `Gluing/Domain.lean`, `Gluing/FlowLine.lean`, `Gluing/ChartPoint.lean`
  and `Gluing/Norm.lean` before it.
- `Gluing/Newton.lean`: the correction to a solution and its uniqueness,
  by Tau Ceti's `TauCeti.exists_norm_sub_le_apply_eq_zero_and_sub_apply_eq`, of
  which `TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`
  (`Floer/Gluing.lean`) is the case of two cylinders in a vector space;
  with `Gluing/Section.lean`, `Gluing/RightInverse.lean` and
  `Gluing/Quadratic.lean` before it, and `Gluing/Map.lean` and
  `Gluing/Surjectivity.lean` after it. See *Pregluing and the Newton
  iteration of `Gluing/`* below.
- `Gluing/LocalModel.lean`: the statement of the proposition for the
  atlas.
- `Gluing/Equivariant.lean`: the equivariant proposition (Pardon,
  Proposition 10.6.2) for the modified thickenings over the degenerate
  simplices of $z$, compatible with the circle action of
  `SmallHamiltonian/Circle.lean`, at the regular fixed points of
  `SmallHamiltonian/Regular.lean`; from `LocalModel.lean`.

The building issues of this folder are the largest of the part; each is
split again when it is opened if it exceeds a few hundred lines.

#### The index theorem of `Gluing/Linear/`

Building issue 6 builds on the weighted realization of *Floer
trajectories* (`Thickening/Regular/Sobolev/`, its subsection *The
comparison with weighted Sobolev spaces*) and adds only its index, as the
approving review of #23871 asks. Below, `x : Floer.ThickenedTrajectory σ p
q β h 𝔰 I` with `σ : JHSimplex ω n`, so `p` and `q` are the capped ends at
$s=+\infty$ and $s=-\infty$, `β : CylinderClass` goes from the loop of
`q.solution` to that of `p.solution`, and the exponent of the Sobolev spaces is
written `r`, `2 < r < ∞`, as `p` is taken (`Cylinder.lean` also allows
`r = 2`).

**The operator.** The theorem is about `x.sobolevL w Φ hf 𝒜 κ r` itself, for
unfoldings `w`, frames `Φ i : x.CylinderFrame i F` along the cylinders,
maps `f a` equal to `x.u` on the spheres (`hf`), bundle atlases `𝒜 a` there
and an admissible weight
(`x.IsAdmissibleWeight Φ κ δ`); it is Fredholm by
`x.isFredholm_sobolevL`. Its domain is that of `Weighted/Realization.lean`: weighted
`W^{1,r}` sections on the cylinders, `W^{1,r}` sections on the spheres
that agree at the nodes, the directions `ċ` of the flow lines and the
directions `ė` of the vectors. A trajectory with no thickening datum is
the case `I = ∅`, and the spheres cannot be left out, since the gluing of
`Newton.lean` and `LocalModel.lean` is at nodes too; so there is one
theorem, not a second one for trajectories without spheres.

**The statement.** `Floer.ThickenedTrajectory.index_sobolevL`, in
`Gluing/Linear/Basic.lean`: for an admissible weight and `2 < r < ∞`,

`((x.sobolevL w Φ hf 𝒜 κ r).index : ℤ) = q.grading - p.grading + finrank ℝ x.flowLineDirections + ∑ α : I, finrank ℝ α.val.2.E`,

with `grading` the plan's grading of `Moduli/Orbit.lean` (or of
`LoopCappedOrbit.lean`, once trajectories are indexed by
$(\sigma,x,y,\beta)$; then the first two terms are
$\operatorname{gr}(\bar y)-\operatorname{gr}(\bar y+\beta)$ for any
capping $\bar y$ of $y$, which `grading_vadd` shows does not depend on
$\bar y$). The terms come from the pieces of the domain:

- the cylinder `i`, from the capped orbit $\bar a_i$ at its end
  $s=-\infty$ to $\bar a_i+\beta_i$ at $s=+\infty$, with $\beta_i$ the
  class of the cylinder alone: index
  $\operatorname{gr}(\bar a_i)-\operatorname{gr}(\bar a_i+\beta_i)$;
- the sphere `a`, of class $A_a$: index $\dim M+2c_1(A_a)$, by Riemann–Roch;
- the node of each sphere toward the cylinders, one per sphere since the
  dual graph is a tree: $\dim M$ conditions, independent because the
  values of `W^{1,r}` sections at a point of a sphere are arbitrary. The
  breaking punctures between cylinders give no condition: the orbits there
  are fixed, and the weighted sections tend to zero;
- the directions `ċ i`: the dimension of the open face of `σ` that holds
  the line `i`, the number of distinct values in `(0, 1)` of its
  coordinates, since coordinates equal at one time stay equal along the
  line; in all `finrank ℝ x.flowLineDirections`
  (`ThickenedTrajectory.finrank_flowLineDirections`). This is at most `n`,
  and is `n` exactly when no line has two equal coordinates in `(0, 1)`
  (`ThickenedTrajectory.finrank_flowLineDirections_eq_iff`): then the line
  `i` lies in the open face spanned by the vertices from its end vertex to
  its start vertex, of dimension their difference, and these differences
  add up to `n`, as consecutive lines share a vertex and the chain starts
  at `0` and ends at `n`;
- the directions `ė`: $\sum_\alpha\dim E_\alpha$;
- the extra marks add nothing: the curve is fixed, the marks enter only
  through the values of the sections in the finite term, and their
  transversality to the divisors is not a condition of `sobolevL` (it is
  used in `LocalModel.lean`); the terms of finite rank add nothing.

The cylinders and spheres add up to `q.grading - p.grading`, since the
class of the trajectory is the sum of the $\beta_i$ and the $A_a$, and
adding a spherical class $A$ to a capping lowers the grading by
$2c_1(A)$ (`grading_vadd`). The curve being fixed, a solution of the
linearized equation may still move each cylinder along $s$ together with
its line on the simplex; for an unbroken trajectory with no spheres and
`I = ∅`, the stratum of the trajectory has dimension one less than the
index, $\operatorname{gr}q-\operatorname{gr}p$ plus `finrank ℝ x.flowLineDirections` minus one.
The flow space has dimension $\operatorname{gr}q-\operatorname{gr}p+n-1$:
the difference is the number of coinciding coordinates of the line, each
of which gives a corner coordinate, as in the charts of
`SmallHamiltonian/Corners.lean`, so the
trajectory lies on a face of that codimension. The count of the moduli of
the curve, of the translations, of the marks and of these corner
coordinates is `LocalModel.lean`'s.

**Signs.** Tau Ceti's index of a cylinder is
$\mathrm{CZ}(\Psi_+)-\mathrm{CZ}(\Psi_-)$, its loops at $s=\pm\infty$,
and the plan's grading is $\operatorname{gr}=n_M-\mu$ with $\mu$ Tau
Ceti's Conley–Zehnder index, $\dim M=2n_M$ (*Floer trajectories*, *Signs:
the plan against Tau Ceti*). So a cylinder from $\bar a$ at $-\infty$ to
$\bar b$ at $+\infty$ has index
$\mu(\bar b)-\mu(\bar a)=\operatorname{gr}(\bar a)-\operatorname{gr}(\bar b)$.

**The weight.** On `ζ = exp κ • η` the operator is shifted by
`-deriv κ s`, which moves the limit loops to `Φ.limitLoopAtBot + δ • I` and
`Φ.limitLoopAtTop - δ • I`.
`IsAdmissibleWeight` asks those loops to be nondegenerate for every weight
`δ' ∈ Icc 0 δ`, not only for `δ`. The weight is taken off at the level
of these loops, as the entry for `Cylinder.lean` below says: the weighted
field is the field of a path of loops whose limits are the shifted
loops, and since they stay nondegenerate along the whole segment of
shifts, Tau Ceti's
`TauCeti.Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`
gives them the Conley–Zehnder indices of the unshifted limit loops. No
term for the kernels of the asymptotic operators enters: it would only
for a weight above a spectral gap, which `IsAdmissibleWeight` excludes.

**The Tau Ceti theorems.** Of the three that compute the index of a
cylinder operator, only
`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`
(`Floer/Sobolev/PathOfLoops.lean`) applies: it takes any coefficient field
$\partial_s+i(\partial_t-S(s,t))$ whose loops tend at the ends to
infinitesimally symplectic loops with nondegenerate return maps, which is
the form of `frameCoeff Φ`; nothing is asked of $S$ in the middle, where
the frame is not unitary. The other two,
`TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_conleyZehnderIndex_sub`
(`Floer/Sobolev/WeightedIndex.lean`) and
`index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`
(`Floer/Sobolev/TrajectoryIndex.lean`), are for a map into a vector space
with Hamiltonian data and a compatible structure everywhere, which the
frames do not give. All three are on `W^{1,2}` (`H1 F`), so the exponent
is changed first (`Exponent.lean`, below). On the spheres the index is
Tau Ceti's Riemann–Roch theorem
`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_two_mul_finrank_add_of_eulerChar_eq_two`
(`Geometry/Manifold/VectorBundle/Sobolev/CauchyRiemann/SphereIndex.lean`),
with `index_sobolevSuccL` for the order, and the Chern number of the
pulled-back bundle read as $c_1(A_a)$ through Tau Ceti's
`firstChernClass_pullback`. The pieces are put together with Tau Ceti's
`ContinuousLinearMap.index_piMap` (`Analysis/Fredholm/Pi.lean`) for the
product, `ContinuousLinearMap.index_coprod`
(`Analysis/Fredholm/Parametric.lean`) for the finite-dimensional factor
of `ċ` and `ė`, `ContinuousLinearMap.index_restrict`
(`Analysis/Fredholm/Restriction.lean`) for the node subspace, and
`ContinuousLinearMap.index_add_of_hasFiniteRange`
(`Analysis/Fredholm/FiniteRank.lean`) for the terms of finite rank.

**Files**, all in `Geometry/Symplectic/Floer/Cohomology/Gluing/Linear/`:

- `Exponent.lean`:
  `Floer.ThickenedTrajectory.IsAdmissibleWeight.index_weightedOperatorL_eq`:
  for an admissible weight and `2 < r < ∞`, the weighted operator of the
  cylinder `i` (the operator of `Φ.frameCoeff - deriv κ • fst`) has the
  same index on `W1p F r` as on `H1 F`. The two kernels, subspaces of
  different spaces, are linearly equivalent
  (`IsAdmissibleWeight.weightedKerEquiv`, `Exponent/Kernel/Equiv.lean`),
  each element going to the one equal to it almost everywhere: a
  solution in `W1p F r` is smooth
  (`TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_ae_eq`)
  and decays exponentially,
  with its jet in `L²` on windows (`Sobolev/WeightedDecay.lean`, for the weighted
  field, the right-hand side zero and a small rate `μ > 0`), so it is in
  `H1 F`; one
  in `H1 F` is in `W1p F r` by the window-by-window estimates of
  `Analysis/Sobolev/Cylinder/LpEstimate.lean`. The two cokernels have the
  same dimension: an element of `L^{r'}`, $r'=r/(r-1)<2$, that annihilates
  the range is square integrable
  (`IsAdmissibleWeight.memLp_two_of_forall_integral_inner_weightedCoeff_eq_zero`,
  `Regular/Sobolev/Weighted/AdjointDecay.lean`), by
  `TauCeti.CylinderSobolev.memLp_two_of_forall_integral_re_inner_jet_eq_zero`
  (`Analysis/Sobolev/Cylinder/SquareIntegrable.lean`), which adapts the
  proof of Tau Ceti's
  `TauCeti.CylinderSobolev.memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero`
  from coefficients that depend on `t` only to bounded ones that also
  depend on `s`, and whose module docstring credits that proof; and the
  converse inclusion holds since $L^2$ annihilators are smooth and
  decay.
- `Frame.lean`:
  `Floer.ThickenedTrajectory.CylinderFrame.conleyZehnderIndex_limitLoop_sub`:
  the Conley–Zehnder index (`(imInnerSymplecticForm F).conleyZehnderIndex`)
  of the path `dysonSeriesLeft` of the limit loop `Φ.limitLoopAtTop` at
  $+\infty$ minus that of the limit loop at $-\infty$ is
  $\operatorname{gr}(\bar a_i)-\operatorname{gr}(\bar a_i+\beta_i)$.
  The route: the cylinder closed up by its orbits,
  `x.cylinderHomotopy i`, carries the symplectic frame `Φ.homotopyFrame e`
  (`Sobolev/Frame/Homotopy.lean`), which is the limit frames at the ends, so
  `LoopCappedOrbit.grading_sub_grading_of_homotopy` gives the gradings as
  rounded indices of the orbits in the limit frames; these are the indices
  of the limit loops
  (`CylinderFrame.conleyZehnderIndex_eq_frameConleyZehnderIndex_limitFrameAtBot`,
  `…AtTop`), integers since the limit loops are nondegenerate
  (`TauCeti.SymplecticForm.exists_int_conleyZehnderIndex_eq_of_one`); the
  sign is that of *Signs* above.
- `Cylinder.lean`: `Floer.ThickenedTrajectory.CylinderFrame.index_jetOperator_frameCoeff`:
  for an admissible weight and `2 ≤ r < ∞`, the index of the weighted
  operator of the cylinder `i` on `W1p F r` is
  $\operatorname{gr}(\bar a_i)-\operatorname{gr}(\bar a_i+\beta_i)$:
  `Exponent.lean`, then
  `index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub` applied to the
  weighted field itself, read as a path of loops whose limits are the
  shifted limit loops, then the shift taken off those limit loops by
  `conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`, and
  `Frame.lean`.
- `Basic.lean`: `Floer.ThickenedTrajectory.index_sobolevL`, from
  `Cylinder.lean`, Riemann–Roch on the spheres and the lemmas of
  composition above: `sobolevL` is the restriction to the node subspace
  of the product of the cylinder and sphere operators, extended by zero
  on `ċ` and `ė`, plus terms of finite rank, as in the proof of
  `x.isFredholm_sobolevL`; the codimension of the node subspace is
  $\dim M$ times the number of spheres; the dimensions of the faces of the
  lines add up to `finrank ℝ x.flowLineDirections`
  (`finrank_flowLineDirections`); and the gradings add up along the chain of
  cylinders with `grading_vadd` for the spheres.

The building issues of `Gluing/Linear/`, in order; together they are
building issue 6:

1. `Exponent.lean`. Waits for `Sobolev/Frame/Basic.lean` (#24726),
   `Sobolev/Decay.lean` (#24728) and `Sobolev/Weighted/` (#24730);
   split again, kernels and cokernels, if it is large.
2. `Frame.lean`. Waits for `Sobolev/Frame/Basic.lean` (#24726).
3. `Cylinder.lean`. Waits for 1 and 2.
4. `Basic.lean`. Waits for 3 and for `Sobolev/Fredholm.lean` (#24731).

#### Pregluing and the Newton iteration of `Gluing/`

Building issue 7 glues a regular thickened trajectory at its breaks and at
its bubble nodes, and corrects the preglued map to a thickened trajectory.
It follows Pardon's Appendix C [Pardon2016], read in the arXiv source of
arXiv:1309.2370: the setup (§C.1), the pregluing (§C.3), the based section
and its linearization (§C.5), the approximate right inverse (§C.7), the
quadratic estimate (§C.8), the Newton–Picard iteration (§C.9), the gluing
map (§C.10) and the surjectivity of gluing (§C.11). It differs from him in
the function spaces: weighted `W^{k,p}` of *The function spaces of the
gluing in `W^{k,p}`*, in place of his `W^{k,2}` with `k ≥ 6`, the moving
marks following him for `(k - 1) p > 2` (*The based section*). Below,
`x : Floer.ThickenedTrajectory σ p q β h 𝔰 A` is the base point, with `Subsingleton (Aut x)`, every chart of `A`
satisfying `CurveChart.IsGluingChart`, and `x.sobolevL w Φ hf 𝒜 κ r` onto
modulo the directions `ė` of a subset `A' ⊆ A` (Pardon's `E / E'`); that
is what `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevL`,
proved in `Regular/Sobolev/Regularity.lean` of *Floer trajectories*,
gives at a point of the regular locus of `A'`.

**What is glued, and over which stratum.** The glued trajectories have the
same type, the same stratum `𝔰` and the same set `A` as `x`: a
trajectory broken at least as `𝔰` may have fewer breaks than `x`, so the
type `Floer.ThickenedTrajectory σ p q β h 𝔰 A` already holds them, and no
map between index sets is needed. As in Pardon's
$\mathbb C^d\times(\mathbb R_{\ge0}^{k-1})^{\le\mathfrak s}$, a break of `x`
whose capped orbit is a cut pair of `𝔰` is never glued, and the flow lines
move only inside the face spanned by `𝔰.vertices`.

**The gluing parameters.** `Floer.ThickenedTrajectory.GluingParam x`
(`Gluing/Domain.lean`), a structure:

- `a j ∈ [0, 1)` at each break `j : Fin x.domain.length` whose orbit is
  not a cut pair of `𝔰`; `a j = 0` keeps the break, and `a j = e^{-2R}`
  joins the cylinders `j` and `j + 1` with the shift `R` of Tau Ceti's
  `TauCeti.Floer.preglue`: the glued cylinder is the cylinder `j`
  translated by `R` for `s ≤ -1` and the cylinder `j + 1` translated by
  `-R` for `s ≥ 1`, with no twist in `t` (Pardon's main necks, with his
  `e^{-6S}` renormalized). These are the coordinates of the breaking
  half of `[0,∞)^G` in `LocalModel.lean`;
- `τ v ∈ ℂ` at each bubble node (a node not between consecutive
  cylinders), small: the plumbing `z z' = τ v` in fixed circular
  coordinates at the two branches, Möbius coordinates on a sphere and
  `e^{2π(s + i t)}` recentred at the point of attachment on a cylinder
  (Pardon's bubble necks). Plumbing two standard spheres, or a sphere
  into a cylinder, in such coordinates gives again a standard sphere or a
  cylinder with an explicit coordinate, so the glued domain is again a
  `Floer.TrajectoryDomain`, with no uniformization;
- `y`, the positions of the nodes and of the attachment points on the
  components, in a slice transverse to the automorphisms of the
  components, as Pardon's family `(j_y, A_y)`;
- `c`, the coordinates of the faces of the simplex: for each flow line,
  the barycentric coordinates in `[0, ε)` of the vertices of `𝔰` strictly
  between its end vertex and its start vertex at which the line's own
  barycentric coordinates vanish, `Floer.ThickenedTrajectory.faceVertices`
  (Pardon's $\bar H^i\to H^i$). These are the face half of `[0,∞)^G`.

The glued domain `Floer.TrajectoryDomain.glue` (`Trajectory/Glue/Basic.lean`)
joins consecutive cylinders as `TrajectoryDomain.concat` (`Trajectory/Concat.lean`)
puts them side by side, but with the neck; points off the necks descend to
it (`glueIncl`), marks and attachment points included. The glued flow lines
(`Gluing/FlowLine.lean`) are Pardon's $\ell_{\alpha,w}$, written with
`SimplexFlowLine.tan_pi_mul_apply_div_two`: the line from the start vertex
of the line `j` to the end vertex of the line `j + 1` on which, at
time `0`, `tan (π x_k / 2)` is that of the line `j` times $e^{-\pi^2R}$ on the
coordinates that it moves, and that of the line `j + 1` times
$e^{\pi^2R}$ on those that the line `j + 1` moves
(`SimplexFlowLine.glue`). The coordinates `c` move the two lines off
their faces before they are glued, not the glued line afterwards
(`SimplexFlowLine.moveOffGlue`): the weights of `c` at the vertices at
or above the common vertex move the line `j`, the others move the line
`j + 1` (`SimplexFlowLine.moveOff`), and the moved lines still meet at
that vertex. For every `c ≥ 0` of sum less than `1`, the moved glued
line then tends to the common vertex on the neck, as `R + s` and `R - s`
tend to `∞`, so that `σ.J` and the Hamiltonian there are those of the
vertex (`SimplexFlowLine.eventually_J_moveOffGlue_eq_vertexJ`,
`SimplexFlowLine.eventually_H_moveOffGlue_eq_vertexH`), and on the neck
the equation is the cylindrical one of the vertex. Moving the glued
line itself would not do: a weight at a vertex above its start vertex
makes coordinates positive at time `0` that `tan (π x / 2)` multiplies
by $e^{\pi^2(R-T)}$ at time `-(R - T)`, for a fixed `T`, so the neck would need `c`
small against $e^{-\pi^2R}$. The pregluing uses `moveOffGlue`.

**The chart points of the glued segments.** A glued thickened trajectory
needs, for each datum `α`, the point `b α` and the isomorphism `φ α` of
its glued marked segment onto a fibre of the chart. Pardon takes them from
the universality of the universal curve (§C.1, on the linear map λ). Of
`CurveChart.IsGluingChart`, the remarkings (`CurveChart.Remarking`, its
`base` and `move`) give them when the marks move and the curve stays; the
gluing coordinates are not used by this building issue. Neither gives them
when nodes of the segment are smoothed, and a `CurveChart` does not ask
`classify` to be open. So the building issue needs a further clause of the
gluing condition, the regluing clause of #28410: near each fibre, the
curve with its nodes moved along their branches by `σ`, smoothed at them
by `z z' = τ` in fixed coordinates, and with its marks moved, has a point
of the base and an arrow onto its fibre, continuous in all parameters for
points off the discs of radius `√‖τ‖` at the smoothed nodes
and, for fixed `(σ, τ)`, smooth in the marks and the point off the nodes
that stay, and an unfolding at `σ = 0`, `τ = 0`. Decision 11 makes such
a clause a change of the design, with its argument for the universal
curves (the cross ratios of the smoothed curve are rational in the plumbing coordinates); #28410
proposes it, and the issue of `Gluing/ChartPoint.lean` waits for it.
`Gluing/ChartPoint.lean` then gives `b α`, `φ α` and the perturbation
terms `ThickeningDatum.cylinderPerturbation` and
`ThickeningDatum.spherePerturbation` on the glued domain, as functions of
the gluing parameters and of the positions of the marks.

The glued domain `GluingParam.glueDomain` and the curve of the regluing
clause at `Floer.ThickenedTrajectory.reglueParam x α g` are glued at the
same parameters (`GluingParam.glueParam_deformDomain`), and for
positions `y` near `0` also in the same coordinates at every node. The
glued domain smooths a node in the
coordinate `TreeCurve.centeredCoord` of the moved domain, centred at the
moved flag point; the regluing smooths it in the centred coordinate of
`x.domain`, rescaled by `ε` and translated by `σ`. At a finite flag point
`a` moved to `a'` these are `z - a'` and `(z - a') / ε`. A flag point
`∞` does not move: the slice keeps every special point at `∞` in place,
on the sphere components as on the cylinders
(`TrajectoryDomain.stratumPoint_of_mem_stratumSlice_of_eq_infty`).
`TrajectoryDomain.sliceIndices` takes the `min 3 k` fixed points of a
sphere component with `k` special points so that they include its point
at `∞`; a component has at most one
(`TrajectoryDomain.card_filter_infinityIndices_le_one`), so this is
always possible and the number of slice parameters is unchanged. There
the two coordinates are `1/z` and `1 / (ε z)`, and in both cases the two
curves agree. This choice of slice is needed: if a flag point `∞` of a
sphere moved to a finite `a'`, the two coordinates would be `u = z - a'`
and `(1/z - 1/a') / ε = -u / (ε a' (a' + u))`, whose derivative at `0` is
`-1 / (ε a'²)` and not `1 / ε`, so the curves would differ to first order
in the plumbing parameter, and as `a'` tends to `∞` with `y → 0` the
glued domain would not be continuous in `y` at `y = 0`. The converse
needs `y` small: `TreeCurve.stratumChart` may send the point `∞` of a
sphere component to a finite `w₀`, and `TreeCurve.stratumPoint` moves a
free flag point affinely in that chart, so a large position can carry a
finite flag point to `∞`, where the two coordinates differ again. Since
`w₀` lies at positive distance from the chart coordinates of the special
points, this cannot happen for `y` in a neighbourhood of `0` in the
slice. So on that neighbourhood `Gluing/ChartPoint.lean` reads `φ α` off
the regluing clause at `reglueParam` at every node.

The glued segment is the smoothing of the segment of `g.deformDomain`
(`gluedSegmentIso`), and the plumbed curve is a smoothing of
`c.fibreTree (x.b α)`, but in general no `TreeCurve.Iso` joins these
two trees: `x.φ α` starts at the segment of `x.domain`, and on a
component with four or more special points the moved positions have
other cross ratios. A smoothing `C.smoothing τ h hy` sees `C` only
through its components, nodes and branches and the components of its
marks, together with the data `(Z, y, τ)`; where the special points of
`C` sit does not enter. So the two smoothings are compared along an
isomorphism of Serre graphs, not of trees of spheres.

- `Smooth/Plumbing/Smoothing/Iso.lean` takes, in place of `e : C.Iso C'`,
  an isomorphism `φ : (serreGraph C.data).Iso (serreGraph C'.data)` that
  sends the component of each mark of `C` to the component of the mark
  of `C'` with the same label:
  `TreeCurve.smoothingIsoOfSerreGraphIso`, with `hτ` read as
  `τ' (φ.equivE p).1 = τ p.1` and `hZ`, `hyM` along `φ.equivE` and
  `φ.equivV`, the form in which
  `TreeCurve.exists_transitionMatrix_branchMatrix_equivV_mul_eq_smul`
  already takes `φ`. The classes correspond by the collapse of `φ`
  (`TauCeti.SerreGraph.Iso.collapse`), as in
  `SerreGraph.Iso.contractClassEquiv`. It replaces
  `TreeCurve.Iso.smoothing`, `Iso.smoothing_mk` and the lemmas on the
  maps of classes, nodes and branches, which nothing else uses; an
  `e : C.Iso C'` enters through `e.toIso.toSerreGraphIso` and
  `TreeCurve.Iso.vertexEquiv_fst_point`.
- `Gluing/PlumbedSegment.lean` builds the isomorphism of Serre graphs
  from the segment of `g.deformDomain` onto that of `x.domain` that is
  the identity on components (`mem_segmentSet_deformDomain_iff`) and on
  nodes (`GluingParam.deformSegmentFlagEquiv`), and follows it by
  `((x.φ α).trans (c.fibreTreeIso (x.b α))).toIso.toSerreGraphIso`.
  The hypotheses `hτ` (from
  `GluingParam.reglueGlue_comp_edgeEquiv_symm_fibreTreeIso`), `hZ` and
  `hyM` of the comparison are stated along this composite, with `M v`
  the Möbius matrix of `(x.φ α).trans (c.fibreTreeIso (x.b α))` on the
  component `v` of `x.domain`, and so is the condition on the
  components of the marks, the extra marks at `(x.φ α)⁻¹ ∘ x'`
  included.

Proving instead that the smoothing of the moved segment is that of the
segment of `x.domain`, by the identity on classes, would not be shorter:
the two segments have different types of components and of nodes
(subtypes for two predicates), so it needs the same identification of
their combinatorics, and is then the comparison above along the
isomorphism of Serre graphs of the two segments, with every `M v = 1`.

**The norms of the glued domain** (`Gluing/GluedNorm.lean`; the glued
admissible weight is in `Gluing/Norm.lean`). These are the norms of
order one, at the exponent `r` and with the rate `δ_b = 1 - 2/r`. The
gluing in `W^{k,p}` measures the glued domain in the norms of *The
function spaces of the gluing in `W^{k,p}`* below, of which these are
the case `k = 1`, `p = r`; there the rate `δ_b` is chosen once for all
classes, and at `g = 0` the equivalence with the norms of
`x.sobolevDomain`, proved below for `k = 1`, is replaced for `k ≥ 2` by an
inclusion and elliptic regularity. The error
estimate, the based section, the right inverse and the quadratic
estimate are uniform statements in `g`, so they are made in one family
of norms, fixed here before the preglued map. These are not the norms
of `x.sobolevDomain` read in the coordinates of the glued domain. The
glued domain is again a `Floer.TrajectoryDomain`, and its coordinate
shrinks the compact part of an absorbed sphere: plumbing a sphere whose
parent flag is `∞` into a cylinder at `a ≠ 0` gives `z = a + τ w`, and a
one-form of size `ε` on a fixed annulus of the sphere, such as the
`∂̄` defect of `x.u ∘ (domainMotion g hy)⁻¹` when a child flag of the
sphere moves by `d`, has `L^r` norm of order `ε |τ|^{2/r - 1}` in `z`.
Since `d` and `τ` tend to `0` independently, `d = |τ|^{1 - 2/r}` keeps
that norm of order one, and the estimate fails in it. As in
[Pardon2016] §C.4, where the glued curve keeps each old component away
from its ends with its own metric, the norms below keep each old
component at its own scale.

The file uses nothing of the later steps: the norms take as parameter
a radius `ρ₀ : ℝ`, with no condition on it; their uses choose `ρ₀ > 0`
below which the discs about the special points of each component are
pairwise disjoint, and that condition enters only through the
representatives. The frames in which sections and
one-forms are read as vector-valued functions, at each bubble node a
frame `Ψ : GluedCurve _ → F ≃L[ℝ] E` on the glued domain, one for both
sides (a trivialization of `TM` near the value of `x.u` at the node,
composed with the map), and frames along the map on the cores and the
necks, are not parameters of the norms: they enter only through the
relation that a family of representatives represents a section or a
one-form.
`Gluing/Pregluing.lean` takes `ρ₀ = x.motionRadius / 2`,
which meets this condition at a special point at `∞` as at the finite
ones, since the clearance of `x.motionRadius` below includes the disc
about `∞`; and, at each node, the frame of the chart of its flattening;
`Gluing/Section.lean` passes the glued frames of the cylinders and the
bundle atlases on the spheres.

- *Cores.* At the value `ρ₀ = x.motionRadius / 2` that the later files
  use, for `y` with `|a'_f - a_f| < ρ₀` the core contains the annuli
  where the motion acts: with `ρ = x.motionRadius`, the closed disc of
  radius `ρ₀` about a moved finite flag point lies in the open disc of
  radius `ρ` about its old position, and the closed disc of radius `ρ₀`
  about a special point at `∞`, the set `|z| ≥ 2 / ρ`, misses the closed
  discs of radius `2 ρ` about the finite ones, which hold these annuli.
  The core of a component
  `v` of `x.domain` is `v` minus the open discs of radius `ρ₀` about
  its special points, in their circular coordinates, centred at the
  moved positions of `g.deformDomain` (for a cylinder, also minus its
  ends, as now). Through `glueIncl` and the composite of
  the plumbings it lies in the glued domain for small `τ`; there a
  section and a one-form are read back in the coordinate of `v`, by the
  plumbing maps, which are holomorphic and so carry `(0,1)`-forms to
  `(0,1)`-forms, and get, in the given frames, the `W^{1,r}` and `L^r`
  norms of that core, as `x.sobolevDomain` and its codomain measure
  them there. The cores of absorbed spheres are among them,
  at any depth of the tree.
- *Bubble necks.* On the neck of a bubble node with `τ ≠ 0`, between
  the two circles of radius `ρ₀`, take `s = -log (|w| / ρ₀)` in the
  circular coordinate `w` of one side, so that `s ∈ [0, L]` with
  `L = log (ρ₀² / ‖τ‖)`, and `L - s` is the same function for the other
  side. Values are read in the given frame of the node, one frame for
  both sides. With
  `δ_b = 1 - 2/r`, `m` the mean of `ξ` over the middle circle
  `s = L/2`, and the weight `e^{δ_b min (s, L - s)}`, the neck
  contributes `|m|` plus the weighted `L^r(ds dt)` norms of `ξ - m`,
  `∂_s ξ` and `∂_t ξ`; a one-form `η` contributes the weighted
  `L^r(ds dt)` norm of `η (∂_s)`. The rate `δ_b` does not depend on the
  admissible weight `δ` of the main ends.
- *Unsmoothed bubble nodes* (`τ = 0`): each side is an end
  `s ∈ [0, ∞)` with the weight `e^{δ_b s}`, the anchor is the value at
  the node, counted once for the two branches.
- *Breaks.* The necks and ends of the cylinders carry the glued
  admissible weight, defined in `Gluing/Norm.lean` (see *The based
  section*); the cores of the glued cylinders are translates, already
  at their own scale.

What the sum takes. Each piece above is a seminorm on a set, on the
Sobolev space of the coordinate of its piece (on the cylinders,
`MeasureTheory.Lp.restrictSeminorm` on `Lp F r stripMeasure` and
`TauCeti.CylinderSobolev.W1p.restrictSeminorm` on `W1p F r`), applied
to a representative: an element of that space whose value agrees almost
everywhere on the piece with the read-back of the section or one-form,
weighted as the piece says. So the norms of this file are seminorms on
the product, over the pieces, of these spaces: the sum of the seminorms
of the components. They are not seminorms on sections of the glued
domain itself, since the derivatives that the `W^{1,r}` pieces measure
belong to the representatives, and the space of `W^{1,r}` sections of
the glued domain is built only in `Gluing/Section.lean`, after this
file. Two families of representatives of the same section, or of the
same one-form, have the same sum: on each piece their values agree
almost everywhere, hence so do their derivatives, by Stampacchia's
theorem. `Gluing/Section.lean` measures an element of the glued
`sobolevDomain` through the family of representatives that it reads
off that element.

The file proves two things about these norms. First, the Hardy
bound, in an `Analysis/` file of its own
(`Analysis/Sobolev/Cylinder/Anchored.lean`): on an end,
`‖e^{δ_b s} (ξ - ξ(∞))‖_r ≤ δ_b⁻¹ ‖e^{δ_b s} ∂_s ξ‖_r`, integrating
`∂_s ξ` from `s` to `∞` against the kernel `e^{-δ_b t}` (smooth maps
first, then density and the continuity of point evaluation for
`2 < r`); on a neck, the same towards the middle circle on each half,
applied to the circle means, plus Poincaré's inequality on each circle
for `ξ` minus its circle mean, with constants independent of `L`. Second, at `g = 0`, in
the frames of `x`, no node is smoothed: on a disc about a
node, `z = ρ₀ e^{-s - 2π i t}` makes the weighted `L^r(ds dt)` norms of
the derivatives and of the one-forms equivalent to the flat `L^r` norms
on the disc, with constants that depend on `ρ₀` and `r` (this is why
`δ_b = 1 - 2/r`), and with the Hardy bound the norm at
`g = 0` is equivalent to that of `x.sobolevDomain`, with constants that
depend on `x` and `r` only. So nothing changes at `g = 0`: `sobolevL`,
its kernel and `surjective_gluingSectionDeriv_iff` are the same in
either norm. That for each fixed `g` the norms are equivalent to those
of the glued `sobolevDomain` and of its codomain, so that the spaces,
their completeness and the Fredholm property are unchanged, is proved in
`Gluing/Section.lean`, which builds that space from the glued frames;
its constants may depend on `g`, so the uniform statements below are
made in these norms and not in the others.

In these norms the test above does not defeat the estimate: the motion
acts only on fixed annuli of the cores, where its defect is `O(d)`. On a
bubble neck the error is Pardon's (§C.6), with his `δ < 1` replaced by
`δ_b < 1`: where the cut-off acts, at distance `S` from the core, `x.u`
minus its value at the node is `O(e^{-S})` with its derivatives, which
against the weight gives `O(e^{-2S/r})`; where the map is constant on a
neck of a sphere absorbed into a cylinder, only the Hamiltonian term is
left, and the one-form of the cylinder's `t` is `O(e^{-s})` from the
cylinder's side, which gives the same order; on the core of such a
sphere that term is `O(‖τ‖)` in the sphere's coordinate. The weighted `Lᵖ` norm of
`tendsto_norm_pregluingError` below is the norm of the codomain
defined here.

**The preglued map** (`Gluing/Pregluing.lean`).
`Floer.ThickenedTrajectory.pregluedMap x g`, on the punctured glued
domain, agrees with `x.u` off the necks, read through the motion of the
special points below.

*Reading `x.u` on the moved domain.* The glued domain glues
`g.deformDomain`, whose components and coordinates are those of
`x.domain` but whose nodes and points of attachment sit at the moved
positions. Read at the same `(v, z)`, `x.u` does not descend to its
glued curve when `y ≠ 0`. So `x.u` is first carried along a family of
diffeomorphisms of the components,
`Floer.ThickenedTrajectory.GluingParam.domainMotion g hy v` (`Gluing/Motion.lean`),
of `OnePoint ℂ` for each component `v`:

- `ρ = x.motionRadius > 0` is fixed by `x`: on each component, the open
  discs of radius `2 ρ` about the special points of `x.domain` are
  pairwise disjoint, and the closed ones contain no extra mark of any
  datum (the marking of a datum keeps its extra marks off the nodes, and
  they are finitely many), so that every extra mark lies at distance
  more than `2 ρ` from each finite special point of its component. The
  disc about a special point at `∞` is taken in its coordinate `1/z`, so
  it is `|z| > 1 / (2 ρ)`, so on a component with such a point every
  finite special point `a` has `|a| + 2 ρ ≤ 1 / (2 ρ)`. These are
  finitely many conditions, each true for small `ρ`;
- the motion is `z ↦ z + Σ_f χ (z - a_f) (a'_f - a_f)`, the sum over the
  finite flag points `a_f` of `v` with moved positions `a'_f` in
  `g.deformDomain`, for one smooth bump `χ` (`ContDiffBump` at `0` of
  radii `ρ` and `2 ρ`); it is Tau Ceti's `LipschitzWith.idAddDiffeomorph`
  (`Geometry/Manifold/Diffeomorph/Perturbation.lean`) of `ℂ`, equal to the
  identity off a compact set and so extended by `∞ ↦ ∞`;
- `hy : g.IsSmallMotion` is the smallness that this needs: every finite
  flag point stays finite, and `|a'_f - a_f|` is small enough, against
  `ρ` and the Lipschitz constant of `χ`, that the sum is `K`-Lipschitz with
  `K < 1`; then also `|a'_f - a_f| < ρ`. It holds eventually along
  `GluingParam.nearZero` (`GluingParam.eventually_isSmallMotion_nearZero`), by
  the continuity of `TreeCurve.stratumPoint` at `0` and the argument of
  the paragraph above that keeps finite flag points finite for `y` near `0`.

Its API: it carries each flag point of `x.domain` to its position in
`g.deformDomain` (`GluingParam.domainMotion_flagPoint`), so that
`x.u ∘ (domainMotion g hy)⁻¹` agrees at the two sides of each moved node
and descends; it is the translation by `a'_f - a_f` on the disc of radius
`ρ` about `a_f` (`GluingParam.domainMotion_eq_add`), so its inverse is the
opposite translation on the disc of radius `ρ` about `a'_f`; it is the
identity off the open discs of radius `2 ρ` (`GluingParam.domainMotion_eq_self`),
hence on a neighbourhood of each extra mark of the data, by the
clearance above, and near `0` and `∞` of the cylinders; it is the
identity at `g.y = 0` (`GluingParam.domainMotion_zero`,
along `deformDomain_zero`); and its inverse is jointly continuous in
`(g.y, z)` (Tau Ceti's `LipschitzWith.continuous_idAddHomeomorph_symm`) and,
on the open set of small `y`, jointly smooth
(`ContDiffOn.parametric_invFunOn`, as in Tau Ceti's
`LipschitzWith.contDiffAt_idAddSmulHomeomorph_symm`). Off the necks,
`pregluedMap x hF g hr hy` at `glueIncl (v, w)` is `x.u (v, (domainMotion g hy v)⁻¹ w)`.
This fits the coordinates of the paragraph on chart points: in the
coordinate `w - a'_f` centred at the moved flag point, the preglued map
near the node is `x.u` in the coordinate `z - a_f` of `x.domain`, so
the flattening below reads `x.u` as it would at `y = 0` with the same
node parameter, once the neck
discs of the node parameters lie in the discs of radius `ρ`, which holds
for small `τ`. The extra marks stay where they are, so their descent
through `glueIncl` is unchanged. `pregluedMap` is stated only for `g` with
`hy`, as `glueDomain` is for `g` with `hr`; the error estimate below
holds eventually, for all such `hr` and `hy`, along
`nearZero x ⊓ Filter.comap (fun g ↦ g.c) (𝓝 0)`, which also takes the
face coordinates to `0`. Along `nearZero` alone it fails: there `g.c` is
free, and at `a = 0`, `τ = 0`, `y = 0` with a fixed `c ≠ 0` the preglued
map is `x.u`, which need not solve the equation of the flow lines moved
by `c` (`SimplexFlowLine.moveOffGlue`) on the compact pieces. The
assertions on the motion alone, such as
`eventually_isSmallMotion_nearZero`, stay along `nearZero`.

- On the neck of a break, it is read in one periodic family `κ` of Darboux
  charts along the orbit of the break, for both cylinders: the data of
  `Floer.IsLoopChartAtTop` for the cylinder `j` and of
  `Floer.IsLoopChartAtBot` for the cylinder `j + 1`, with the same `κ`
  (`Floer.exists_loopChart_floer_of_tendsto_orbit_atTop` takes `κ` as
  given; its version at `-∞` is stated if it is still missing, and
  `Floer.exists_loopChart_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`
  gives the decay). In the chart the orbit is `0`, so the map is
  `κ (t, TauCeti.Floer.preglue 0 v_j v_{j+1} R (s, t))`. In the chart the
  equation is a Floer equation in `F`
  (`Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff_of_hasFDerivAt`), the
  perturbation terms vanish near the ends
  (`ThickenedTrajectory.eventually_forall_cylinderPerturbation_eq_zero_atTop`),
  and the error is Tau Ceti's: `O(e^{-κ R})`
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le_of_eqOn`),
  and in `Lᵖ` (`exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`).
  This replaces Pardon's exponential map on the main necks by Tau Ceti's
  linear pregluing in the chart.
- On the neck of a bubble node, Pardon's flattening: in the extended chart
  at the value of `x.u` at the node, the map times a cut-off on each
  circular end, constant in the middle of the neck. Tau Ceti has no
  pregluing at a node of spheres; the error estimate is Pardon's §C.6.

The flow lines are the glued ones, the vectors `e α` are those of `x`.
The preglued object is not a thickened trajectory: it solves no equation,
and its divisors meet it near, not at, the descended marks. The theorem
of the file is the error estimate,
`Floer.ThickenedTrajectory.tendsto_norm_pregluingError`: the weighted
`Lᵖ` norm of the left sides of `cylinderOperatorOfTerms_eq_zero` and
`sphereOperatorOfTerms_eq_zero` at the preglued map tends to `0` along
`nearZero x ⊓ Filter.comap (fun g ↦ g.c) (𝓝 0)`. On the compact pieces
the moved flow lines tend to those of `x` as `c → 0`
(`SimplexFlowLine.tendstoUniformlyOn_moveOffGlue_sub` and its `add`
version). The motion changes the error in two ways. On the annuli
`ρ ≤ |z - a_f| ≤ 2 ρ`, fixed in the coordinate of each component, the
motion and its inverse differ from the identity in `C¹` by at most a
constant fixed by `x` and `χ` times `max_f |a'_f - a_f|`, so the new
term, with the domain data read at the moved point, is pointwise at
most such a constant times `max_f |a'_f - a_f| (1 + |d(x.u)|)` in the
original metric of that component. On the discs of radius `ρ` the
motion is a translation, hence holomorphic, so the `∂̄_J` part gains no
derivative term; but `J`, the Hamiltonian term and the thickening terms
of `cylinderOperatorOfTerms` are read at the translated point, which
adds a term of order zero, pointwise at most such a constant times
`max_f |a'_f - a_f|`. Near the breaking punctures the motion is the
identity. These pointwise bounds make the error small only in a norm
that keeps each old compact core at its own scale, the cores of bubbles
absorbed into a cylinder among them: in the plain norm of the glued
coordinate, the term of a flag moved on a sphere plumbed with parameter
`τ` need not tend to `0` (#31966). So the norm of this estimate on the
bubble necks and on absorbed bubbles is to be chosen before it is
stated, as #31966 asks. The linearization `D_g` below is taken at fixed `g`, and the
motion is the identity at `g.y = 0`, so the block form of `D_g` at
`g = 0` does not see it.

*The error in the norms of order `k`.* The preglued map does not depend
on the class; the estimate does. `tendsto_norm_pregluingError` is stated
for every class `k ≥ 1`, `2 ≤ p < ∞`, `k p > 2`, in the norm of
`Y^{k-1,p}_g` of *The function spaces of the gluing in `W^{k,p}`*, and
for every family of frames whose derivatives of order at most `k` are
bounded independently of `g`; the frames of *Frames*, which
`Gluing/Section.lean` uses, are such a family, so the section need not
reuse frames built here. At `k = 1`, `p = r` it is the statement above.
Each term of the error is smooth, and its cylindrical derivatives of
order at most `k - 1` have the order of its values:

- on a break neck, the error of Tau Ceti's linear pregluing in the chart
  is supported where the cut-off acts, and its derivatives are
  `O(e^{-κ R})` by the bounds of every order at the ends
  (`exists_loopChart_cylinderMap_bounded_atTop` and `_atBot`,
  `Regular/Sobolev/HigherOrder/EndBound.lean`) and the bounded
  derivatives of the cut-off; Tau Ceti states the bound on the values
  only, so the file proves the one on the derivatives, by the same
  argument;
- on a bubble neck, where the cut-off acts at distance `S` from the
  core, `x.u` minus its value at the node is `O(e^{-S})` with all its
  cylindrical derivatives, which against the weight gives
  `O(e^{-(1 - δ_b) S})`;
- on the annuli where the motion acts, the motion and its inverse differ
  from the identity in `C^k` by at most a constant times
  `max_f |a'_f - a_f|`, since the bump `χ` is fixed;
- on the compact pieces the moved glued flow lines and their derivatives
  in `s` tend to those of `x` as `c → 0` and `R → ∞`, since they solve the
  flow equation with data smooth in the parameters, and the
  perturbation terms read through the glued chart points tend to those
  of `x` with their derivatives in the point, since `φ α` is holomorphic
  in the point and its values converge on a slightly larger set. These
  terms are there even where `domainMotion` is the identity: the
  equation changes with the flow lines and the chart points, not only
  with the domain;
- on the core and the neck of a sphere absorbed into a cylinder there
  are also terms of order `|τ|` from `J_t`, from the flow-line data and
  from the perturbation terms read at the moved point, smooth in the
  sphere's coordinate with derivatives of the same order.

**The based section** (`Gluing/Section.lean`). The corrections are
`exp_{u_g} ξ`, for Tau Ceti's exponential map
`TauCeti.Manifold.riemannianExp` of a smooth metric
(`TauCeti.nonempty_contMDiffRiemannianMetric`), smooth near the zero
section (`TauCeti.Manifold.isOpen_setOfPred_mem_expDomain`,
`TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle`), as
`exists_contMDiff_tangentBundle_curves` (`VectorBundle/Tangent/CurveFamily.lean`)
already uses it. Since `t ↦ exp (t • ξ)` leaves `u` with velocity `ξ`
(`TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero`), it is a
`Floer.ThickenedTrajectory.Variation` when `u` is a thickened trajectory,
and the derivative of the section at `0` is, at `g = 0`, `sobolevSuccL`
(*The section* below). The domain is `X^{k,p}_g` of *The function
spaces of the gluing in `W^{k,p}`* below, in the frames given there (the glued frames of the
cylinders, which on a neck are `d κ_t` after the unitary loop frame of
the chart, the same on both sides, and the bundle atlases on the
spheres), and the codomain is `Y^{k-1,p}_g`. These spaces are complete
(`Gluing/GluedSpace.lean`), and the Fredholm property at each `g` comes
from the squares of *Comparisons across classes*; they are not compared
with the norms of a glued `sobolevDomainSucc … p (k - 1)`, from which
they differ at a node that `g` keeps when `k ≥ 2` (*At `g = 0` and at a
kept node*). At `k = 1`, `p = r` they are the
norms of `Gluing/GluedNorm.lean`, which are the case `(1, r)` of the
spaces when `r ≤ 2 / (1 - δ_b)`, so that the rule of the rates gives
`1 - 2/r` there. The break necks carry the glued admissible weight
(on a neck, `κ'` is `δ` on the side of the cylinder `j` and `-δ` on the
other, as Pardon's weights on the necks), so that on each cylinder the
weighted coefficient field is Tau Ceti's `TauCeti.gluedCoeff` of the two
weighted coefficient fields `CylinderFrame.weightedCoeff` at order one,
and the smooth coefficient of *Frames* at order `k`. The classes are
those of *The function spaces of the gluing in `W^{k,p}`*: `k ≥ 1`,
`2 ≤ p < ∞`, `k p > 2`. The gluing uses finitely many of them, and the
weight `δ` is the least of the values that these classes ask for.

**The marks as functions of the correction** (classes with
`(k - 1) p > 2`, that is `k ≥ 2` for `p > 2` and `k ≥ 3` for `p = 2`).
Each datum keeps its own marks, label by label, and marks of different
data may coincide (the implementation notes of
`Floer/Moduli/Thickening/Basic.lean`). Nearby solutions can pull two
coinciding marks apart: for `u z = (z, 0)` in `ℂ²` and the divisors
`{x = 0}` and `{x = y}`, both met transversally at `z = 0`, the map
`z ↦ (z, ε)` meets them at `0` and at `ε`. So no single diffeomorphism
of the glued domain follows the marks of all data. As in [Pardon2016]
§C.5, the section keeps one fixed domain for each `g`, and each mark of
each datum becomes a function of the correction, found by the implicit
function theorem; two of these functions may take the same value at
`0`. The unknown is `ζ = (ξ, ċ, ė)`, with `v = exp_{u_g} ξ`, the flow
lines moved by `ċ` and the vectors `e α + ė α`.

- *Patches.* For each datum `α` and extra mark `k` of `α`, a closed disc
  `P α k` about the descended mark, in the coordinate of its component,
  of radius below `x.motionRadius`, so that it lies in a core, off the
  necks, and `u_g = x.u` on it (`GluingParam.domainMotion_eq_self`); the
  frame on it does not depend on `g`. Only the glued flow line, read at
  the points of the patch, depends on `g`, continuously, and in `C¹` it
  tends to that of `x` along `nearZero x ⊓ Filter.comap (fun g ↦ g.c) (𝓝 0)`.
- *The incidence function.* `G_g α k (ζ, z) ∈ ℝ × ℝ`, for `z ∈ P α k`:
  the normal coordinates, in a divisor chart of `α`, of `v z`, the time
  of `z` and the moved flow line at `z`, read through the face map of
  `α`. At `g = 0`, `ζ = 0` it vanishes at the mark `a α k`, and its
  derivative in `z` there is the isomorphism
  `Floer.IsTransverseAt.normalEquiv`.
- *`C¹` control.* For `(k - 1) p > 2` the restriction of `X^{k,p}_g` to
  `P α k` lands in `C¹(P α k)`, with a bound independent of `g`: the first
  weak derivatives lie in `W^{k-1,p}` of the disc, and Tau Ceti's
  `TauCeti.Wkp.exists_morreyEmbeddingL_complexBall` puts them in a
  Hölder space, with `q = p` for `p > 2` and `q = 4` for `p = 2`. So the
  joint evaluation `(ξ, z) ↦ ξ z` is `C¹` on `X^{k,p}_g × P α k`, with
  derivative `(η, h) ↦ η z + dξ(z) h`, and `G_g α k` is `C¹`.
- *The marks.* `Floer.ThickenedTrajectory.GluingParam.gluingMark x g α k ζ`,
  the unique zero of `G_g α k (ζ, ·)` in a disc about `a α k` of radius
  independent of `g`, for `‖ζ‖` small and `g` near `0`. The derivative of
  `G_g α k (ζ, ·)` differs from `normalEquiv` by at most a constant times
  `|z - a α k| + ‖ξ‖ + o(1)`, the `o(1)` from the flow line as `g → 0`, so
  Mathlib's `ApproximatesLinearOn.injOn` and
  `ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`
  give existence and uniqueness on one disc for all these `(g, ζ)`, and
  `HasStrictFDerivAt.implicitFunction`, with that uniqueness, gives
  that `gluingMark` is `C¹` in `ζ` with derivative
  `-(∂_z G)⁻¹ ∂_ζ G`. At `ζ = 0` the mark need not be `a α k`, since the
  preglued object meets the divisors near the descended marks, not at
  them; it tends to `a α k` as `g → 0`.
- *Centred bounds.* `GluingParam.norm_gluingMark_sub_le` and
  `GluingParam.norm_fderiv_gluingMark_sub_le`:
  `|gluingMark ζ - gluingMark 0| ≤ C ‖ζ‖` and
  `‖D gluingMark ζ - D gluingMark 0‖ ≤ C ‖ζ‖` on a ball, with `C` and
  the radius independent of `g`. The second comes from
  `A⁻¹ - B⁻¹ = A⁻¹ (B - A) B⁻¹` and
  `‖DG(ζ, z) - DG(0, z₀)‖ ≤ C (|z - z₀| + ‖ζ‖)`, where the term
  `η z - η z₀` is at most `‖η‖_{C¹} |z - z₀|` and `dξ(z)` is at most
  `‖ξ‖_{C¹}`. No bound on `dξ z₁ - dξ z₂` at two points enters, so no
  Hölder exponent of `dξ` is used.

**The section.** `Floer.ThickenedTrajectory.GluingParam.gluingSectionAt x g m ζ`,
for every class: the left sides of `cylinderOperatorOfTerms_eq_zero` and
`sphereOperatorOfTerms_eq_zero` at `v`, on the fixed glued domain, with
the moved flow lines, the vectors `e α + ė α`, and the perturbation
terms `ThickeningDatum.cylinderPerturbation` and
`ThickeningDatum.spherePerturbation` of `Gluing/ChartPoint.lean` at the
given marks `m`, in `Y^{k-1,p}_g`. For `(k - 1) p > 2`,
`gluingSection x g ζ = gluingSectionAt x g (gluingMark x g ζ) ζ`: there
are no incidence rows, since the marks meet the divisors by
construction, and a zero of `gluingSection` with small `ζ` is a
thickened trajectory (*The correction and its uniqueness*). When no
datum of `A` has extra marks, `gluingMark` has no values and the two
sections agree, for every class.

- *Perturbation terms in the marks.* The terms, as functions of the
  marks with values in `Y^{k-1,p}_g`, are `C²` with the first two
  derivatives bounded independently of `g` on the patches; they depend
  on `v` pointwise, smoothly, as terms of order zero. The regluing clause
  gives smoothness in the marks only for fixed `(σ, τ)`, so the chart
  points are reglued at fixed marks and then moved by
  `CurveChart.Remarking` (its `base` and `move`), which is smooth in the
  marks near each fibre; the point then enters through the holomorphic
  `φ α`, whose derivatives in the point are controlled by their values
  on a slightly larger set (Cauchy's estimates), uniformly in the
  parameters. Values in `W^{k-1,p}` of terms of order zero in `v` come
  from Tau Ceti's chain rule above the critical exponent
  (`Analysis/Sobolev/Local/ChainRule/`) on each window.
- *The derivative.* `gluingSectionDeriv x g`, the derivative of
  `gluingSection x g` at `0`: the linearized operator at `u_g` plus the
  velocity terms of the marks, the derivative of the perturbation terms
  in the marks after `D gluingMark 0`. At `g = 0`, `gluingMark 0 = a`
  and `D gluingMark 0` is `x.markCorrection`, so the velocity terms are
  those of `regCylinderTerm` and `regSphereTerm`, and `gluingSectionDeriv
  x 0` is `x.sobolevSuccL … p (k - 1)` read on `X^{k,p}_0`.
- `Floer.ThickenedTrajectory.surjective_gluingSectionDeriv_iff`: for
  `(k - 1) p > 2`, `gluingSectionDeriv x 0` is onto `Y^{k-1,p}_0` exactly
  when the class of `x` lies in the regular locus of `A'`, with its
  kernel the kernel of `sobolevL` read as sections. It is the square of
  *At `g = 0` and at a kept node* below, whose `D_h` is `sobolevSuccL`,
  with `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevSuccL`.
  No block elimination enters: the transversality of the face maps at
  the marks is used once, in the implicit function theorem that defines
  `gluingMark`.

**Without extra marks, with fixed marks, and at the classes below
`(k - 1) p > 2`.** `gluingSectionAt x g m` at fixed marks `m` is smooth in
`ζ` for every class with `k p > 2`, and the pregluing error and the
centred bound of the quadratic estimate are stated for it on the whole
range `k ≥ 1`, `2 ≤ p < ∞`, `k p > 2`; when no datum of `A` has extra
marks, so is the correction of `Gluing/Newton.lean`, and its zeros are
thickened trajectories. With marks, at `k = 1` and at `(2, 2)`,
`X^{k,p}_g` does not embed in `C¹`, and `Gluing/Section.lean` states
only two things there:

- `GluingParam.continuous_markEval`: the joint evaluation
  `(ξ, z) ↦ ξ z` is continuous on `X^{k,p}_g × P α k`, from Tau Ceti's
  `TauCeti.Wkp.evalL` and Morrey's bound in `z`;
- `GluingParam.tendsto_gluingHit`: along solutions `v_n → v` that also
  converge in `C¹` on `P α k` (as solutions do, by interior elliptic
  regularity on the patch, where the data are smooth), if `v` meets the
  divisor of `α` transversally at `z`, then for large `n` the map `v_n`
  meets it at exactly one point `z_n` near `z`, and `z_n → z`.

No more can hold there: flatten the normal map `z ↦ z` of a transverse
hit on a disc to `a(r) z`, with `a = 0` for `r ≤ ε` and `a` a smooth
step to `1` at a fixed `R` in the variable `log (r/ε) / log (R/ε)`. The
change tends to `0` in `W^{1,p}` for every finite `p` and in `H²` as
`ε → 0`, while for fixed `ε` the small constants `t` and `-t` move the
unique nearby hit to opposite points of the circle `r = ε`; so no
continuous choice of the hit exists on a ball, at these classes. The
mark is not even differentiable in `W^{1,r}` with a quadratic
remainder: the bump `ξ = h^{2 - 2/r} f ((z - a) / h)` has `W^{1,r}` norm
of order `h`, while `ξ (a + h) - ξ a` is of order `h^{2 - 2/r}`.

*The two-step correction at order one* (finite displacements of the
marks as unknowns, affine incidence rows, a Newton step with frozen
incidences and a finite contraction) is not the route, and nothing of it
is built. It is not needed for uniqueness: a nearby thickened
trajectory with small `ζ` has marks that are transverse hits near the
descended marks, so they are the values of `gluingMark` at its `ζ`, and
the uniqueness of the correction covers it. It is not needed as a
comparison either, since the classes below `(k - 1) p > 2` get no chart
with marks of their own: one chart proved in that range serves every
class (*The gluing map and its converse*). The history of #33738 keeps
its study.

Pardon's family `j_y` is kept for what it moves: the positions `y` of
the nodes and of the attachment points, special points of the domain
that never coincide. The library moves these points in fixed coordinates
rather than the complex structure on a fixed surface, and
`GluingParam.domainMotion` of the paragraph on the preglued map relates
the two: it carries `x.u` to the moved domain. Tau Ceti's
`Geometry/Manifold/Diffeomorph/PointMotion.lean` is not used on this
route: its families come from an existence statement that does not say
that they are translations near the moved points.

**The uniform right inverse** (`Gluing/RightInverse.lean`). It is
proved in the spaces of *The function spaces of the gluing in
`W^{k,p}`* below, for a class `(k, p)` with `1 ≤ k`, `2 ≤ p < ∞` and
`2 < k p`, by the route of [Pardon2016] §C.7: a right inverse `Q_0` at
`g = 0` with a prescribed range, carried to the glued domain by cutting
and patching, and corrected by a Neumann series. Write `X^{k,p}_g` for
the glued domain of that subsection together with the directions `ċ` of
the flow lines and `ė` of the vectors, the unknowns `ζ = (ξ, ċ, ė)` of
the based section, `Y^{k-1,p}_g` for its codomain, and `D_g` for the
linearized operator at `u_g` plus the velocity terms of the marks: the
derivative of the perturbation terms in the marks, at the transverse
hits of `u_g` near the descended marks, composed with
`-(∂_z G)⁻¹ ∂_ζ G` of the incidence function at `ζ = 0`. For
`(k - 1) p > 2` this is `gluingSectionDeriv x g` of
`Gluing/Section.lean`, and at `g = 0` it is `sobolevSuccL … p (k - 1)`
read on `X^{k,p}_0` at every class, since that composite is then
`markCorrection`. It is stated, with the marks, for every class above.
The velocity terms are of finite rank: `∂_ζ G` reads the values of `ξ`
at the hits, inside the fixed patches about the marks where the preglued
map is `x.u`. Once `k p > 2` point values are continuous on a window, so
these terms are bounded on `X^{k,p}_g` uniformly in `g`, which is all
the proof uses of them. Only the identification of `D_g` with the
derivative at `0` of the based section needs `(k - 1) p > 2`, since
`gluingMark` is defined only there; below that range `D_g` is given by
the same formula, as are the operators at `g = 0` and at the glued
trajectories of `Gluing/Map.lean`. The velocity terms are kept in every
class: regularity makes `sobolevSuccL` onto, and not the operator
without them, since removing a term of finite rank can destroy
surjectivity. So no right inverse is stated at fixed marks when a datum
of `A` has extra marks; without extra marks there are no velocity terms,
and `D_g` is the derivative at `0` of `gluingSectionAt`, at every class.

*The prescribed range* (Pardon's `L`). `Floer.ThickenedTrajectory.KernelEval x`,
a structure: finitely many points `z i` of `x.domain`, none of them a
special point; subspaces `V i` of the tangent spaces at `x.u (z i)`; and
a subspace `E''` of the directions of `A'`, such that the evaluation
`L_0 : K → W := (Π i, T_{x.u (z i)} M ⧸ V i) × (directions ⧸ E'')` is an
isomorphism, `K` the kernel of `D_0`. `Floer.ThickenedTrajectory.exists_kernelEval`:
such data exist when `D_0` is onto modulo the directions of `A'`. An
element of `K` is a continuous section, so one that vanishes at every
non-special point has `ξ = 0`; finitely many points then suffice
for injectivity, and `V i`, `E''` are chosen by linear algebra. Unlike
Pardon, who takes the points off the ends and uses unique continuation
for this, no unique continuation is needed: the points are fixed, and
for small gluing parameters the necks, the cut-offs below and the
pregluing all stay away from them. `Floer.ThickenedTrajectory.gluingKernelEval x ℓ g`
is `L_g`, the same evaluation on `X^{k,p}_g`, at the points
`glueIncl (v, domainMotion g hy v (z i))` and in the frames of their
pieces; its API here is `gluingKernelEval_zero` (it is `L_0` at
`g = 0`) and a bound on `‖L_g‖` independent of `g`. `Gluing/Newton.lean`,
which comes after this file, adds `gluingKernelEval_kernelPreglue`:
`L_g (kernelPreglue g κ) = L_0 κ` for `κ ∈ K`, since the pregluing of
kernel elements is `κ` carried by the motion near each `z i`; the
continuity and the converse below use it.

*The statement.* `Floer.ThickenedTrajectory.exists_rightInverse_gluingSectionDeriv`
keeps its name and takes the class `(k, p)`: for `x` in the regular
locus of `A'` (with `Subsingleton (Aut x)` and the unfolding `w`, as
`mk_mem_regLocus_iff_surjective_sobolevSuccL` has them) and data
`ℓ : x.KernelEval`, there is `C` such that, eventually along
`nearZero x ⊓ Filter.comap (fun g ↦ g.c) (𝓝 0)` and for all `hr`, `hy`,
`D_g` has a right inverse `Q_g` with `‖Q_g‖ ≤ C` and
`LinearMap.range Q_g = LinearMap.ker L_g`. Its steps:

1. *At `g = 0`.* `D_0`, which is `sobolevSuccL`, is onto
   `Y^{k-1,p}_0` at the class `(k, p)` by the square of *At `g = 0` and
   at a kept node* below and the comparison of *Floer trajectories*, as
   `surjective_gluingSectionDeriv_iff` has it for `(k - 1) p > 2`; it is
   injective on `ker L_0`, since `L_0` is injective
   on `K`; so its restriction to `ker L_0` is an isomorphism, and `Q_0`
   is the inverse, followed by the inclusion. It is fixed once.
2. *The approximate inverse* `T_g = glue ∘ Φ_g ∘ Q_0 ∘ Φ_g⁻¹ ∘ cut`,
   Pardon's diagram in §C.7, with `cut` and `glue` the identity on `ċ`
   and `ė`. `cut` restricts a one-form on the glued
   domain to the pieces of `x.domain`, with a fixed cut-off `χ (s - L/2)`
   across the middle of each smoothed neck of length `L`; `Φ_g` reads
   sections and one-forms of `x.domain` along the flattened map, through
   the motion `domainMotion` (in place of Pardon's identification of
   complex structures) and the frames of the spaces subsection; `glue`
   joins the two sides of each smoothed neck as Pardon's glueing of
   sections: each side is kept up to `L/3` from its own core, the anchor
   (the value at the node, counted once; `0` at a break) is kept across
   the middle, and each side minus the anchor is cut off on the window
   `[2L/3 - 1, 2L/3]` measured from its own core. Kept breaks and kept
   nodes are not cut. The cut-offs stay away from the points `z i`, and
   `L_g` reads them at their moved places, so `L_g ∘ glue ∘ Φ_g = L_0`
   and `L_g ∘ T_g = 0`: `range T_g ≤ ker L_g`.
3. *Three estimates, each uniform in `g`*, in the norms of the spaces
   subsection and by its window property of the weights and its frames
   with bounded derivatives: (a) the motion: `D_0` read through the
   motion differs from `D_0` only on the fixed annuli where the motion
   moves points, by `O(max_f |a'_f - a_f|)`; (b) the flattening: the
   operators along `x.u` and along the preglued map differ where the
   pregluing changes the map, at a distance `S` from the cores that
   grows with the neck, where `x.u` is within `O(e^{-S})` of its value
   at the node or of the orbit, with all derivatives (the smoothness of
   `x.u` at the nodes, and `exists_loopChart_cylinderMap_bounded_atTop`
   and `_atBot` at the ends); on the compact pieces by the terms of the
   moved flow lines, which tend to `0` with `c`
   (`SimplexFlowLine.tendstoUniformlyOn_moveOffGlue_sub`); on the
   patches by the velocity terms of the marks, which tend in operator
   norm to those at `g = 0`, since the hits of `u_g` tend to the marks
   of `x` and the flow lines converge in `C¹` there; and on a
   sphere absorbed into a cylinder by the Hamiltonian term, of order
   `e^{-min (s, L - s)}`, which is not small near the ends of the neck.
   Both `cut` and `glue` give the strip of fixed width `S₀` at each end
   of the neck to the side whose operator already has that term, so it
   enters only at distance at least `L/3` from the other core, where it
   is `O(e^{-L/3})`: this is the cut of a fixed distance from both ends
   that the spaces subsection leaves to the right inverse; (c) the
   patching: `D_g ∘ glue - glue ∘ D` is the derivative of the cut-off
   times `ξ` minus the anchor on the two windows at `2L/3`, where the
   weight of the glued neck is smaller than that of the end by a factor
   `e^{-δ L/3}` (`e^{-δ_b L/3}` at a bubble neck), so it is
   `O(e^{-min (δ, δ_b) L/3})` in `Y^{k-1,p}_g`. On a run of several
   glued cylinders the weight is `glueWeight`, a `smoothedMaxChain`, and
   its window property is used in that form, link by link. Then
   Pardon's lemma on a chain of squares, a general lemma on
   `ContinuousLinearMap` in `Analysis/Normed/Operator/` (Tau Ceti's
   `Analysis/Normed/Operator/` is searched first), gives
   `‖D_g ∘ T_g - 1‖ → 0`.
4. *The correction.* `Q_g = T_g ∘ (D_g ∘ T_g)⁻¹`, the inverse by the
   Neumann series, as in Tau Ceti's
   `ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_lt`
   (`Analysis/Normed/Operator/Surjective.lean`). Its statement does not
   say that `Q` has the form `T ∘ U`, which the range needs, so the
   library adds the form with `LinearMap.range Q = LinearMap.range T`
   next to it, by the same proof, credited by name. Then
   `range Q_g ≤ ker L_g`.
5. *The range is `ker L_g`.* `Floer.ThickenedTrajectory.index_gluingSectionDeriv_eq`:
   for small `g`, `D_g` is Fredholm with the index of `D_0`, as in
   Pardon's count in §C.10. It is read at order one through the squares
   of *Comparisons across classes* (`IsFredholm.index_eq_of_regularity`);
   at a fixed `g` the glued weight is bounded on each neck, so the
   weight changes neither the kernel nor the index there. At order one
   the index is then summed over the pieces of the glued domain as
   `index_sobolevL` sums it over those of `x.domain`
   (`IsAdmissibleWeight.index_sobolevL_eq_sum`, `Regular/Sobolev/Fredholm.lean`):
   a glued cylinder has the Conley–Zehnder difference of its two ends,
   by Tau Ceti's `Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`,
   which asks only for a continuous path of loops with nondegenerate
   limits, and the two cylinders it replaces have the differences that
   add up to it; a plumbed sphere has the index of Riemann–Roch for the
   sum of the two classes, by Tau Ceti's
   `IsRealCauchyRiemannOperator.index_sobolevL_eq_finrank_mul_eulerChar_add_two_mul`,
   which holds for every real Cauchy–Riemann operator, and one node
   condition of rank `dim M` less. The lemmas of `Gluing/Linear/` that
   apply these are stated at a thickened trajectory; the preglued map is
   not one, so this file applies Tau Ceti's theorems to the pieces of
   `D_g` directly. Since
   `D_g` is onto, `finrank (ker D_g) = finrank K = finrank W` (the
   velocity terms of the marks are of finite rank, so they do not
   change the index); `ker L_g`
   has codimension `finrank W`, since `L_g ∘ glue ∘ Φ_g = L_0` is onto
   `W`; and `range Q_g`, a complement of
   `ker D_g`, lies in it, so the two are equal.

No rate is shrunk on this route. The patching error of step 3 tends to
`0` for every fixed `δ > 0` and `δ_b > 0`, so the weights are those of
the spaces subsection, the same for all classes, and the
weight-independent inverses of the pieces that the order-one route
needed do not arise. Tau Ceti's stabilized glued inverses are not used:
`TauCeti.CylinderSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_ae_norm_sub_le`
(`Analysis/Sobolev/Cylinder/Glued/Family.lean`) is a statement on
`W1p`, of order one only; it asks for two pieces on the whole strip
whose unweighted fields tend to one limit across the neck, for
stabilizers `ι₁`, `ι₂` supported on either side of `±T`, and for right
inverses of each stabilized piece separately. The kernel of `D_0` is
not spread over the pieces in that way (the points `z i` and the
directions `ė` are shared by the whole trajectory), and at a bubble
neck there is no strip on either side. Pardon's diagram cuts only at
the necks and keeps the one inverse `Q_0` of the whole trajectory.

*At the classes to test.* The proof is the same at every class with
`k p > 2`, the marks included; only reading `D_g` as the derivative of
the based section needs `(k - 1) p > 2`. At `(2, 2)` and at `k = 1`,
`p = 2 + ε`, the statement holds, with constants that depend on
`(k, p)` (at `k = 1` the rate `1 - 2/p` of the spaces subsection
degenerates as `p → 2`, but is positive for each `p`); at `(2, 3)` and
`(3, 2)` `D_g` is moreover that derivative. At `p = 2` nothing passes to
another exponent: step 3 is a sum over windows in `ℓ^2`, and the only
change of exponent, in step 5, is at a fixed `g`.

**The quadratic estimate** (`Gluing/Quadratic.lean`), in the centred
form. `Floer.ThickenedTrajectory.exists_norm_fderiv_gluingSection_sub_le`:
for `(k - 1) p > 2` there are `ρ > 0` and `L`, and eventually along
`nearZero x ⊓ Filter.comap (fun g ↦ g.c) (𝓝 0)`, at every `ζ` of the
closed ball of radius `ρ`, `gluingSection x g` has a derivative `DF_g ζ`
within the ball with `‖DF_g ζ - DF_g 0‖ ≤ L ‖ζ‖`, in the norms of
`X^{k,p}_g` and `Y^{k-1,p}_g`. This is the pair of hypotheses `hf`,
`hf'` of Tau Ceti's `Analysis/Calculus/QuadraticCorrection.lean`, and
`TauCeti.norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le` turns it
into the two-point bound
`‖N ζ₁ - N ζ₂‖ ≤ (L / 2) (‖ζ₁‖ + ‖ζ₂‖) ‖ζ₁ - ζ₂‖` for
`N ζ = F_g ζ - F_g 0 - DF_g 0 ζ`, with the same `L`: the `L / 2` of
Tau Ceti's theorems is the constant of the centred bound, halved by the
integration along the segment, so nothing is lost. No two-point bound on
`dξ` is needed, and the file proves no remainder estimate of its own.
`exists_norm_fderiv_gluingSectionAt_sub_le` is the same at fixed marks,
for every class with `k p > 2`.

The difference `DF_g ζ - DF_g 0` has two parts.

- *The equation at fixed marks.* On the cylinders, in the frames, at
  `k = 1` it is Tau Ceti's
  `TauCeti.SymplecticForm.exists_pos_forall_norm_floerRemainder_sub_le`
  (`Floer/QuadraticEstimate.lean`) for the data read in the charts, with
  the bound on `∂ₜ u_g` uniform in `g` that
  `TauCeti.SymplecticForm.exists_forall_norm_fderiv_preglue_apply_le`
  gives on the necks; on the spheres the same theorem with `Ks = Kt = 0`.
  At `k ≥ 2` the terms are products and compositions of smooth
  functions with `ξ` and `∇ξ`, bounded on each window in `W^{k-1,p}` by
  Tau Ceti's multiplication and chain rule above the critical exponent
  (`Analysis/Sobolev/Local/Multiplication/`,
  `TauCeti.MemWkpLoc.bilin_of_memWkpLoc_succ`,
  `Analysis/Sobolev/Local/ChainRule/`), with the derivatives of `u_g`
  and of the frames bounded uniformly in `g` as *Frames* says, and summed
  in `ℓ^p` against the weight, which varies by a bounded factor on a
  window. On a run of several glued cylinders the glued weight is a
  `smoothedMaxChain`; in the window of the neck of one break, once the
  other necks are far, it is the smoothed minimum of two translates
  (`smoothedMaxChain_eventuallyEq_smoothedMax_of_lt`), so the bounds on
  its higher derivatives proved for two cylinders hold on every neck of
  the run, independently of the neck lengths.
- *The marks.* The velocity terms at `ζ` are `T'(m(ζ), v) ∘ D m(ζ)`,
  for `m = gluingMark` and `T` the perturbation terms; their difference
  from those at `0` is at most
  `‖T'(m(ζ), v) - T'(m(0), u_g)‖ ‖D m(ζ)‖ + ‖T'(m(0), u_g)‖ ‖D m(ζ) - D m(0)‖`,
  at most a constant times `‖ζ‖` by the bounds on the second derivatives
  of the terms and the centred bounds of the marks. The change of the
  terms with `v` at moving marks is of order zero in `ξ` and is bounded
  the same way.

The core errors of the changed flow lines and of the perturbation terms
read through the glued chart points are in `F_g 0`, not in
`DF_g ζ - DF_g 0`; they are in the pregluing error above.

**The correction and its uniqueness** (`Gluing/Newton.lean`). For `κ` in
the kernel `K` of the derivative at `g = 0`, let `κ_g` be its pregluing
(`Floer.ThickenedTrajectory.kernelPreglue`), cut off on the necks as
Pardon's $\kappa_\alpha$. It uses from `Gluing/RightInverse.lean` that
`LinearMap.range Q_g = LinearMap.ker L_g`, and it states
`gluingKernelEval_kernelPreglue`, `L_g κ_g = L_0 κ`. The theorem, Pardon's Newton–Picard proposition (§C.9) in weighted
`W^{k,p}`:

`Floer.ThickenedTrajectory.existsUnique_gluingCorrection`: for
`(k - 1) p > 2` there are `c > 0` and a neighbourhood `𝒱` of `0` in `K`
such that, eventually along `nearZero x ⊓ Filter.comap (fun g ↦ g.c) (𝓝 0)`,
for every `κ ∈ 𝒱` there is exactly one `ζ` with `‖ζ‖ ≤ c`,
`gluingSection x g ζ = 0` and `L_g ζ = L_0 κ`; equivalently, one
`ζ ∈ κ_g + LinearMap.range Q_g`. The marks of the solution are
`gluingMark x g ζ`, so this is Pardon's statement with the marks, not a
statement at frozen incidences.

It is one application of Tau Ceti's correction theorem for maps, with
`f = gluingSection x g`, `f' = DF_g` and the centred bound of
`Gluing/Quadratic.lean`:

- *Existence.* `TauCeti.exists_norm_sub_le_apply_eq_zero_and_sub_apply_eq`
  (`Analysis/Calculus/QuadraticCorrection.lean`) asks its `k` to lie in
  the kernel of `f' 0`; it is applied to `κ_g - Q_g (D_g κ_g)`, which does
  since `D_g Q_g = 1`, and of norm at most `(1 + ‖Q_g‖ ‖D_g‖) ‖κ_g‖`. Its
  condition `2 C ‖f 0‖ + C L κ² ≤ ρ` holds for `κ` small and then `g` near
  `0`, since `‖gluingSection x g 0‖` is the pregluing error, which tends
  to `0` in `Y^{k-1,p}_g` (`tendsto_norm_pregluingError` at the class
  `(k, p)`). The zero `ζ` it gives has kernel component
  `ζ - Q_g (D_g ζ) = κ_g - Q_g (D_g κ_g)`, so `ζ - κ_g ∈ range Q_g` and
  `L_g ζ = L_g κ_g = L_0 κ`.
- *Uniqueness.*
  `TauCeti.one_sub_mul_norm_sub_le_norm_sub_sub_of_apply_eq_zero`: two
  zeros of norm at most `c`, with `C L c < 1`, whose kernel components
  agree are equal. A zero `ζ` with `L_g ζ = L_0 κ` has kernel component
  in `ker D_g` with image `L_0 κ` under `L_g`, since `L_g ∘ Q_g = 0`; and `L_g`
  is injective on `ker D_g`, since `ker D_g ∩ ker L_g = ker D_g ∩
  range Q_g = 0`. So the kernel component is `κ_g - Q_g (D_g κ_g)`.
  `TauCeti.eq_of_apply_eq_zero_of_norm_hasFDerivWithin_sub_le` is the
  same inside `range Q_g`.
- *Dependence on `κ`* at fixed `g`: Lipschitz, by the same
  `one_sub_mul_norm_sub_le_norm_sub_sub_of_apply_eq_zero`, which bounds
  `(1 - C L c) ‖ζ - ζ'‖` by the distance of the kernel components. The continuity in `(g, κ)` needs the spaces of
  nearby `g` identified, and is in `Gluing/Map.lean`, with Tau Ceti's
  `TauCeti.continuousAt_of_eventually_add_add_eq_zero` and
  `TauCeti.exists_continuousOn_forall_add_add_add_eq_zero`.

`existsUnique_gluingCorrectionAt` is the same for `gluingSectionAt`,
for every class with `k p > 2`, when no datum of `A` has extra marks:
then `D_g` is its derivative at `0`, its zeros are those of
`gluingSection`, and `glue` below is defined on the whole range. With
extra marks held fixed there is no right inverse (*The uniform right
inverse*), so no correction is stated. The library's
`existsUnique_mem_closedBall_eq_zero_of_hasFDerivWithinAt` is not used:
it asks the derivative to be bounded below, and `D_g` has the kernel
`K`. Tau Ceti's
`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`
is the case of two cylinders in a vector space; it is not applied, since
it is stated for one cylinder of maps into `V` with an unweighted
operator. Nor is the chart API of
`Analysis/Normed/Operator/QuadraticCorrection/Chart/` (`chartSolutions`):
it adds a finite obstruction equation, which is absent here since `D_g`
is onto, and its equations live on one space for all parameters, while
here the space changes with `g`.

`Floer.ThickenedTrajectory.glue x g κ : Floer.ThickenedTrajectory σ p q β h 𝔰 A`
is `exp_{u_g} ζ` with the flow lines moved by `ċ`, the vectors `e α`
moved by `ė`, the extra marks at `gluingMark x g ζ` and the chart points
of `Gluing/ChartPoint.lean` there. The equations hold by
`gluingSection x g ζ = 0`, and the map is smooth by elliptic regularity
(Tau Ceti's `Floer/Sobolev/Regularity.lean` read in the charts). The
fields on the divisors come from the closeness of `v` to `u_g`: in `C¹`
on the patches, from the embedding of `X^{k,p}_g` in `C¹(P α k)` above,
`‖v - x.u‖_{C¹(P α k)} ≤ C c`, which gives the transversality of
`isTransverse_cylinder` and `isTransverse_sphere` at the hits, as an open
condition at the transverse hits of `x`; in `C⁰` everywhere, since
`k p > 2`. The field `mem_divisor_iff` asks that `v` meets the divisor
only at the marks. On the patches, this is the uniqueness of
`gluingMark`; off them, it needs `u_g`, read through the face map, to
stay at a distance from the divisor bounded below independently of `g`.
On the cores that is `mem_divisor_iff` and
`disjoint_closure_essBoundary` of `x` with compactness; on the necks and
ends `u_g` is close to the values of `x` at the nodes and to the orbits,
and the file checks that the closure of the image of the segment of `x`,
orbits and node values included, meets the divisor only at the marks.
If the data of the thickening do not give that, the condition is
proposed in an issue as a change of the design before `glue` is stated. The same closeness gives
`disjoint_closure_essBoundary` for `v`.

**The gluing map and its converse.** They follow [Pardon2016] §C.10 and
§C.11, in the classes with the marks, `p ≥ 2` and `(k - 1) p > 2`, with
`Q_g` and `L_g` of the uniform right inverse and the correction of
`Gluing/Newton.lean`. `Gluing/Map.lean` states three things:

- `Floer.ThickenedTrajectory.mk_glue_mem_regLocus`: for small `(g, κ)`
  the class of `x.glue g κ` lies in `regLocus` of `A'`. The linearized
  operator at the smooth solution `exp_{u_g} ζ`, with the velocity terms
  of its own marks, is within `C ‖ζ‖` of `D_g` in operator norm (the
  centred bound of the quadratic estimate), so `Q_g` is an approximate
  right inverse there, and that operator is onto at the class `(k, p)`.
  It is onto modulo the directions of `A'` alone, since the range of
  `Q_g`, `ker L_g`, has its directions `ė` in `E''`, inside those of
  `A'`. By `mk_mem_regLocus_iff_surjective_sobolevSuccL` and the comparison
  of regularity of *Floer trajectories*, that is membership of
  `regLocus`, whatever the class;
- `Floer.ThickenedTrajectory.nonempty_iso_glue_zero`: `x.glue 0 0` is
  isomorphic to `x`;
- `Floer.ThickenedTrajectory.continuousOn_mk_glue`: on the
  neighbourhood of `existsUnique_gluingCorrection`, `(g, κ) ↦ ⟦x.glue g κ⟧`
  is continuous into `thickenedModuli` with its Gromov topology
  (`Thickening/GromovTopology.lean`), also where `g` smooths a node or a
  break that its limit keeps. Pardon's proof, with nets, rests on
  `range Q_g = ker L_g`. For `(g', κ') → (g, κ)`: the Newton iterates
  depend continuously on `κ` at fixed `g`, uniformly, since `Q_g` is
  bounded and the section is Lipschitz on the ball, so `κ'` may be
  replaced by `κ`; the correction `ξ ∈ ker L_g` at `g` is carried to
  `g'` by `ξ_{g'}`, read through fixed reparametrizations of the necks
  that match their parts near the cores and are smooth with bounded
  derivatives, and through the motion; `ξ_{g'}` lies in `ker L_{g'}`,
  since the points `z i` are untouched, so in `range Q_{g'}`; and the
  section at `g'` of `kernelPreglue g' κ + ξ_{g'}` tends to `0` in
  `Y^{k-1,p}_{g'}`: off the necks it differs from the section at `g`
  only through the moved points and flow lines, and on a neck that `g`
  keeps and `g'` smooths it is supported on the windows of the
  cut-offs, where it tends to `0` as the neck grows, by the decay of
  `x.u` and of `ξ` towards the node or the orbit. The uniqueness of the
  correction then gives `‖ζ(g', κ) - (kernelPreglue g' κ + ξ_{g'})‖ → 0`
  in `X^{k,p}_{g'}`, hence in `C¹` on windows since `(k - 1) p > 2`; so
  the maps converge uniformly, and the marks, each the transverse
  intersection of the map with the divisor of its datum near its place,
  converge with them, one datum at a time, coinciding marks of
  different data included. This is what the Gromov topology asks.

`Gluing/Surjectivity.lean`: `Floer.ThickenedTrajectory.eventually_exists_glue_iso`,
as Pardon's §C.11: every class near `⟦x⟧` in `thickenedModuli` is the
class of some `x.glue g κ` with `(g, κ)` in a given neighbourhood of
`0`. A nearby trajectory `y` has, up to isomorphism, the glued domain
of `x` at some small `g`: the domains near `x.domain` are its
smoothings in the plumbing coordinates, which the regluing clause of
*The chart points of the glued segments* gives on the segments; on the
cores it converges to `x.u` in `C^∞` (a gradient bound for the graph,
which solves an honest equation, then the window estimates); on the
necks and ends it decays exponentially with all derivatives: at the
breaks by the neck estimate of `Floer.IsLoopChartAtTop` and Tau Ceti's
`Floer/Pregluing/APriori.lean` and `Floer/Pregluing/Surjectivity.lean`
(`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`,
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue`),
at the bubble necks by Tau Ceti's `JHolomorphic/Energy/Neck.lean`,
and for higher derivatives by the window estimates of order `k`, all
read in the charts. So `y = exp_{u_g} ξ` with `ξ` small in
`X^{k,p}_g`, provided the decay rates exceed the weights. At a bubble
neck Tau Ceti's rate is fixed by the taming constant and the bound on
`J` (`κ = 2c / (1 + M)²` there), and may be less than Pardon's rate
close to `1`; the spaces ask only `δ_b ∈ (0, 1)`, so `δ_b` is chosen
below it. That file treats the homogeneous equation: on the neck of a
sphere absorbed into a cylinder the Hamiltonian term is left, of order
`e^{-min (s, L - s)}`, and enters the decay estimate as a small
inhomogeneous term. At a break Tau Ceti's
statement gives its rate after the sequence; the converse needs a
rate that depends on the orbits only, above `δ`, which the building
issue takes from the estimate that the statement cites
(`exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`),
or states in that form. Since `(k - 1) p > 2`, `ξ` is small in `C¹`, so
the marks of `y` are those that the correction `ξ` determines, one for
each mark of each datum, coinciding marks included. Then `κ` with
`L_0 κ = L_g ξ` is small, `ξ - kernelPreglue g κ` lies in
`ker L_g = range Q_g`, and the uniqueness of
`existsUnique_gluingCorrection` gives `ξ = ζ(g, κ)`, so `y` is
isomorphic to `x.glue g κ`.

*One chart for every class.* These statements, and those that
`LocalModel.lean` uses, are about `thickenedModuli`, `regLocus` and the
Gromov topology, and name no class: the class is a parameter of the
proofs only, and `regLocus` is the same for every class. So
`LocalModel.lean` fixes one class in the range, `(2, 3)` or `(3, 2)`,
and its chart serves the atlas at every class. Two classes in the range
give the same glued trajectories where their balls overlap (the points
`z i` and the kernel `K` do not depend on the class, so `ker L_g` of the
smaller space lies in that of the larger, and the correction is unique
in the larger), but nothing needs that, and it is not stated. At
`k = 1` and at `(2, 2)` with the marks, where `ξ` has no `C¹` control,
no gluing map is stated; what is stated there is in the paragraphs on
the based section.

Injectivity is not stated here: `K` contains the translations of the
cylinders and the reparametrizations of the unstable spheres, which give
isomorphic trajectories, and `LocalModel.lean` restricts `κ` to a slice
(Pardon's points `p_i`, `p'_i` with the submanifolds `D`, `H`) and proves
the map injective there, with the local model
$[0,\infty)^G\times\mathbb R^N$, as Pardon's injectivity in §C.10 with
`range Q_g ∩ kernelPreglue g K = 0`. What `LocalModel.lean` uses from
issue 7 is exactly: `GluingParam`, `glue`, `existsUnique_gluingCorrection`,
the three statements of `Gluing/Map.lean` and
`eventually_exists_glue_iso`.

*What is left for later.* Smoothness of the gluing map for fixed neck
parameters, in the positions `y`, the marks and `κ`: the maps of the
right inverse depend on `y` only through the motion, which is smooth on
the open set of small `y` (`ContDiffOn.parametric_invFunOn`), and the
cut-offs depend on the neck parameters only, so for fixed `(a, τ, c)`
nothing in `T_g` depends on `y` except through smooth maps. That
leaves room for a later statement of smoothness in `y`, the marks and
`κ`, proved on top of these and without changing them. The
transitions between strata: every statement above is made at each base
point `x` with its own data `ℓ`, and nothing chooses data globally, so
the comparison of the charts at `x` and at a point of its image is left
to `LocalModel.lean` and the atlas. Universal curves and evaluation
maps: `glue` returns a `Floer.ThickenedTrajectory`, so each evaluation
map is composed with it, and its continuity follows from
`continuousOn_mk_glue` where the evaluation is continuous on
`thickenedModuli`.

The files of issue 7 and its building issues, in order, are in *The
files and building issues of the gluing in `W^{k,p}`* below, after the
function spaces that they use.

#### The function spaces of the gluing in `W^{k,p}`

This subsection fixes the spaces in which the gluing is carried out on
the source's route ([Pardon2016], Appendix C), as the owner decided after
#33730 (#34095): weighted `W^{k,p}` on the glued domain, for every class
`k ≥ 1`, `2 ≤ p < ∞`, `k p > 2`. Which classes the based section, the
quadratic estimate and the Newton step use, and what they state, is in
*Pregluing and the Newton iteration of `Gluing/`* above (#34100), with
the right inverse and the gluing map (#34101). Here are only the spaces, their weights
and frames, and how the spaces of two classes, or the glued space at
`g = 0` and the spaces of *Floer trajectories*, are compared. Constants may depend on
`(k, p)`, on `x` and on the choices below, never on the gluing parameters
`g`. A window is a unit square `[c, c + 1] × S¹` of a cylinder, of a neck
or of an end, and `2W` is the window of twice the length with the same
centre. *The norms of the glued domain* above is the case `k = 1`,
`p = r`, with the rate `δ_b = 1 - 2/r`.

**What `k p > 2` gives on a window.** `W^{k,p}(W) ⊂ C⁰(W)` (Tau Ceti's
`Analysis/Sobolev/Local/SobolevEmbedding.lean`), so values at nodes and
circle means are continuous; `W^{k,p}(W)` is an algebra, and multiplies
`W^{k-1,p}(W)` into itself (`Analysis/Sobolev/Local/Multiplication/`,
`TauCeti.MemWkpLoc.bilin_of_memWkpLoc_succ`); a smooth function with
`k` bounded derivatives multiplies both (under `TauCeti.BddDerivOn ℝ k`,
`Analysis/Sobolev/Wkp/BoundedMultiplication.lean`). `C¹` control of sections, which the
marks as functions of the correction need, holds only when
`(k - 1) p > 2`; the spaces do not need it.

**Pieces and norms.** The glued domain is cut as in *The norms of the
glued domain*: cores of cylinders and of spheres, break necks and main
ends, bubble necks (`τ ≠ 0`) and pairs of ends at kept nodes (`τ = 0`).
In the coordinate `(s, t)` of a neck or an end, and in the frame of the
piece, write `∇` for the flat derivative in `(s, t)`, `w` for the weight
of the piece and `m` for its anchor: the mean of `ξ` over the middle
circle of a bubble neck (Tau Ceti's `TauCeti.StripSobolev.sliceAverage`
at `s = L/2`; the library's `neckMean`), the value of `ξ` at a kept node,
counted once for its two ends, and `0` on break necks and main ends.

- A section is measured on a neck or an end by
  `|m| + Σ_{j ≤ k} ‖w ∇^j (ξ - m)‖_{L^p(ds dt)}`, with the weight outside
  the derivatives, and a one-form `η` by
  `Σ_{j ≤ k - 1} ‖w ∇^j η(∂_s)‖_{L^p(ds dt)}`. For `k = 1` these are the
  library's `weightedJetENorm` and `weightedFormENorm`
  (`Analysis/Sobolev/Cylinder/AnchoredNorm.lean`).
- On a core, in the coordinate of its component, the flat `W^{k,p}` norm
  of a section and `W^{k-1,p}` norm of a one-form: on cylinder cores
  through `SymplecticGeometry.CylinderSobolev.Wkp F p k` of
  `Analysis/Sobolev/Cylinder/Wkp/Basic.lean` (*Floer trajectories*,
  *The comparison at every order*) and Tau Ceti's `eLpNormWkp`; on
  sphere cores through `SobolevSection (𝒜 a) volume p k` in the charts
  of a `TauCeti.FiniteBundleAtlas`.
- The norm of the glued domain is the sum over the pieces, taken of
  representatives, as at order one; two families of representatives of
  one section give the same sum, since on each piece their values agree
  almost everywhere, and so do their weak derivatives of every order.

*Weight outside or conjugation.* The operators are written conjugated by
the weight, as `CylinderFrame.weightedCoeff` writes them on the cylinders
at order one (the weight enters as the term `κ' • ContinuousLinearMap.fst`),
so on a neck or an end they act on `w (ξ - m)`. If `|∂_s^j w| ≤ C_j w` for `j ≤ k`, with `C_j` independent
of the length of the neck, Leibniz's rule makes
`Σ_{j ≤ k} ‖w ∇^j f‖_p` and `‖w f‖_{W^{k,p}}` equivalent with constants
independent of `g`. This is the only property of the weights that order
`k` adds to order one; the weights below have it.

**Weights and rates.**

- *Break necks and main ends: rate `δ`.* The weight is `e^κ` on the
  ends, with `κ` admissible (`IsAdmissibleWeight Φ κ δ`,
  `Regular/Sobolev/Weighted/Basic.lean`), and on a neck the glued weight
  `glueWeight κ ε` of `Gluing/Norm.lean`, the `smoothedMin` of the two
  translates (`glueWeight_eq_smoothedMin`,
  `Analysis/SpecialFunctions/SmoothedMax/Translates.lean`), normalized so
  that near each end of the neck it equals the translate with no constant
  offset (`glueWeight_eventuallyEq_comp_add_glueShift`). `IsAdmissibleWeight`
  fixes `κ' = ∓δ` only off a compact set and gives no bound `|κ'| ≤ δ`; the
  gluing takes the weight `fun s ↦ δ * smoothedAbs 1 s` of the proof of
  `exists_isAdmissibleWeight`, whose derivative `δ * smoothedSign 1 s`
  has absolute value at most `δ` (`abs_smoothedSign_le_one`), which is the
  hypothesis of `abs_deriv_glueWeight_le`. A smaller rate `δ' < δ` is a new
  weight of this form, not `κ` itself. The derivatives of order `≥ 1` of
  `glueWeight κ ε` are bounded independently of the neck length, since
  those of `smoothedMin ε` in its two arguments are: it is
  `(a + b - smoothedAbs ε (b - a)) / 2` (`smoothedMin_def`, `smoothedMax`),
  and the derivatives of order `≥ 2` of `smoothedAbs ε` vanish off
  `[-ε, ε]`; and the derivatives of order `≥ 2` of `κ` vanish off a
  compact set. So `w = e^{glueWeight κ ε}` has the property above.
- *Bubble necks and kept nodes: rate `δ_b ∈ (0, 1)`.* On an end at a kept
  node the weight is `e^{δ_b s}`. On a bubble neck of length `L` the
  weight `neckWeight δ_b L s = e^{δ_b min (s, L - s)}` has a kink at
  `L/2`, so at order `k ≥ 2` it is replaced by
  `w̃ = e^{δ_b smoothedMin 1 s (L - s)}`. By `smoothedMin_le_min` and
  `min_sub_le_smoothedMin`, `e^{-δ_b/2} ≤ w̃ / neckWeight δ_b L ≤ 1`,
  so the norms change by a factor independent of `L`; `w̃` equals
  `e^{δ_b s}` for `s ≤ (L - 1)/2` (`smoothedMin_eq_min`), so it matches the
  weight of the end at a kept node on the overlaps with the cores; and
  `|∂_s^j w̃| ≤ C_j w̃` with `C_j` independent of `L`, by the same
  formula for `smoothedMin`. At `k = 1` either
  weight may be used.
- *One choice for every class.* The admissible `κ`, the rate `δ` and
  the rate `δ_b` are chosen once, before `(k, p)`: admissibility does
  not mention the class, and `δ_b` only has to lie below the rate `1` of
  the first angular mode `z` in the coordinate `z = ρ₀ e^{-s - 2π i t}`
  of `DiscEnd.lean`. The inclusions across classes below then keep the
  weights as they are, which is what makes them bounded: a space of
  higher class and equal or larger rate lies in one of lower class.
  The single exception is `k = 1`, where the comparison at a kept node
  needs `δ_b ≤ 1 - 2/p` (see below); so the classes `(1, p)` with
  `p < 2/(1 - δ_b)` take the rate `1 - 2/p` instead, and the statements at
  `k = 1` carry that rate as the order-one ones do now.
- *Where the weighted smallness holds.* The term of order zero that the
  map and the Hamiltonian leave on a bubble neck is `O(e^{-min (s, L - s)})`
  with all its derivatives, which is not small near the two ends of the
  neck. A fixed `S₀`, chosen from `x`, is cut from both ends: on
  `[S₀, L - S₀]` the term is at most `C e^{-S₀}`, and the strips `[0, S₀]`
  and `[L - S₀, L]` lie in the fixed annuli where neck and core overlap.
  Moving those strips from the neck to the cores changes the norms by
  factors bounded by `e^{δ_b S₀}` and independent of `g`, so the choice of
  `S₀` belongs to the right inverse and not to the spaces.

**Frames.**

- *Cylinder cores, break necks and main ends.* `x.CylinderFrame i F`,
  with, at order `k`, the condition
  `(Φ i).frameCoeff ∈ TauCeti.smoothBoundedDerivatives ℝ (ℝ × ℝ) _` of
  `Regular/Sobolev/HigherOrder/Frame.lean` (*Floer trajectories*), and
  its existence theorem
  `x.exists_cylinderFrame_frameCoeff_mem_smoothBoundedDerivatives`.
  `CylinderFrame` asks only for `C¹` convergence at the ends, and the
  rotation `exp (i θ(s))`, `θ = e^{-3s} sin (e^{2s})`, shows that this
  bounds no second derivative; the condition supplies the bounds of every
  order. It is a hypothesis beside the frame, not a new structure, so every
  existing use of `CylinderFrame`, at order one, stays as it is. On a
  break neck the frame is the one of *The based section*: the unitary
  loop frame of the chart, composed with `d κ_t`, the same on both
  sides. It is smooth along `u_g`, with derivatives bounded by those of
  `u_g` in the chart, and these are bounded uniformly in `g` by the
  bounds of every order on the ends of `x`
  (`exists_loopChart_cylinderMap_bounded_atTop` and `_atBot`,
  `Regular/Sobolev/HigherOrder/EndBound.lean`) and the bounded
  derivatives of the cut-off. Tau Ceti's `TauCeti.gluedCoeff` jumps at the
  middle of the neck; it serves as the model of the order-one inverse,
  whereas the window estimates of order `k` use the smooth coefficient
  of `D_g` in this frame.
- *Sphere cores.* The charts of a `TauCeti.FiniteBundleAtlas`, as in
  `sobolevDomain`. The cores are fixed compact sets, so the transition
  maps have derivatives of every order bounded independently of `g`.
- *Bubble necks and kept nodes.* One frame for both sides: a smooth
  trivialization of `TM` near `x.u` at the node (a `ContinuousLinearEquiv`
  field from a chart), composed with the map, as in
  `Gluing/SphereNodeFrame.lean`. The map is smooth at the node, so in the
  cylindrical coordinate its derivatives of order `j ≥ 1` are
  `O(e^{-min (s, L - s)})`, and the coefficients of the operator in this
  frame have bounded derivatives of every order, uniformly in `L`. No
  decay theorem is needed here, as it is at the ends of cylinders.

**Overlaps, traces, cut-offs.** Cores and necks overlap on fixed
annuli, where the plumbing maps are holomorphic with derivatives of
every order bounded independently of `g`, so the two readings of a
section or a one-form have equivalent `W^{k,p}` and `W^{k-1,p}` norms
there. Node conditions and anchors are values, continuous since
`k p > 2`. A cut-off with bounded derivatives multiplies every norm
above boundedly, with constants independent of `g`.

**Comparisons across classes.** Write `X^{k,p}_g` and `Y^{k-1,p}_g` for
the glued domain and codomain in the norms above, and `D_g` for the
operator.

- *Inclusions.* For `k' ≤ k`, `p ≤ p'` and `1/p - (k - k')/2 ≤ 1/p'`,
  the identity on sections is a bounded injection
  `X^{k,p}_g → X^{k',p'}_g`, with a bound independent of `g`: on each
  window by the Sobolev embedding, summed by `ℓ^p ⊂ ℓ^{p'}` with norm one,
  with the same weights and anchors; on the cores, by the embedding on a
  compact set. On the cylinders this is `Wkp.inclusionL` of
  `Analysis/Sobolev/Cylinder/Wkp/Embedding.lean`. The same holds for
  `Y`, and the smooth one-forms of compact support off the nodes are
  dense in each `Y`, so the inclusions of the codomains have dense range.
- *Gain at a fixed exponent, uniformly in `g`.* The window estimate of
  order `k` (`Wkp/Estimate.lean`, built on `TauCeti.crInteriorEstimate`
  and `TauCeti.IsWeakCRSolution.memWkpLoc_succ`) needs bounds on `k - 1`
  derivatives of the coefficients, and the frames and weights above give
  them independently of `g`. Summed in `ℓ^p`, with the weight constant up
  to a bounded factor on each window, it gives
  `‖ξ‖_{X^{k,p}_g} ≤ C (‖D_g ξ‖_{Y^{k-1,p}_g} + ‖ξ‖_{0,p})`, where
  `‖ξ‖_{0,p}` is the sum of the anchors and of the weighted `L^p` norms of
  `ξ - m` on the pieces (the operator applied to an anchor is a term of
  order zero, bounded by it). And an element of `X^{k',p}_g`, with
  `1 ≤ k' < k` and `k' p > 2`, whose image lies in `Y^{k-1,p}_g`, lies in
  `X^{k,p}_g` (as `Wkp.mem_range_toW1pL_of_jetOperator_mem`).
- *Across exponents only at a fixed `g`.* `ℓ^{p'}` does not control `ℓ^p`
  for `p < p'`: a plateau of height one and length `R` has `L²` norm
  `R^{1/2}` and `L⁴` norm `R^{1/4}`. So no estimate uniform in `g`
  passes from `p' > 2` down to `p = 2`; such a passage is made at a
  fixed `g`, or at `g = 0`, through the square below.
- *Kernels, cokernels and index.* These are never compared through an
  equality of Banach spaces. Each comparison is a square `D_l ∘ i = j ∘ D_h`
  with `i`, `j` injective, `j` of dense range, `D_l` Fredholm, and the
  gain: `D_l ξ ∈ range j` implies `ξ ∈ range i`. Tau Ceti's
  `LinearMap.map_ker_eq_ker_of_regularity` then gives that `i` maps
  `ker D_h` onto `ker D_l`; `LinearMap.comap_range_eq_range_of_regularity`
  with `ContinuousLinearMap.IsFredholm.range_sup_range_eq_top` that `D_h`
  is onto exactly when `D_l` is (`Algebra/Module/LinearMap/Index.lean`);
  and `IsFredholm.of_regularity` and `IsFredholm.index_eq_of_regularity`
  (`Analysis/Fredholm/Regularity.lean`) that `D_h` is Fredholm with the
  index of `D_l`. So, read as sections, the kernels of all classes are one
  space, and neither surjectivity nor the index depends on the class.

**At `g = 0` and at a kept node.** At `g = 0` no node is smoothed, and
`X^{k,p}_0` is the product over the components of `x`, with the pair of
anchored ends at each node. The comparison with *Floer trajectories* is
the square with `X_h` the domain `x.sobolevDomainSucc Φ 𝒜 κ p (k - 1)` of
`Regular/Sobolev/HigherOrder/Realization.lean` (flat `W^{k,p}` on the
spheres, nodes as point conditions), `X_l = X^{k,p}_0`, and the
codomains likewise.

- *`i` is an inclusion.* On a disc about a node, in
  `z = ρ₀ e^{-s - 2π i t}`, a cylindrical derivative of order `j` is a
  combination of `|z|^l ∇_z^l` for `1 ≤ l ≤ j`, and
  `ds dt = |z|^{-2} dx dy` up to a constant. So the anchored norm of a
  flat `W^{k,p}` section is bounded by its flat norm when
  `δ_b < min (1, k - 2/p)`: the term of order `l` is
  `∫ |z|^{l p - δ_b p - 2} |∇^l ξ|^p dx dy`, finite by Hölder's
  inequality and the Sobolev embedding of `∇^l ξ ∈ W^{k - l, p}`, and the
  term of order zero by the Hölder continuity of `ξ` with an exponent
  above `δ_b`. At `k = 1` the Hardy bound of `Anchored.lean` also gives
  the case `δ_b = 1 - 2/p`. For `k ≥ 2`, `k - 2/p ≥ 1`, so every
  `δ_b ∈ (0, 1)` works; at `k = 1` this is the condition
  `δ_b ≤ 1 - 2/p` of the rates above.
- *It is not an equality.* The cut-off of `|z|^{3/4}` is `e^{-3s/4}` on
  the end: its anchored `H²` norm with `δ_b = 1/2` is finite, its flat
  `H²` norm infinite, since `|∇² f|² ~ |z|^{-5/2}` is not integrable in
  the plane. So for `k ≥ 2` no rate makes the two spaces equal, and the
  square is needed.
- *`j` has dense range*, as above, and is an inclusion by the same
  computation at order `k - 1` for one-forms, whose flat and anchored
  readings differ by the factor `|z|` of `η(∂_s)`.
- *`D_l` is Fredholm.* After subtracting the anchor, an anchored end
  is a weighted end of a cylinder whose limit operator, shifted by `δ_b`,
  has no kernel, since `δ_b` is not the rate of an angular mode; the
  anchors add finitely many dimensions. So `D_l` is Fredholm by the
  weighted theory of `Regular/Sobolev/Weighted/` and Tau Ceti's
  `Analysis/Sobolev/Cylinder/` at order one, and at order `k` by
  `IsFredholm.of_regularity` applied to the inclusion into order one and
  the gain in `k` above.
- *The gain.* Let `ξ ∈ X^{k,p}_0` with `D_0 ξ` a flat `W^{k-1,p}`
  one-form. On a disc about a node, `ξ` is continuous, and its flat
  gradient is integrable: `∫ |∇_z ξ| dx dy` is a constant times
  `∫ e^{-s} |∇ξ| ds dt`, bounded by Hölder's inequality against the
  weight `e^{δ_b s}`. So the boundary terms on small circles about the
  node tend to zero, and `ξ` is a weak solution on the whole disc. The
  coefficients are smooth there, so Tau Ceti's
  `TauCeti.IsWeakCRSolution.memWkpLoc_succ`, with the exponent `p` for
  `ξ` and for the right side, puts `ξ` in flat `W^{k,p}` on a smaller
  disc; away from the nodes the two spaces agree. This is the
  regularity at a kept node that the results on cylinders and on closed
  spheres do not give by themselves.

With this square and `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevSuccL`
of `Regular/Sobolev/HigherOrder/Comparison.lean`, `D_0` on `X^{k,p}_0`
is onto exactly when `x` is in the regular locus, for every class, and
its kernel is the kernel of `sobolevL` read as sections. The comparison
of regularity of #33739 in `design/floer-trajectories.md` goes on beside
this: it compares the flat realizations of two classes at one
trajectory, and this subsection adds only the step between the flat
space and the anchored one at `g = 0`, and the inclusions and gain
between the glued spaces of two classes.

**At the classes to test.**

- `(2, 3)`: `W^{2,3}(W) ⊂ C¹`, every `δ_b ∈ (0, 1)`; at `g = 0` the
  comparison with `sobolevL` is at `r = 3`.
- `(3, 2)`: `W^{3,2}(W) ⊂ C¹`, every `δ_b ∈ (0, 1)`; the comparison with
  `sobolevL` is at any `r > 2`, through `HigherOrder/H1.lean` of *Floer
  trajectories*, at `g = 0` only, by the plateau above.
- `(2, 2)`: `H²(W) ⊂ C⁰` but not `C¹`; the spaces and comparisons hold as
  at `(3, 2)`, but no derivative of a mark in the correction exists.
- `k = 1`, `p = 2 + ε`: the rate is `δ_b = 1 - 2/p = ε/(2 + ε)`, and the
  Hardy constant `δ_b⁻¹` and the Hölder exponent `1 - 2/p` of the marks
  degenerate as `ε → 0`, but are finite for each `p`. `(1, 2)` is
  outside the range.

#### The files and building issues of the gluing in `W^{k,p}`

This subsection says which files the gluing in `W^{k,p}` keeps, which
get the class `(k, p)` as a parameter and which are new, and orders the
building issues of issue 7. It follows the three subsections above:
*Pregluing and the Newton iteration of `Gluing/`*, *The function spaces
of the gluing in `W^{k,p}`*, and, for the right inverse and the gluing
map, the paragraphs of the first of them.

**What stays as it is.** Nothing built so far is replaced; the
two-step correction at order one was never built (*Without extra
marks, with fixed marks, and at the classes below `(k - 1) p > 2`*).

- The domain, its motion and the pieces, which do not depend on the
  class: `Gluing/Domain.lean`, `Gluing/Motion.lean`,
  `Gluing/MovedDomainSmooth.lean`, `Gluing/Core.lean`,
  `Gluing/NeckCoord.lean`, the read-backs (`Gluing/ReadBack.lean`,
  `Gluing/CylinderReadBack.lean`, `Gluing/NeckReadBack.lean`,
  `Gluing/EndReadBack.lean`); the flow lines, `Gluing/FlowLine.lean`; the
  chart points and the marked glued segments, `Gluing/ChartPoint.lean`,
  `Gluing/GluedSegment.lean`, `Gluing/GluedMarking.lean`,
  `Gluing/PlumbedSegment.lean`, `Gluing/ReglueParam.lean`; and the
  preglued map itself, `Gluing/Pregluing.lean`, `Gluing/BreakNeck.lean`,
  `Gluing/BubbleNeck/`. `Gluing/Pregluing.lean` gains the error estimate
  at the class `(k, p)` (building issue 4).
- `Gluing/Norm.lean`, the glued admissible weight; it gains the bounds
  on the derivatives of every order of `glueWeight κ ε` of *Weights and
  rates* (building issue 12).
- The order-one comparison at `g = 0`: `Gluing/ZeroRepresentative.lean`,
  `Gluing/ZeroFormRepresentative.lean`, `Gluing/CylinderNodeForm.lean`
  and `Gluing/SphereNodeFrame.lean`, with the rest of #32033. At the
  class `(1, r)` with `1 - 2/r = δ_b` the glued space at `g = 0` is then
  `x.sobolevDomain` with equivalent norms, and this is how `D_l` of the
  square of *At `g = 0` and at a kept node* is Fredholm at order one.
- `Gluing/Linear/`, the index at order one, which the index of the right
  inverse reads through the squares of *Comparisons across classes*.
- Every file of `Moduli/Thickening/Regular/Sobolev/`: they are at order
  one, and *Floer trajectories* adds the order `k` beside them in
  `Regular/Sobolev/HigherOrder/` and `Analysis/Sobolev/Cylinder/Wkp/`
  (*The comparison at every order* of `design/floer-trajectories.md`),
  without changing them. The gluing uses `HigherOrder/Frame.lean`
  (#33973, #34218), `HigherOrder/EndBound.lean`,
  `HigherOrder/Realization.lean` (#33977) and
  `HigherOrder/Comparison.lean` (#33979), and `Wkp/Embedding.lean`
  (#33969) and `Wkp/Estimate.lean` (#34404, #34405).

**What gets the parameter `k`.** `Gluing/GluedNorm.lean`,
`Gluing/BubbleNodeSeminorm.lean` and `Gluing/SphereCore.lean`: the
seminorms of the pieces become those of *Pieces and norms*, a sum over
`j ≤ k` with the weight outside the derivatives, whose case `k = 1` is
what they are now (`weightedJetENorm`, `weightedFormENorm`). This is a
refactor of the three files and their uses, after #32033, so that the
issues under way at order one are not disturbed (building issue 14).

**What is new.** In `Analysis/Sobolev/Cylinder/`, the analysis that does
not mention trajectories: the smoothed neck weight `w̃` beside
`neckWeight` in `AnchoredNorm.lean`, with its ratio bound and the bounds
on its derivatives; `Wkp/Weight.lean`, the equivalence of
`Σ_{j ≤ k} ‖w ∇^j f‖_p` with `‖w f‖_{W^{k,p}}` for a weight with
`|∂_s^j w| ≤ C_j w`; `Wkp/DiscEnd.lean`, the inclusion of flat `W^{k,p}`
on a disc about a node into the anchored space of order `k` of its end,
for `δ_b < min (1, k - 2/p)`, and the removal of the node for the weak
equation; and, beside `Wkp.inclusionL` in `Wkp/Embedding.lean`, the
inclusion into `W^{k',p'}` for every `k' ≤ k` with `k' p' > 2`, not only
`k' = 1`. In `Gluing/`: `Gluing/GluedSpace.lean`, the spaces `X^{k,p}_g`
and `Y^{k-1,p}_g` with the directions `ċ` and `ė`, their completeness and
the inclusions across classes; `Gluing/ZeroInclusion.lean`, the square at
`g = 0`; and the files of the Newton iteration that the design names,
`Gluing/Section.lean`, `Gluing/RightInverse.lean`,
`Gluing/Quadratic.lean`, `Gluing/Newton.lean`, `Gluing/Map.lean` and
`Gluing/Surjectivity.lean`.

**The building issues of issue 7**, in order of building: 1, 2, 3, 11,
12, 13, 14, 15, 16, then 4 to 10. The numbers of the issues already
opened stay. Each waits for building issue 6 (`Gluing/Linear/`), and
each may be split again when it is opened. Sizes are estimates.

1. `Gluing/Domain.lean`: `GluingParam`, with `TrajectoryDomain.glue` in
   `Trajectory/Glue/Basic.lean` and `glueIncl` in
   `Trajectory/Glue/Incl.lean`. Waits for nothing more.
2. `Gluing/FlowLine.lean`: the glued flow lines and the vertex data on
   the necks. Waits for nothing more.
3. `Gluing/ChartPoint.lean`: the chart points, isomorphisms and
   perturbation terms of the glued segments. Waits for 1 and for #28410.
4. `Gluing/Pregluing.lean`: `pregluingError` and
   `tendsto_norm_pregluingError` in `Y^{k-1,p}_g`, for every class with
   `k p > 2`, at the marks of the chart points. On a break neck the
   bounds of `exists_loopChart_cylinderMap_bounded_atTop` and `_atBot`
   do not decay; the error of order `k - 1` also needs the decay of
   `EndDecay.lean` (`exists_loopChart_cylinderMap_atTop`), with
   interpolation or elliptic regularity, at a slightly smaller rate than
   the decay. Waits for 1, 2, 3, 12 and 15. Size 700.
5. `Gluing/Section.lean`, split in three when it is opened:
   (a) the patches `P α k`, the incidence function, `C¹` control for
   `(k - 1) p > 2`, `gluingMark` with `norm_gluingMark_sub_le` and
   `norm_fderiv_gluingMark_sub_le`, and, at the classes below,
   `continuous_markEval` and `tendsto_gluingHit`;
   (b) `gluingSectionAt`, `gluingSection`, and `D_g` as an explicit
   continuous linear map at every class with `k p > 2`, with lemmas for
   its blocks, and a separate `HasFDerivAt` lemma that it is the
   derivative of `gluingSection` at `0` for `(k - 1) p > 2`; below that
   range it is the linearization at `u_g`, which is not a solution for
   `g ≠ 0`, and its docstring says so;
   (c) `surjective_gluingSectionDeriv_iff`, from the square of
   building issue 16 and
   `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevSuccL`.
   For each fixed `g`, `X^{k,p}_g` is complete (building issue 15); no
   equivalence with the norms of the glued `sobolevDomain` is stated,
   since at a kept node the two spaces differ for `k ≥ 2`.
   Waits for 4, 15, 16 and #33979. Size 900.
6. `Gluing/RightInverse.lean`, split in three when it is opened:
   `KernelEval`, `exists_kernelEval`, `gluingKernelEval` and `Q_0`; the
   approximate inverse `T_g` with its three estimates and the lemma on a
   chain of squares; the correction, `index_gluingSectionDeriv_eq` and
   `exists_rightInverse_gluingSectionDeriv`. The evaluation `L_0` also
   reads the directions `ċ`: an element of `K` with `ξ = 0` and
   `ė ∈ E''` need not have `ċ = 0` a priori, so either `W` has a factor
   for `ċ`, modulo a chosen subspace as for `ė`, or the issue shows that
   these force `ċ = 0`; `KernelEval` also fixes the parameters of `K`
   (the unfolding, the frames and the weight). The operator with the terms of
   `markVelocity` is `sobolevL` itself, whose finite terms are
   `sobolevFiniteTermL`, not a second operator beside it. The gain of
   *Comparisons across classes*, uniform in `g`, is proved here, for
   `D_g`. Waits for 5, 13, 15 and #33979. Size 1000.
7. `Gluing/Quadratic.lean`: `exists_norm_fderiv_gluingSection_sub_le`
   and `exists_norm_fderiv_gluingSectionAt_sub_le`. At `k = 1` the Floer
   estimate of Tau Ceti is a bound on a remainder at two points; the
   centred bound on the derivative needs a further step, of
   differentiability and a limit, which the issue states. At `(2, 2)`
   and `(3, 2)` the products use
   `TauCeti.MemWkpLoc.bilin_of_two_lt_mul` and
   `bilin_of_two_lt_add_sub_mul`
   (`Analysis/Sobolev/Local/Multiplication/Supercritical.lean`), since
   `bilin_of_memWkpLoc_succ` asks for `2 < p`. Waits for 5. Size 500.
8. `Gluing/Newton.lean`: `kernelPreglue`,
   `gluingKernelEval_kernelPreglue`, `existsUnique_gluingCorrection`,
   `existsUnique_gluingCorrectionAt` and `glue`. Before `glue` is
   stated, the issue checks that the data of the thickening keep the
   closure of the image of each segment of `x`, orbits and node values
   included, off the divisor except at the marks (*The correction and
   its uniqueness*); if they do not, it proposes the condition in an
   issue first. Waits for 6 and 7. Size 500.
9. `Gluing/Map.lean`: `mk_glue_mem_regLocus`, which also gives
   `Subsingleton (Aut (x.glue g κ))` and an unfolding at the glued
   trajectory; `nonempty_iso_glue_zero`; `continuousOn_mk_glue`.
   Waits for 8 and #33979. Size 600.
10. `Gluing/Surjectivity.lean`: `eventually_exists_glue_iso`, with the
    window estimates of order `k` for the higher derivatives, `δ_b` below
    Tau Ceti's rate at a bubble neck and `δ` below a rate at a break that
    depends on the orbits only. Waits for 8. Size 600.
11. `Gluing/GluedNorm.lean` and `Gluing/Norm.lean` at order one
    (#32025, with #32033 at `g = 0`): the norms of the glued domain, with
    the Hardy bound in `Analysis/Sobolev/Cylinder/Anchored.lean`, with
    `ρ₀` as parameter and the frames only in the representatives. Waits
    for 1.
12. The weights of order `k`: the smoothed neck weight in
    `Analysis/Sobolev/Cylinder/AnchoredNorm.lean`, with the order-one
    neck results moved to it through the ratio bound (and `neckWeight`
    removed if nothing else uses it); `Analysis/Sobolev/Cylinder/Wkp/Weight.lean`,
    with Tau Ceti's `Wkp/BoundedMultiplication.lean` and
    `Wkp/BoundedAwayFromZero.lean`; the bounds on the derivatives of
    `glueWeight κ ε` in `Gluing/Norm.lean`; and, in
    `Regular/Sobolev/Weighted/Basic.lean`, that `δ * smoothedAbs 1` is
    an admissible weight with `|κ'| ≤ δ`, rather than a second run of
    the proof of `exists_isAdmissibleWeight`. Waits for 11. Size 400.
13. `Analysis/Sobolev/Cylinder/Wkp/DiscEnd.lean`: the inclusion at a node
    and the removal of the node, with the library's `DiscEnd.lean` bounds
    at `k = 1` and Tau Ceti's `TauCeti.HasWeakFDerivOn.of_diff_singleton`
    (`Analysis/Sobolev/WeakDeriv/Removable.lean`). Waits for 12 and
    #33969. Size 500.
14. The parameter `k` in `Gluing/GluedNorm.lean`,
    `Gluing/BubbleNodeSeminorm.lean` and `Gluing/SphereCore.lean`, as
    above. Waits for 11 and 12. Size 400.
15. `Gluing/GluedSpace.lean`: `X^{k,p}_g` and `Y^{k-1,p}_g`, complete;
    the overlaps, node values and cut-offs of *Overlaps, traces,
    cut-offs*; the inclusions across classes, bounded uniformly in `g`,
    with the general inclusion on cylinders in `Wkp/Embedding.lean`; and
    the density of the codomain inclusions. Waits for 13 and 14.
    Size 700.
16. `Gluing/ZeroInclusion.lean`: the square at `g = 0` of *At `g = 0`
    and at a kept node*, with `x.sobolevDomainSucc Φ 𝒜 κ p (k - 1)`:
    the inclusions `i` and `j`, `D_l` Fredholm, and the gain at a kept
    node. Waits for 13, 15, #32033 and #33977. Size 600.

**`ERRATA.md`.** The route has no entry: the marks of the based section
are functions of the correction found by the implicit function theorem,
as in [Pardon2016] §C.5, and the statements are his; the weighted
`W^{k,p}` in place of his `W^{k,2}`, `k ≥ 6`, changes the proof, not a
statement. The entry that described finite displacements of the marks
and a two-step correction in `W^{1,r}` is removed with this change.

**The seven steps that wait.** Of the issues of steps 4 to 10, opened
for the route at order one:

- #28472 (step 4) is kept, with the text of building issue 4: the error
  in `Y^{k-1,p}_g` at the class `(k, p)`, blocked by 12 and 15 in place
  of #33730. Its notes from the reviews of #28561, #31967 and #31975
  still hold.
- #28473 (step 5) is closed and replaced by the three issues of
  building issue 5: its text asks for the augmented map, the affine
  incidence rows, the displacements as unknowns and the elimination,
  none of which is on this route.
- #28474 (step 6) is kept, with the text of building issue 6, and split
  in three when it is opened; its stabilizers at a break and its
  elimination of the displacements are dropped.
- #28476 (step 7) is kept, with the text of building issue 7: the
  centred bound on the derivative of `gluingSection`, not a remainder
  of the augmented map.
- #28477 (step 8) is kept, with the text of building issue 8: one
  application of `TauCeti.exists_norm_sub_le_apply_eq_zero_and_sub_apply_eq`
  and of the uniqueness theorem, and no contraction in the incidence
  rows.
- #28478 (step 9) is kept, with the text of building issue 9, blocked
  by #33979 in place of #28427.
- #28479 (step 10) is kept, with the text of building issue 10: the
  marks of the nearby trajectory are values of `gluingMark`, and no
  displacements enter.

Building issues 12 to 16 are new issues, and building issue 6 also
waits for 13, 15 and #33979. The notes of the review of #28411 on the
neck of a bubble and of the review of #31639 on the elimination by a
Schur complement concern the route at order one, and are not carried
over.

### `Geometry/Symplectic/Floer/Cohomology/Orientation.lean`

Decision 3. The isomorphism of the orientation sheaf of the regular locus
of a flow space with $\mathfrak o_\sigma\otimes\mathfrak o_{p,q}$, the
maps of Floer and Hofer $\mathfrak o_{p,q}\otimes\mathfrak o_{q,r}\cong
\mathfrak o_{p,r}$, and `Floer.exists_coherentOrientation`: $\pi$-invariant
coherent orientations of `Floer.trajectoryAtlas ω 𝒞 h𝒞` in the sense of *Flow
category diagrams* (`Orientation.lean`).

### `Geometry/Symplectic/Floer/Cohomology/Degenerate.lean`

The plan's Step 4: the two conditions that the theorem on homology groups
of *Flow category diagrams* (`Homology.lean`) puts on the degenerate
simplices of a vertex.

- `Floer.trajectoryDiagram_degenerate_self`: over the degenerate
  $i$-simplex of a vertex the flow space from an orbit to itself consists of
  the broken simplex flow lines alone, all regular, and a point for $i=1$.
- `Floer.coherentOrientation_degenerate_one`: the orientation of that
  point is $+1$ (the argument with the interval for $i=2$; the plan notes
  that this is forced and not a normalization).
- `Floer.exists_trajectory_zero_of_degenerate`: a trajectory between two
  different orbits over a degenerate simplex gives one over the vertex, so
  the action increases strictly.

### `Geometry/Symplectic/Floer/Cohomology/Basic.lean`

- `Floer.floerComplex ω`: the functor from $\mathcal{JH}$ to the homotopy
  category of differential graded $\mathbb Q[[\pi]]$-modules given by the
  homology groups of *Flow category diagrams* (`Homology.lean`) for
  `Floer.trajectoryAtlas ω Floer.genusZeroCharts _` (Decision 11) and a
  coherent orientation; its independence
  of the orientation and of the atlas is that part's uniqueness.
- `Floer.floerModule ω z`: the module of a vertex `z = (J, H)`,
  $\mathbb Q[[\mathcal P_H]]$, with `Floer.free_floerModule` and
  `Floer.finrank_floerModule`: it is free over $\mathbb Q[[\pi]]$ of rank
  the number of contractible one-periodic solutions,
  `(TauCeti.contractiblePeriodicSolutions X 1).ncard`.
- `Floer.floerComplexIso ω z z'`: the isomorphism between the objects of
  two vertices given by an edge, with `Floer.floerComplexIso_unique`
  (it does not depend on the edge), `Floer.floerComplexIso_trans` and
  `Floer.floerComplexIso_symm`, from the extension of maps
  $\partial\Delta^n\to\mathcal{JH}$ (*Floer trajectories*,
  `Simplex/`).
- `Floer.floerCohomology ω`: $HF^\bullet(M)$, the cohomology of the object
  of a chosen vertex, with `Floer.floerCohomologyIso ω z`: its
  isomorphism with the cohomology at any vertex `z`.
- `Floer.hamiltonianFloerCohomology_spec` (or a name that its statements
  read better under): the three statements of `6XYWZ@2` collected.
  Milestone: *Hamiltonian Floer cohomology for closed symplectic
  manifolds* (`PW3VE`, `6XYWZ@2`).

### `Geometry/Symplectic/Floer/Cohomology/SmallHamiltonian/`

For a compatible `J`, a Morse function $H_0$ whose negative gradient for
$g_J$ is Morse–Smale (`IsMorseSmaleGradient g H₀` for $g = g_J$), and
$H=\varepsilon H_0$:

- `SmallHamiltonian/Generators.lean`: for small $\varepsilon>0$, $H$ is
  nondegenerate and its one-periodic solutions are the constants at the
  critical points (from Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_periodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints`,
  `Geometry/Symplectic/Hamiltonian/PeriodicOrbit.lean`, applied to $-H_0$
  by the sign convention, and the linearization $\exp(\varepsilon A)$ at a
  critical point); $\mathcal P_H$ is $\operatorname{Crit}(H)\times\pi$,
  and $(x,h)$ has degree $\operatorname{ind}(x)+2\langle c_1,h\rangle$, from the normalization of the grading in
  *Floer trajectories* (`Orbit.lean`) and Tau Ceti's Conley–Zehnder index
  of constant orbits (`Geometry/Symplectic/Floer/Cap/ConstantOrbit.lean`).
  Tau Ceti's `Floer/Trajectory/SmallHamiltonian.lean` gives the energy of
  the trajectories, $\varepsilon(H_0(x_1)-H_0(x_0))$, used in `Circle.lean`.
- `SmallHamiltonian/Circle.lean`: the action of `AddCircle (1 : ℝ)` on the
  flow spaces over the degenerate simplices of $z=(J,H)$ by rotation in
  $t$, compatible with product and face maps; its fixed points are the
  stable pairs $(u,\ell)$, $u$ a broken line of $-\nabla H$ running from $q$ down
  to $p$ and $\ell$ a broken simplex flow line, sharing their parameter (empty
  when $p$ and $q$ lie over different classes of $\pi$); the stabilizers
  off the fixed points are finite.
- `SmallHamiltonian/Regular.lean`: the fixed points lie in the regular
  locus (Decision 4, [SalamonZehnder1992], Theorem 7.3, for the vertex,
  with the stable and unstable manifolds of
  `Morse/GradientTrajectories.lean`, and the splitting of the
  linearization over a degenerate simplex).
- `SmallHamiltonian/Corners.lean`: the spaces of broken gradient lines on
  $M\times\Delta^i$ are compact topological manifolds with corners, of
  depth the number of breaks plus the codimension of the simplex face
  (Decision 4, from the level charts of `Morse/GradientTrajectories.lean`
  on $M\times(\mathbb R/2\mathbb Z)^i$), and the fixed points are open and closed, by invariance of
  domain after reflection in the corner coordinates.
- `SmallHamiltonian/Thickening.lean`: the modified thickenings that allow
  unstabilized gradient-line components, and the invariant stabilizing
  divisors $S^1\times D$ (Pardon's Lemma 10.6.4; the plan's argument with
  the limits at the ends).
- `SmallHamiltonian/Atlas.lean`: the subatlas of invariant divisors, its
  $S^1$- and $\pi$-equivariance in the sense of *Circle actions on
  implicit atlases* (`Circle/Basic.lean`), the agreement of its homology
  groups with those of `Floer.trajectoryAtlas` (invariance under
  shrinking and subatlases, *Flow category diagrams*, `Homology.lean`),
  and the Morse orientations on the fixed points (equivariant gluing,
  `Gluing/Equivariant.lean`, with the orientations of the unstable
  manifolds of `Morse/GradientTrajectories.lean`).
- `SmallHamiltonian/Existence.lean` (Decision 10): a compatible `J` and a
  Morse function $H_0$ such that $g_J$ is Euclidean in a Morse chart of
  $H_0$ at each critical point and `IsMorseSmaleGradient g H₀` holds for
  $g = g_J$. Near each critical point, `J` is the standard structure of a
  Darboux chart (`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart`)
  and $H_0$ a quadratic form with eigenvalues $\pm1$ for its Euclidean
  metric; the Morse–Smale condition is then reached by perturbing `J`
  away from the critical points, by a transversality argument that Tau
  Ceti does not have and for which the building issue cites a published
  proof. This issue may be split.

### `Geometry/Symplectic/Floer/Cohomology/SmallHamiltonian.lean`

`Floer.SmallHamiltonian.exists_pos`: there is $\varepsilon_0>0$ such that
for $0<\varepsilon\le\varepsilon_0$ the four statements of `EZVVT@3` hold,
as one conjunction of the theorems of the folder. Milestone: *The circle
action for small Hamiltonian functions* (`WYMZB`, `EZVVT@3`).

### `Geometry/Symplectic/Floer/Cohomology/Calculation.lean`

- `Floer.floerCohomology_eq_fixed`: $HF^\bullet(M)$ is the cohomology of
  the fixed sub-diagram over the degenerate simplices of $z$, by the
  localization theorem for homology groups with a circle action (*Circle actions on
  implicit atlases*, `AlgebraicTopology/FlowCategory/Circle.lean`) over
  $\mathbb Q$.
- `Floer.floerComplex_fixed_eq_morse`: for the vertex of
  `SmallHamiltonian/Existence.lean` (Decision 10), by the transverse case
  (*Flow category diagrams*, `Transverse.lean`) the complex of the fixed
  sub-diagram is Tau Ceti's `signedMorseCochainComplex` of $H_0$, for the
  adapted pseudo-gradient $-\nabla_{g_J}H_0$ (whose trajectories are
  those of $-\nabla_{g_J}H$ up to a change of speed), with integer
  coefficients, tensored with $\mathbb Q[[\pi]]$.
- `Floer.nonempty_floerCohomologyEquiv`: $HF^\bullet(M)$ is isomorphic to
  $H^\bullet(M;\mathbb Z)\otimes\mathbb Q[[\pi]]$, the isomorphism being
  $\mathbb Q[[\pi]]$-linear and of degree zero, from `SingularCohomology.lean` and the exactness of
  `- ⊗[ℤ] ℚ[[π]]` (the ring is a $\mathbb Q$-vector space, so flat over
  $\mathbb Z$; Mathlib's `Module.Flat`), with Mathlib's
  preservation of homology by exact functors
  (`Algebra/Homology/ShortComplex/PreservesHomology.lean`).
- `Floer.free_floerCohomology`, `Floer.finrank_floerCohomology`: the module is
  free, with rank $\sum_i\dim H^i(M;\mathbb Q)$, and
  `sum_finrank_singularCohomology_rat_eq_sum_bettiNumber`: this sum is
  $\sum_i$ `TauCeti.bettiNumber ℚ M i`, by Tau Ceti's Kronecker
  isomorphism `TopCat.singularKroneckerLinearEquivOfProjectiveHomology`
  over the field $\mathbb Q$.

The milestone line, *Calculation of Hamiltonian Floer cohomology*
(`YK817`, `ZZGDX@2`), is on `Floer.nonempty_floerCohomologyEquiv`, on
`Floer.finrank_floerCohomology` for the second sentence, and on
`Floer.subsingleton_floerCohomology` for the vanishing. As Pardon remarks
after Theorem 10.7.1, the isomorphism is not shown to be canonical; the
statement is an existence (`Nonempty`).

### `Geometry/Symplectic/Floer/Arnold.lean`

`TauCeti.SmoothTwoForm.IsSymplectic.sum_bettiNumber_le_ncard_contractibleFixedPoints`:
for `M : Type` closed, `ω.IsSymplectic`, `H : ℝ → M → ℝ` smooth on
`ℝ × M` with `Function.Periodic H 1`, every fixed point of `φ`
nondegenerate,
`∑ i ∈ Finset.range (finrank ℝ E + 1), TauCeti.bettiNumber ℚ M i` is at most
the number of contractible fixed points of `φ`, as `Set.ncard`. And
`sum_bettiNumber_le_ncard_fixedPoints`, the same for all fixed points.
The proof follows the plan's: the complex at the vertex `(J, H)` for a
compatible `J` (Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`) is a free module of rank
the number of contractible solutions (`Floer.finrank_floerModule`), its
cohomology is free of rank the sum of the Betti numbers
(`Floer.finrank_floerCohomology` with `Floer.floerCohomologyIso`), and
`LinearMap.finrank_homology_le` compares them (Decision 9). The
statement uses no Floer theory. Milestone: *The Arnold conjecture for nondegenerate
Hamiltonian functions* (`DJ9XR`, `JBC45@1`), on the first theorem; the
second is the plan's "in particular".

## What the part uses

- *Flow category diagrams* (part 70): flow category diagrams and their
  equivariance (`Basic.lean`), implicit atlases (`ImplicitAtlas/`),
  coherent orientations on them (`Orientation.lean`), the completion
  $R[[T]]$ (`Novikov.lean`), the homology groups with their uniqueness
  and invariance under shrinking and subatlases (`Homology.lean`), and
  the transverse count (`Transverse.lean`).
- *Circle actions on implicit atlases* (part 71): equivariant atlases
  (`Topology/ImplicitAtlas/Circle/Basic.lean`) and the theorem on homology
  groups with a circle action (`AlgebraicTopology/FlowCategory/Circle.lean`).
- *Floer trajectories* (part 73): $\mathcal{JH}$ and the flow lines on a
  simplex (`Simplex/`), capped orbits, action, grading and the action
  of $\pi$ (`Orbit.lean`), stable and thickened trajectories
  (`Trajectory/`, `Thickening/`) with their thickening data
  `Floer.ThickeningDatum`, the Gromov topology, Hausdorffness and
  compactness. Of *Gromov–Witten atlas* the part uses only the curve
  charts of its thickening data, their unfoldings and the charts with
  unfoldings in a family (`CurveChart.HasUnfoldings`,
  `StableMap.unfoldableCharts`, `DeligneMumford.lean`).
- Tau Ceti: implicit atlases (`Topology/ImplicitAtlas/`), the Floer
  analysis of Decision 2, periodic solutions and nondegenerate fixed
  points, small autonomous Hamiltonians, spherical classes, Betti numbers,
  the Kronecker isomorphism, the Morse files of Decision 5, negative
  gradients as adapted pseudo-gradients and global flows (Decision 10),
  Darboux charts, compatible almost complex structures.
- Mathlib: `le_of_fin_injective`, `commRing_strongRankCondition`,
  `rank_quotient_le`, `Submodule.rank_le`,
  `Module.Flat`, homology of complexes and exact functors.

## Building issues

In this order. All are sub-issues of #17353, *Build the part Hamiltonian
Floer cohomology*. "P70", "P71", "P72" and "P73" stand for the building
issues of those parts (*Stable curves* for P72) that provide the files
named; the issue that splits #17353 replaces them by those issues once
they exist. Sizes are estimates.

| # | Issue | Files | Blocked by | Size |
|---|---|---|---|---|
| 1 | The rank of homology; the milestone `V8GAY` | `HomologyRank.lean` | — | 150 |
| 2 | Morse homology and singular homology (may be split) | `Morse/SingularCohomology.lean` | — | 900 |
| 3 | Morse–Smale negative gradients | `Morse/Gradient/Basic.lean`, `Morse/Gradient/MorseSmale.lean` | — | 200 |
| 4 | Stable and unstable manifolds, broken trajectories and orientations of a negative gradient (may be split) | `Morse/GradientTrajectories.lean` | 3 | see its section |
| 5 | The flow category diagram of trajectories | `Cohomology/Diagram.lean` | P70 `Basic.lean`, P73 | 500 |
| 6 | Linear theory of the gluing | `Gluing/Linear/` | P73 `Trajectory/` | 600 |
| 7 | Pregluing and the Newton iteration (split) | `Gluing/`, from `Domain.lean` to `Surjectivity.lean` | 6, the regluing clause of #28410, P73 `Regular/Sobolev/Regularity.lean` (#28427), P73 `Regular/Sobolev/HigherOrder/Comparison.lean` (#33979) | see its section |
| 8 | The local model of the thickenings | `Gluing/LocalModel.lean` | 7, P70 `ImplicitAtlas/`, P72 `StableMap/GluingChart.lean` | 500 |
| 9 | The implicit atlas | `Cohomology/Atlas.lean` | 5, 8, P72 `StableMap/GluingChart.lean` | 500 |
| 10 | Coherent orientations | `Cohomology/Orientation.lean` | 6, 9, P70 `Orientation.lean` | 600 |
| 11 | The degenerate simplices | `Cohomology/Degenerate.lean` | 9, 10 | 300 |
| 12 | $HF^\bullet(M)$ and its invariance; the milestone `PW3VE` | `Cohomology/Basic.lean` | 11, 23, P70 `Homology.lean` | 400 |
| 13 | Generators for small Hamiltonians | `SmallHamiltonian/Generators.lean` | 3, P73 `Orbit.lean` | 300 |
| 14 | The circle action and its fixed points | `SmallHamiltonian/Circle.lean` | 5, 13 | 400 |
| 15 | Regularity of the fixed points | `SmallHamiltonian/Regular.lean` | 4, 6, 14 | 600 |
| 16 | Broken gradient lines with corners; openness | `SmallHamiltonian/Corners.lean` | 4, 14, 15 | 600 |
| 17 | Modified thickenings and invariant divisors | `SmallHamiltonian/Thickening.lean` | 9, 14 | 400 |
| 18 | The equivariant gluing proposition | `Gluing/Equivariant.lean` | 8, 15, 17 | 500 |
| 19 | The equivariant atlas; the milestone `WYMZB` | `SmallHamiltonian/Atlas.lean`, `SmallHamiltonian.lean` | 4, 10, 16, 18, 23, P70 `Homology.lean`, P71 `Circle/Basic.lean` | 500 |
| 20 | A Morse–Smale small Hamiltonian with Euclidean Morse charts (may be split) | `SmallHamiltonian/Existence.lean` | 3 | 800 |
| 21 | The calculation; the milestone `YK817` | `Cohomology/Calculation.lean` | 2, 3, 12, 19, 20, 23, P70 `Transverse.lean`, P71 `FlowCategory/Circle.lean` | 400 |
| 22 | The Arnold conjecture; the milestone `DJ9XR` | `Floer/Arnold.lean` | 1, 21 | 200 |
| 23 | The universal curves as genus-zero charts: `Floer.genusZeroCharts`, `Floer.genusZeroChartHypothesis_genusZeroCharts` | `Cohomology/Atlas.lean` | 9, P72 `StableMap/GenusZeroChart/Basic.lean`, P72 `StableMap/GenusZeroChart/Gluing.lean` | 100 |

Issues 1, 2 and 3 can start at once. Issues 7, 15 and 20, and issues 2 and 4, are
the ones most likely to need a further split.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on
  moduli spaces of pseudo-holomorphic curves*][Pardon2016], §10 and
  Appendix C.
* [A. Floer, H. Hofer, *Coherent orientations for periodic orbit problems
  in symplectic geometry*][FloerHofer1993], Theorem 10.
* [D. Salamon, E. Zehnder, *Morse theory for periodic solutions of
  Hamiltonian systems and the Maslov index*][SalamonZehnder1992], Theorem
  7.3.
* [A. Banyaga, D. Hurtubise, *Lectures on Morse homology*][BanyagaHurtubise2004],
  Chapter 4.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring
  finite ends and associative gluing*][Wehrheim2012].
* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in
  Hamiltonian dynamics on closed symplectic manifolds*][GinzburgGurel2016],
  §3.2.
