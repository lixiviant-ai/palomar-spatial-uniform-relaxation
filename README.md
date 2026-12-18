# Global attraction and uniform relaxation in complex-balanced reaction–diffusion systems

[AIM problem 484](https://github.com/MColbrook/AIM/blob/24edaadc6bb272737d8da0745c662c992db07b22/problems/484-complex-balanced-pde-global-attractor.md) asks whether a bounded global classical solution with smooth positive compatible initial data must converge to the positive equilibrium when the same class also contains boundary equilibria. The theorem `classical_green_sup` gives ordinary-time convergence for the scalar Neumann Green formulation. A global upper bound is needed only for its additional pointwise rate.

The wider question concerns species that may be absent initially. A siphon is a nonempty set of species that cannot be produced without consuming a member of the set. Every siphon must receive some mass to guarantee convergence to the positive equilibrium for all solutions. For fixed admissible coefficients, the criterion covers all initial profiles whose means lie in a prescribed subset of one class. Each listed mean must be nonnegative and have entropy within the common budget. Uniform convergence in either entropy or L¹ then holds exactly when every siphon mass has a common positive lower bound. The proof uses an entropy bound on the means actually reached. It works even when the entire compatibility class is unbounded.

## Reading the formal problem

[Challenge.lean](Challenge.lean) defines the model from Mathlib alone. Its nine theorem bodies are intentional placeholders for the comparison. [Solution.lean](Solution.lean) gives the identical statements and supplies proofs from [the library](SpatialRelaxation.lean). The comparison namespace is `SpatialRelaxation`. Most proofs live in `SpatialRDAttractor.Entry`, its `SpatialFlow` namespace, and the supporting libraries for networks and barriers.

The domain is open, bounded, connected and Lipschitz. Spatial volume is normalized to one. Reactions have natural-number complexes and positive rate constants. Complex balance is tested against every function of the complex. The indicator of any one complex recovers its flux balance. Compatibility means agreement on all linear invariants.

The measurable profile, initial trace and continuous representative serve different purposes. `WeakIdentitySpec` tests the equation with a concentration function of compactly supported derivative and a space-time test up to the boundary. `TrajectoryData` includes the tensor bounds and finite local gradient energy. `RootGradientLawSpec` uses the strong L² closure of ambient C¹ functions with their derivatives. `RepresentsSpec` imposes agreement at zero and almost everywhere in positive time. Uniqueness of the representative on the physical half-line does not assert uniqueness of the PDE solution.

The two comparison files generate the definitions marked `Spec` from the same source, including the local proofs needed to define the spectral operators. This keeps Lean’s auxiliary proof names consistent across exports. In `Solution.lean`, `trajectoryData_iff` and `admissible_iff` prove equivalence with the library predicates. `GreenSolution.toClassical` and `NeumannBasis.toSpectral` copy the hypotheses and basis data field by field. The nine results use the original library proofs.

## Compared results

| Paper | Declaration | Conclusion |
|---|---|---|
| 1.1 and §2 | `prescribed_existence` | Existence for prescribed measurable elliptic tensors and bounded common drift annihilating ambient gradients. If seeding fails, one solution stays on a proper face. |
| 1.1 | `seeded_attraction` | A unique compatible positive equilibrium and convergence in entropy and L¹, including the continuous trace. |
| 1.1 | `active_attraction` | Every solution has an eventual support. Its restart class selects a unique face equilibrium and the trajectory converges in L¹. |
| 1.2 | `prescribed_criterion` | At fixed coefficients, a common seed margin is equivalent separately to uniform convergence in entropy and in L¹ over all admissible profiles with means in the given set. |
| 1.2 | `uniform_attraction` | A single time works for both errors under a common entropy budget and seed margin even when coefficients vary within the stated bounds. |
| §5.1 | `tensor_exponential` | The limiting static quotient gives the entropy exponent and half that exponent in L¹. Use the ellipticity floor for general tensors or the actual constant diffusivities in the diagonal case. |
| 5.1 | `sharp_envelope` | For seeded data without transport and with constant diagonal diffusion, the spectral exponent and largest slow Jordan block give the upper bounds. The estimates include uniform families and small data. |
| 5.1 | `sharp_attainment` | Small positive compatible perturbations admit solutions and force matching late lower bounds for every admissible solution with those data. |
| §§4.4 and 5.4 | `classical_green_sup` | For nonnegative classical concentrations initially positive on the closure, convergence holds for the original functions. A global range bound gives the sharp pointwise upper bound from time one. |

The classical encoding assumes continuous ambient values and first derivatives, spatial C¹ slices and the scalar Neumann Green identity at each time. The renormalized identity and positivity on finite cylinders are proved. In the general problem, the sufficient estimates use only the displayed drift bounds and weak identity. Prescribed-coefficient existence and necessity use the integral incompressibility and tangency condition. No lower bound on the trajectory is assumed.

An empty reaction list is allowed. An empty mean set satisfies both sides of the criterion, and absence of siphons makes the margin automatic. The spectral results use a positive spatial dimension and a nonempty species set. The library constructs an orthonormal Neumann basis and a finite set containing the slow band. The exponent `k` is the paper's Jordan index minus one. Upper bounds are for every nonnegative time, and attainment refers to the late-time order.

## Other proved results and scope

| Paper | Library entry points |
|---|---|
| Proposition 2.1 | `spatialEnergy` proves the entropy inequality and class constraint from the weak solution data. |
| Proposition 3.1 | `SpatialFlow.boundary_estimate` constructs local barriers in the prescribed tube of means. |
| Lemma 4.1 and exclusion | `finiteWindow` gives finite-window thresholds. `SpatialFlow.uniform_regular` excludes the boundary on late regular slices. |
| §5 | `static_quotient`, `expansion_family`, `detailed_family` and `family_sup` give the static minimum, joint leading profiles for the concentration and entropy, the detailed-balance case and bounded-family pointwise decay. |
| §6 | The Cycle, Ray and Heat modules cover the kinetic examples, reflecting interval estimates and delay. `SpatialRDAttractor.Cycle.IntervalSolution.minute_guarantee` gives the pointwise bounds from 6,540 seconds for the specified parameters. |

The interval theorem assumes a parabolic solution with the stated L² trace. The finite-volume comparisons, physical parameter choices and historical discussion are outside the formalization. General classical existence and the geometric derivation of the scalar Green identity from a pointwise normal derivative are outside the claims.

## Building and checking

Use Lean 4.35.0 and the committed Mathlib manifest. From a checkout with the pinned dependencies available, run

```sh
lake build SpatialRelaxation Solution
lake build Challenge
python scripts/check_palomar_surface.py
```

The library and solution treat warnings as errors. Challenge should issue exactly nine warnings about the placeholders. The checker compares statement text and order, checks the library inventory and scans for forbidden proof shortcuts, then runs an axiom audit. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Use Comparator for the separate check of compiled declarations and their dependencies. The source-only option `--no-axioms` skips that last step.

To regenerate the comparison after changing the source definitions, run `python scripts/generate_challenge.py` and `python scripts/generate_solution.py`. The former also produces [comparator.json](comparator.json). Both take their statements from the library. The declaration accounts are recorded in [formalization.yaml](formalization.yaml).

## Related work and licence

The local boundary estimates build on [the conservative barrier paper](https://hexagonmath.org/pdf/2612.01565v1) and its [Lean archive](https://github.com/lixiviant-ai/palomar-spatial-global-attractor/tree/0eb5b80ace1032e29cf2719d1858a1eb16d84de4) ([registry record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000032&version=1)). The adapted arguments, including the selector construction, are compiled in this project. The earlier theorem retains its original conservation hypothesis. The code is distributed under [Apache-2.0](LICENSE).

## Authorship and AI use

The author directed the work. GPT-6 in OpenAI Codex assisted with mathematical development, Lean proofs, numerical checks, writing and statement review. Review is self-assessed. No independent human statement review or peer review is claimed.
