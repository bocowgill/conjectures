/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Existence of the critical one-arm exponent

In nearest-neighbor Bernoulli bond percolation on $\mathbb{Z}^d$, each edge is independently
retained with probability $p$. The critical probability $p_c$ is the infimum of the $p$ for
which the origin belongs to an infinite open cluster with positive probability. At $p_c$,
the one-arm probability $\pi_d(n)$ is the chance that the origin connects to the inner boundary
of $[-n,n]^d$. Feng asks whether $-\log(\pi_d(n))/\log(n)$ converges for every $3 \le d \le 10$.

The case $d=3$ has an interstellar settlement interpretation inspired by Landis's
percolation model of the Fermi paradox. In the bond version, lattice vertices represent
star systems and open edges represent usable settlement routes. Then $\pi_3(n)$ is the chance
that a chain of such routes reaches the boundary of a box around its starting system.

* [Feng, *Polynomial decay of the one-arm probability for critical percolation in
  dimensions three and higher*, §6](https://arxiv.org/html/2612.24674v2#S6)
* [Landis, *The Fermi paradox: An approach based on percolation
  theory*](https://ntrs.nasa.gov/citations/19940022867)
-/

@[expose] public section

namespace CriticalOneArmExponent

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The vertices of the lattice $\mathbb{Z}^d$. -/
abbrev Vertex (d : ℕ) := Fin d → ℤ

/-- The lattice graph joins vertices that differ by one in a single coordinate. -/
def lattice (d : ℕ) : SimpleGraph (Vertex d) :=
  SimpleGraph.fromRel (fun x y ↦ ∃ i, y = Function.update x i (x i + 1))

/-- The law of the graph obtained by independently retaining each lattice edge with probability
`p`. -/
noncomputable def bondLaw (d : ℕ) (p : unitInterval) : Measure (SimpleGraph (Vertex d)) :=
  (setBernoulli (lattice d).edgeSet p).map SimpleGraph.fromEdgeSet

/-- The infimum of the parameters at which the origin has a positive probability of belonging to
an infinite open cluster. -/
noncomputable def criticalProbability (d : ℕ) : unitInterval :=
  sInf {p | 0 < bondLaw d p {G | {x | G.Reachable 0 x}.Infinite}}

/-- The probability at criticality of an open path from the origin to the boundary of
$[-n,n]^d$. -/
noncomputable def oneArmProbability (d n : ℕ) : ℝ :=
  (bondLaw d (criticalProbability d)).real
    {G | ∃ x, (Finset.univ.sup fun i ↦ (x i).natAbs) = n ∧ G.Reachable 0 x}

/-- For every $3 \le d \le 10$, the critical one-arm exponent exists. -/
@[category research open, AMS 60 82]
theorem one_arm_exponent_exists (d : ℕ) (hd₁ : 3 ≤ d) (hd₂ : d ≤ 10) :
    ∃ α : ℝ, Tendsto (fun n : ℕ ↦ -Real.log (oneArmProbability d n) / Real.log n) atTop (𝓝 α) := by
  sorry

end CriticalOneArmExponent
