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
# A uniform bound on limit cycles in competitive Lotka–Volterra systems

Consider three competing species with positive populations $x_i$ satisfying
$\dot x_i = x_i \sum_j A_{ij}(1 - x_j)$, where every entry of $A$ is positive.
Can one finite bound on the number of distinct positive limit cycles work for all $A$?
Wang, Shao, and Dai report a rational matrix with at least nine such cycles.

The normalized system suffices for this question. In the system
$\dot z_i = z_i(b_i - \sum_j a_{ij} z_j)$, averaging the logarithmic derivatives along a
positive periodic solution shows that the mean population vector is a positive equilibrium.
Dividing each coordinate by its equilibrium value brings the system to the form above.

* [Wang, Shao, and Dai, *Nine hyperbolic limit cycles in a three-dimensional competitive
  Lotka–Volterra system*, §1](https://arxiv.org/html/2611.29524v2#S1)
-/

@[expose] public section

namespace CompetitiveLotkaVolterra

open scoped ENat

/-- The population vector for three species. -/
abbrev State := Fin 3 → ℝ

/-- A positive, nonconstant periodic solution of the normalized system with matrix A. -/
def IsPositivePeriodicSolution (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ → State) : Prop :=
  (∀ t i, 0 < x t i) ∧
  (∀ t i, HasDerivAt (fun s ↦ x s i) (x t i * ∑ j, A i j * (1 - x t j)) t) ∧
  (∃ T > 0, Function.Periodic x T) ∧
  (∃ s t, x s ≠ x t)

/-- The images of the positive nonconstant periodic solutions. -/
def positivePeriodicOrbits (A : Matrix (Fin 3) (Fin 3) ℝ) : Set (Set State) :=
  {C | ∃ x, IsPositivePeriodicSolution A x ∧ Set.range x = C}

/-- The positive periodic orbits that have an open neighborhood containing no other whole
positive periodic orbit. -/
def positiveLimitCycles (A : Matrix (Fin 3) (Fin 3) ℝ) : Set (Set State) :=
  {C | C ∈ positivePeriodicOrbits A ∧
    ∃ U : Set State, IsOpen U ∧ C ⊆ U ∧ ∀ D ∈ positivePeriodicOrbits A, D ⊆ U → D = C}

/-- Is there a uniform finite bound on the number of positive limit cycles over all
strictly competitive three-species Lotka–Volterra systems? -/
@[category research open, question, AMS 34 37 92]
theorem uniform_limit_cycle_bound :
    ∃ M : ℕ, ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, 0 < A i j) →
      (positiveLimitCycles A).encard ≤ (M : ℕ∞) := by
  sorry

end CompetitiveLotkaVolterra
