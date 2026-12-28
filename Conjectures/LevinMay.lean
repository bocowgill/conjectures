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
# The Levin–May stability threshold for the delayed Ricker equation

The December 2026 candidate preprint claims a sharp threshold for global asymptotic stability
at every positive delay, including equality. Bartha, Garab, and Krisztin proved the case
of delay one, including its endpoint. The general claim is recorded here for review.

* [December 2026 candidate preprint, §1.3](https://zenodo.org/records/25544168)
* [Bartha, Garab, and Krisztin, *Global stability for the 2-dimensional Ricker map*](
  https://arxiv.org/abs/1209.2406)
-/

@[expose] public section

namespace LevinMay

open Filter Topology

/-- A trajectory of the delayed Ricker equation with strictly positive initial history
at indices $0$ through $d$. -/
def IsPositiveTrajectory (d : ℕ) (r : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ j ≤ d, 0 < x j) ∧
    ∀ n : ℕ, x (n + d + 1) = x (n + d) * Real.exp (r - x n)

/-- Lyapunov stability of the constant population $r$. A uniformly small perturbation
of the initial history keeps every population value close to $r$. -/
def IsLyapunovStable (d : ℕ) (r : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ,
    IsPositiveTrajectory d r x → (∀ j ≤ d, |x j - r| < δ) →
      ∀ n : ℕ, |x n - r| < ε

/-- Every trajectory with strictly positive initial history converges to $r$. -/
def AttractsPositiveHistories (d : ℕ) (r : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, IsPositiveTrajectory d r x → Tendsto x atTop (𝓝 r)

/-- The preprint's claim that $r$ is Lyapunov stable and attracts every positive history
exactly when $r \le 2\sin(\pi/(4d+2))$. -/
def ClaimedThreshold : Prop :=
  ∀ (d : ℕ) (r : ℝ), 1 ≤ d → 0 < r →
    ((IsLyapunovStable d r ∧ AttractsPositiveHistories d r) ↔
      r ≤ 2 * Real.sin (Real.pi / (4 * (d : ℝ) + 2)))

end LevinMay
