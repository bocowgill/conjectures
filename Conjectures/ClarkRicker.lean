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
# Global attraction for the Clark–Ricker equation

Consider the Ricker recruitment specialization of Clark's delayed population model,
with adult survival $0 < \alpha < 1$, recruitment parameter $r > 0$, and the positive
equilibrium normalized to $1$. The population satisfies
$x_{n+k+1} = \alpha x_{n+k} + (1-\alpha)x_n \exp(r(1-x_n))$.

Liz asks whether local asymptotic stability implies global asymptotic stability for
delays $k=1$ and $k=2$ in a class that includes Ricker recruitment. The two questions
below restrict to Ricker recruitment and the strict linear-stability range. The
characteristic polynomial at the equilibrium is
$z^{k+1} - \alpha z^k + (1-\alpha)(r-1)$. For $k=1$ and $k=2$ respectively, its
roots all have modulus less than $1$ exactly under the bounds on $r$ in the statements.

The convergence assertion is known for $0 < r \le 1 + 1/(1-\alpha^{k+1})$.
Use $y_n = r x_n$ and $A = (1-\alpha)\exp(r)$ in equation (3.27) with $k_1=k_2=k$.
This range lies strictly below the upper bound for each delay in the questions.
[El-Morshedy and Ruiz-Herrera, Theorem 3.6(i)](https://doi.org/10.1007/s00285-025-02200-5)

* [Liz, *Clark's Equation: A Useful Difference Equation for Population Models, Predictive
  Control, and Numerical Approximations*, equation (1.3) and §§2.1 and 3](
  https://www.dma.uvigo.es/~eliz/pdf/QTDS2020.pdf)
-/

@[expose] public section

namespace ClarkRicker

open Filter Topology

/-- A trajectory of the Clark–Ricker recurrence with delay $k$. The initial
history consists of the entries at times $0$ through $k$. -/
def IsTrajectory (k : ℕ) (α r : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, x (n + k + 1) =
    α * x (n + k) + (1 - α) * (x n * Real.exp (r * (1 - x n)))

/-- The constant population $1$ is a trajectory for every delay. -/
@[category API, AMS 39 92]
theorem isTrajectory_one (k : ℕ) (α r : ℝ) : IsTrajectory k α r (fun _ ↦ 1) := by
  intro n
  simp [add_comm α]

/-- For delay $1$, does every trajectory with positive initial history converge to
the equilibrium $1$ throughout the strict linear-stability range? -/
@[category research open, question, AMS 39 92]
theorem clark_ricker_delay_one :
    ∀ α r : ℝ, 0 < α → α < 1 → 0 < r → r < (2 - α) / (1 - α) →
      ∀ x : ℕ → ℝ, (∀ j ≤ 1, 0 < x j) → IsTrajectory 1 α r x →
        Tendsto x atTop (𝓝 1) := by
  sorry

/-- For delay $2$, does every trajectory with positive initial history converge to
the equilibrium $1$ throughout the strict linear-stability range? -/
@[category research open, question, AMS 39 92]
theorem clark_ricker_delay_two :
    ∀ α r : ℝ, 0 < α → α < 1 → 0 < r →
      r < 1 + (Real.sqrt (α ^ 2 + 4) - α) / (2 * (1 - α)) →
      ∀ x : ℕ → ℝ, (∀ j ≤ 2, 0 < x j) → IsTrajectory 2 α r x →
        Tendsto x atTop (𝓝 1) := by
  sorry

end ClarkRicker
