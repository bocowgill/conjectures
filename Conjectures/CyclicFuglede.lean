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
# Fuglede's conjecture for finite cyclic groups

This file states the spectral-to-tiling direction. In a rhythmic tiling canon, $A$ gives the
onsets of a rhythm and $B$ gives the entry delays. The unique representation of each pulse
as $a + b$ means that exactly one voice plays on each pulse.

*References:*
* Hu Tan and Ying Zhang, *Fuglede's conjecture for cyclic groups of square-free order*,
  [§1.1](https://arxiv.org/html/2610.02218#S1.SS1).
* Romanos-Diogenes Malikiosis, *On the structure of spectral and tiling subsets of cyclic groups*,
  [Definition 3.1](https://arxiv.org/html/2005.05800#S3.Thmthm1).
-/

@[expose] public section

open scoped BigOperators

namespace CyclicFuglede

/-- Every nonempty spectral subset of $\mathbb{Z}/n\mathbb{Z}$ tiles the group by translation.
The frequencies in $\Lambda$ give pairwise orthogonal characters on $A$, and
$|\Lambda| = |A|$ makes them a basis. -/
@[category research open, AMS 5 20 43]
theorem tiles_of_isSpectral {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (hA : A.Nonempty)
    (hSpectral : ∃ Λ : Finset (ZMod n), Λ.card = A.card ∧
      ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ∑ x ∈ A, ZMod.stdAddChar ((a - b) * x) = 0) :
    ∃ B : Finset (ZMod n), AddSubgroup.IsComplement (A : Set (ZMod n)) (B : Set (ZMod n)) := by
  sorry

end CyclicFuglede
