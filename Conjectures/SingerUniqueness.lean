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
# Singer uniqueness for cyclic planar difference sets

A cyclic planar difference set can be played as a chord whose ordered pairs realize every
nonzero directed interval exactly once. This file states the uniqueness conjecture for
such sets at prime-power orders.

*Reference:* Yiwei Huang and Bernhard Schmidt, *Uniqueness of Some Cyclic Projective Planes*,
[pp. 2–3](https://personal.ntu.edu.sg/bernhard/Publications/pub/Singer.pdf#page=2).
-/

@[expose] public section

namespace SingerUniqueness

/-- The number of ordered pairs from $A$ with directed difference $d$. -/
def intervalCount {n : ℕ} (A : Finset (ZMod n)) (d : ZMod n) : ℕ :=
  ((A ×ˢ A).filter (fun p ↦ p.1 - p.2 = d)).card

/-- A cyclic planar difference set of order $q$ has $q+1$ elements in
$\mathbb{Z}/(q^2+q+1)\mathbb{Z}$ and realizes each nonzero difference exactly once. -/
def IsPlanarDifferenceSet (q : ℕ) (A : Finset (ZMod (q ^ 2 + q + 1))) : Prop :=
  A.card = q + 1 ∧ ∀ d ≠ 0, intervalCount A d = 1

/-- Multiplication by a unit followed by translation carries $A$ to $B$. -/
def AffineEquivalent {n : ℕ} (A B : Finset (ZMod n)) : Prop :=
  ∃ (u : (ZMod n)ˣ) (t : ZMod n), A.image (fun x ↦ (u : ZMod n) * x + t) = B

/-- Any two cyclic planar difference sets of the same prime-power order are affinely equivalent. -/
@[category research open, AMS 5 51]
theorem singer_uniqueness (q : ℕ) (hq : IsPrimePow q)
    (A B : Finset (ZMod (q ^ 2 + q + 1)))
    (hA : IsPlanarDifferenceSet q A) (hB : IsPlanarDifferenceSet q B) :
    AffineEquivalent A B := by
  sorry

/-- Two six-note sets in 31-EDO realize every nonzero directed interval once. Multiplication by
$2$ relates them, and they represent distinct classes under transposition and inversion. -/
@[category test, AMS 5 51]
theorem planar_pair_31 :
    let A : Finset (ZMod 31) := {0, 1, 3, 8, 12, 18}
    let B : Finset (ZMod 31) := {0, 2, 5, 6, 16, 24}
    IsPlanarDifferenceSet 5 A ∧ IsPlanarDifferenceSet 5 B ∧ AffineEquivalent A B ∧
      ¬ ((∃ t : ZMod 31, A.image (fun x ↦ t + x) = B) ∨
        ∃ t : ZMod 31, A.image (fun x ↦ t - x) = B) := by
  dsimp only
  refine ⟨?_, ?_, ⟨ZMod.unitOfCoprime 2 (by decide), 0, ?_⟩, ?_⟩
  · unfold IsPlanarDifferenceSet
    decide +kernel
  · unfold IsPlanarDifferenceSet
    decide +kernel
  · rw [ZMod.coe_unitOfCoprime]
    decide +kernel
  · decide +kernel

end SingerUniqueness
