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
# Chord reconstruction from transpositions

A chord in an $n$-note equal temperament is a set of pitch classes in $\mathbb{Z}/n\mathbb{Z}$.
Its bipartite incidence graph joins each transposition to the pitches it contains. The cyclic
bi-Cayley isomorphism (BCI) property says that this graph determines the chord up to an affine
change of pitch classes.

The conjecture concerns orders $4m$ with $m$ odd and squarefree. The cases $m = 1$ and $m$ an odd
prime are known. The example at order 24 uses a pair of quarter-tone chords from the musical notes,
with C as pitch class 0 and one quarter tone per step.

* [Music Conjectures, cyclic BCI classification conjecture](https://github.com/remidebette/music-conjectures/blob/main/notes/problems/bci-note-clocks.md#the-conjecture-ours)
* [Music Conjectures, progress on the classification](https://github.com/remidebette/music-conjectures/blob/main/notes/problems/bci-2m-uniform-route.md#5-what-it-says-for-other-n)
* [Music Conjectures, musical examples](https://github.com/remidebette/music-conjectures/blob/main/notes/music-anchors/bci-note-clocks.md)
* [Dobson and Robson, *On the BCI problem*, Problem 2.13](https://arxiv.org/html/2411.07652v1#S2.Thmtheorem13)
-/

@[expose] public section

namespace ChordReconstruction

/-- The transposition-incidence graphs of `A` and `B` are isomorphic by relabeling the
transpositions and pitches separately. A pitch `x` belongs to the transposition `A + t`
exactly when `x - t ∈ A`. -/
def HasSameIncidence {n : ℕ} (A B : Finset (ZMod n)) : Prop :=
  ∃ f g : Equiv.Perm (ZMod n), ∀ t x, x - t ∈ A ↔ g x - f t ∈ B

/-- The chord `B` is the image of `A` under a unit multiplier followed by a transposition. -/
def IsAffineImage {n : ℕ} (A B : Finset (ZMod n)) : Prop :=
  ∃ u : (ZMod n)ˣ, ∃ t : ZMod n, A.image (fun x ↦ (u : ZMod n) * x + t) = B

/-- The cyclic BCI property holds at every order $4m$ with $m$ odd and squarefree. -/
@[category research open, AMS 5]
theorem chord_reconstruction_four_mul (m : ℕ) (hodd : Odd m) (hsq : Squarefree m)
    (A B : Finset (ZMod (4 * m))) (h : HasSameIncidence A B) : IsAffineImage A B := by
  sorry

/-- The first chord in the quarter-tone example. -/
def quarterToneA : Finset (ZMod 24) := {0, 1, 2, 13}

/-- The second chord in the quarter-tone example. -/
def quarterToneB : Finset (ZMod 24) := {0, 5, 7, 12}

private def parityShift (x : ZMod 24) : ZMod 24 :=
  if x.val % 2 = 1 then 6 else 0

private def relabelTranspositions : Equiv.Perm (ZMod 24) where
  toFun x := x + parityShift x
  invFun x := x - parityShift x
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def relabelPitches : Equiv.Perm (ZMod 24) :=
  relabelTranspositions.trans (Equiv.addRight 5)

/-- The two quarter-tone chords have isomorphic transposition-incidence graphs. -/
@[category test, AMS 5]
theorem quarterTone_sameIncidence : HasSameIncidence quarterToneA quarterToneB := by
  refine ⟨relabelTranspositions, relabelPitches, ?_⟩
  decide +kernel

/-- The two quarter-tone chords belong to distinct affine classes. -/
@[category test, AMS 5]
theorem quarterTone_not_affineImage : ¬ IsAffineImage quarterToneA quarterToneB := by
  have h : ∀ u t : ZMod 24, quarterToneA.image (fun x ↦ u * x + t) ≠ quarterToneB := by
    decide +kernel
  rintro ⟨u, t, heq⟩
  exact h (u : ZMod 24) t heq

end ChordReconstruction
