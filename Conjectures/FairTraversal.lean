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
# Gillibert's Fair Traversal Conjecture

A finite connected vertex-transitive simple graph with at least two vertices admits a
collection of Hamiltonian paths that covers every edge equally often. Paths may repeat.

The Tonnetz example uses the 24 major and minor triads as vertices and the parallel,
leading-tone exchange, and relative transformations as edges. The musical reference
below describes an earlier certificate using transpositions and inversions.

* [Gillibert and GPT 6 Astra, *The Fair Traversal Conjecture*](https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex)
* [Musical interpretation of fair traversal](https://github.com/remidebette/music-conjectures/blob/main/notes/problems/gillibert-fair-traversal.md)
-/

@[expose] public section

namespace FairTraversal

/-- A Hamiltonian path visits each vertex exactly once and follows graph edges. -/
def IsHamiltonianPath {V : Type*} (G : SimpleGraph V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ ∀ v, v ∈ p

/-- The unordered edges between consecutive vertices of a path. -/
def pathEdges {V : Type*} (p : List V) : List (Sym2 V) :=
  List.zipWith (fun u v ↦ s(u, v)) p p.tail

/-- The number of paths in the collection that use an edge, counting repetitions
of a path in the collection. -/
def edgeUseCount {V : Type*} [DecidableEq V] (paths : List (List V)) (edge : Sym2 V) : ℕ :=
  paths.countP (fun p ↦ decide (edge ∈ pathEdges p))

/-- A fair traversal is a nonempty collection of Hamiltonian paths in which each
edge occurs in the same positive number of paths. -/
def HasFairTraversal {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ paths : List (List V), paths ≠ [] ∧ (∀ p ∈ paths, IsHamiltonianPath G p) ∧
    ∃ k : ℕ, 0 < k ∧ ∀ e ∈ G.edgeSet, edgeUseCount paths e = k

/-- Gillibert's Fair Traversal Conjecture for finite connected vertex-transitive
simple graphs with at least two vertices. -/
@[category research open, AMS 5]
theorem fair_traversal_conjecture {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) (hconn : G.Connected)
    (htrans : ∀ u v : V, ∃ f : G ≃g G, f u = v) : HasFairTraversal G := by
  sorry

/-- A triad given by its root pitch class and a Boolean that is true for minor triads. -/
abbrev TonnetzVertex := ZMod 12 × Bool

/-- Adjacency by the parallel, leading-tone exchange, or relative transformation. -/
def tonnetz : SimpleGraph TonnetzVertex :=
  SimpleGraph.fromRel fun u v ↦
    u.2 = false ∧ v.2 = true ∧ (v.1 - u.1 = 0 ∨ v.1 - u.1 = 4 ∨ v.1 - u.1 = 9)

private instance : DecidableRel tonnetz.Adj := fun u v ↦ by
  unfold tonnetz
  rw [SimpleGraph.fromRel_adj]
  infer_instance

/-- The twelve chromatic transpositions of each of three Hamiltonian paths.
Each row gives root pitch classes with C represented by zero. The first triad is major,
and subsequent triads alternate between minor and major. -/
def tonnetzPaths : List (List TonnetzVertex) :=
  let roots : List (List (ZMod 12)) :=
    [[0, 0, 8, 5, 5, 9, 9, 6, 6, 10, 1, 1, 4, 8, 11, 3, 3, 7, 10, 2, 2, 11, 7, 4],
     [0, 0, 8, 5, 5, 9, 9, 6, 6, 10, 1, 1, 4, 4, 7, 11, 2, 2, 10, 7, 3, 3, 11, 8],
     [0, 0, 3, 3, 11, 11, 2, 6, 6, 10, 1, 5, 8, 8, 4, 4, 7, 7, 10, 2, 5, 9, 9, 1]]
  roots.flatMap fun row ↦
    List.ofFn fun shift : Fin 12 ↦
      row.zipIdx.map fun (root, i) ↦ (root + (shift.val : ZMod 12), i % 2 == 1)

/-- The 36 paths in the certificate are Hamiltonian and use each Tonnetz edge 23 times. -/
@[category test, AMS 5]
theorem tonnetzPaths_spec :
    tonnetzPaths.length = 36 ∧ (∀ p ∈ tonnetzPaths, IsHamiltonianPath tonnetz p) ∧
      ∀ e ∈ tonnetz.edgeSet, edgeUseCount tonnetzPaths e = 23 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · rw [List.forall_mem_iff_get]
    unfold IsHamiltonianPath
    decide +kernel
  · rw [Sym2.forall]
    simp only [SimpleGraph.mem_edgeSet]
    decide +kernel

/-- The Tonnetz admits a fair traversal. -/
@[category test, AMS 5]
theorem tonnetz_hasFairTraversal : HasFairTraversal tonnetz := by
  obtain ⟨hlen, hpaths, hedges⟩ := tonnetzPaths_spec
  refine ⟨tonnetzPaths, ?_, hpaths, 23, by decide, hedges⟩
  intro hnil
  simp [hnil] at hlen

end FairTraversal
