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

public import FormalConjectures.Arxiv.«1102.5727».CostasArray32

/-!
# A Costas array of order 33

Order $33$ is one of the smallest unresolved orders for the existence of a Costas array.

* K. Drakakis, [Open problems in Costas arrays](https://arxiv.org/abs/1102.5727),
  Sections 3.2.3 and 4.1, Problem 1.
* C. Dzoba, [Looking for Costas arrays of order 32 and 33](https://dzoba.com/blog/costas-arrays/),
  31 October 2026.
-/

@[expose] public section

namespace Arxiv.«1102.5727»

/-- Does a Costas array of order $33$ exist? -/
@[category research open, question, AMS 5 94]
theorem costas_array_33 : ∃ f : Equiv.Perm (Fin 33), IsCostas f := by
  sorry

end Arxiv.«1102.5727»
