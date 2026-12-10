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

import FormalConjectures.ErdosProblems.«122»

/- Check the exported theorem against the explicit answer, without the answer elaborator. -/
example : {f : ℕ → ℕ | Erdos122.Erdos122Property f} =
    {f : ℕ → ℕ | ShiftedClustering.R f = ⊤} :=
  Erdos122.erdos_122

/- Fail elaboration if the main theorem ever acquires an extra axiom. -/
/-- info: 'Erdos122.erdos_122' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos122.erdos_122

/- Also print the checked list for the verification transcript. -/
#print axioms Erdos122.erdos_122
