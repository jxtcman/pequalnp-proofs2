import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59349
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 5]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [8, 3]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [7, 9]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [6, 11]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.or, [1, 13]⟩,
        ⟨GateOp.or, [17, 14]⟩,
        ⟨GateOp.and, [14, 17]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.and, [20, 18]⟩,
        ⟨GateOp.or, [5, 18]⟩,
        ⟨GateOp.and, [3, 16]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59349

theorem PEqualNP.Outside.L_meta_59349 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007034 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59349.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59349.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
