import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57981
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.or, [7, 7]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.and, [4, 9]⟩,
        ⟨GateOp.or, [3, 9]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [0, 13]⟩,
        ⟨GateOp.and, [11, 1]⟩,
        ⟨GateOp.or, [7, 2]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [17, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57981

theorem PEqualNP.Outside.L_meta_57981 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181679 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57981.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57981.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
