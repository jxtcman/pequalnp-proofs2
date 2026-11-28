import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59239
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 2]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.and, [8, 4]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.or, [9, 11]⟩,
        ⟨GateOp.or, [3, 12]⟩,
        ⟨GateOp.or, [3, 10]⟩,
        ⟨GateOp.and, [9, 14]⟩,
        ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [1, 16]⟩,
        ⟨GateOp.and, [18, 13]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59239

theorem PEqualNP.Outside.L_meta_59239 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072188 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59239.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59239.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
