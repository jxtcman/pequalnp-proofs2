import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80958

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.or, [18, 10]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [5, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63395391817 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80958

theorem PEqualNP.Outside.L_meta_80958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63395391817 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80958.C0, PEqualNP.Outside.L_meta_80958.m0, PEqualNP.Outside.L_meta_80958.r0, by decide, PEqualNP.Outside.L_meta_80958.e0⟩
