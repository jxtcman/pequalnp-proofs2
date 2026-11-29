import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80332

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [17, 3]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.and, [16, 7]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.and, [18, 11]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [25, 8]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42791585255 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80332

theorem PEqualNP.Outside.L_meta_80332 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42791585255 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80332.C0, PEqualNP.Outside.L_meta_80332.m0, PEqualNP.Outside.L_meta_80332.r0, by decide, PEqualNP.Outside.L_meta_80332.e0⟩
