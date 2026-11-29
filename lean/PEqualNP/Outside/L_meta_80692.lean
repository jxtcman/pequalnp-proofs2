import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80692

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.and, [19, 6]⟩, ⟨GateOp.and, [18, 8]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.and, [17, 10]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.or, [21, 7]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46964243935 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80692

theorem PEqualNP.Outside.L_meta_80692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46964243935 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80692.C0, PEqualNP.Outside.L_meta_80692.m0, PEqualNP.Outside.L_meta_80692.r0, by decide, PEqualNP.Outside.L_meta_80692.e0⟩
