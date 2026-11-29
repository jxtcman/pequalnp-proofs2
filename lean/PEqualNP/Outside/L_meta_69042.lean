import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69042

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.and, [0, 18]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 280572286 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_69042

theorem PEqualNP.Outside.L_meta_69042 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 280572286 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69042.C0, PEqualNP.Outside.L_meta_69042.m0, PEqualNP.Outside.L_meta_69042.r0, by decide, PEqualNP.Outside.L_meta_69042.e0⟩
