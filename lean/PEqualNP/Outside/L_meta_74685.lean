import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74685

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [16, 17]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545711 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74685

theorem PEqualNP.Outside.L_meta_74685 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545711 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74685.C0, PEqualNP.Outside.L_meta_74685.m0, PEqualNP.Outside.L_meta_74685.r0, by decide, PEqualNP.Outside.L_meta_74685.e0⟩
