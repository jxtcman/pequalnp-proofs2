import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68552

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.and, [17, 7]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40995783107 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_68552

theorem PEqualNP.Outside.L_meta_68552 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40995783107 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_68552.C0, PEqualNP.Outside.L_meta_68552.m0, PEqualNP.Outside.L_meta_68552.r0, by decide, PEqualNP.Outside.L_meta_68552.e0⟩
