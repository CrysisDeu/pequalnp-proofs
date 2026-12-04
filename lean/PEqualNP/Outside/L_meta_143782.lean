import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143782 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072266711040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
