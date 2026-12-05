import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163368 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657973812820720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
