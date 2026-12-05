import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13871298786397044928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
