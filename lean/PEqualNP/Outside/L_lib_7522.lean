import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7522 : (∀ (R : Type) [CommRing R],
  let nextV : ZMod 6 → Bool → ZMod 6 := fun v dir => if dir then v + 1 else v - 1
  let H : Bool → Matrix (ZMod 3 × (ZMod 6 × Bool)) (ZMod 3 × (ZMod 6 × Bool)) R :=
    fun twist x y =>
      let w := nextV x.2.1 x.2.2
      let j : ZMod 3 := if twist then
        (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
      if y = (j, (w, x.2.2)) then 1 else 0
  (Matrix.trace ((H false) ^ 3), Matrix.trace ((H true) ^ 3)) = (0, 0)) := by
  intro R _ nextV H
  let Hn : Bool → Matrix (ZMod 3 × (ZMod 6 × Bool)) (ZMod 3 × (ZMod 6 × Bool)) ℕ :=
    fun twist => Matrix.of fun x y =>
      let w := nextV x.2.1 x.2.2
      let j : ZMod 3 := if twist then
        (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
      if y = (j, (w, x.2.2)) then 1 else 0
  have hmap : ∀ b, H b = (Nat.castRingHom R).mapMatrix (Hn b) := by
    intro b
    ext x y
    simp only [H, Hn, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have t0 : Matrix.trace (Hn false ^ 3) = 0 := by decide +kernel
  have t1 : Matrix.trace (Hn true ^ 3) = 0 := by decide +kernel
  have tr : ∀ b, Matrix.trace (H b ^ 3) = ((Matrix.trace (Hn b ^ 3) : ℕ) : R) := by
    intro b
    rw [hmap, ← map_pow]
    exact (AddMonoidHom.map_trace (Nat.castRingHom R : ℕ →+ R) (Hn b ^ 3)).symm
  rw [tr, tr, t0, t1]
  simp
