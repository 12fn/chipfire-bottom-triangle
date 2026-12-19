import Mathlib
import ChipFireCore
import ChipFireModel
import ChipFire
/-! Sanity checks of the definitions against the paper's Figure 4 (n = 4). The `#eval`s are tests, not proofs;
the `example`s are kernel-checked. -/
open ChipFire

-- rows 0..10 of F_4, as printed in Figure 4 of the paper (row 10 is zero)
#eval (List.range 11).map (fun i => (List.range (i + 1)).map (fun x => F 4 x (i - x)) |>.filter (· ≠ 0))
#eval (List.range 12).map (rowLen 4)
#eval (List.range 18).map (rowLen 5)

example : F 4 2 0 = 4 ∧ F 4 1 1 = 8 ∧ F 4 0 2 = 4 := by
  simp [F]
example : F 4 2 1 = 6 := by simp [F]
