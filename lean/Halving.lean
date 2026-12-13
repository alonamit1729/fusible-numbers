import Std
-- A comparison of the default tactic on the two pinned installations.
example (x y z : Rat) (h : x + y < 2*z) : (x + y)/2 < z := by grind
