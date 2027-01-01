import Mathlib.Analysis.Real.Sqrt

/-!
Basic constants and the unrotated octagonal norm on ordered real pairs.
-/

namespace Oct.Lattice

noncomputable section

abbrev r : ℝ := Real.sqrt 2
abbrev q : ℝ := r - 1
abbrev u : ℝ := r / 2

def N (v : ℝ × ℝ) : ℝ := max |v.1| |v.2| + q * min |v.1| |v.2|

end
end Oct.Lattice
