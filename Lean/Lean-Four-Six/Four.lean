import Bound00
import Bound01
import Bound02
import Bound03
import Bound04
import Bound05
import Bound06
import Bound07
import Bound08
import Bound09
import Bound10
import Bound11
import Bound12
import Bound13
import Bound14
import Bound15
import Bound16
import Bound17
import Bound18
import Bound19
import Bound20
import Bound21
import Bound22
import Bound23
import Bound24
import Bound25
import Bound26
import Bound27
import Bound28
import Bound29
import Bound30
import Bound31
import Bound32
import Bound33
import Bound34
import Bound35
import Bound36
import Bound37
import Bound38
import Bound39
import Bound40
import Bound41
import Bound42
import Bound43
import Bound44
import Bound45
import Bound46
import Bound47
import Bound48
import Bound49
import Bound50
import Bound51
import Bound52
import Bound53
import Bound54
import Bound55
import Bound56
import Bound57
import Bound58
import Bound59
import Bound60
import Bound61
import Bound62
import Bound63

namespace Four
theorem allWords : Covered 0 32768 :=
  (merge (merge (merge (merge (merge (merge group0 group1) (merge group2 group3)) (merge (merge group4 group5) (merge group6 group7))) (merge (merge (merge group8 group9) (merge group10 group11)) (merge (merge group12 group13) (merge group14 group15)))) (merge (merge (merge (merge group16 group17) (merge group18 group19)) (merge (merge group20 group21) (merge group22 group23))) (merge (merge (merge group24 group25) (merge group26 group27)) (merge (merge group28 group29) (merge group30 group31))))) (merge (merge (merge (merge (merge group32 group33) (merge group34 group35)) (merge (merge group36 group37) (merge group38 group39))) (merge (merge (merge group40 group41) (merge group42 group43)) (merge (merge group44 group45) (merge group46 group47)))) (merge (merge (merge (merge group48 group49) (merge group50 group51)) (merge (merge group52 group53) (merge group54 group55))) (merge (merge (merge group56 group57) (merge group58 group59)) (merge (merge group60 group61) (merge group62 group63))))))

/-- For every normalized direction assignment, a set of six nonnegative
    weights passes the objective, vertex, edge and five dual-ball tests. -/
theorem four_supports (i j k l m : Fin 8) :
    ∃ w : Weights, admissible w = true ∧
      balanced i.val j.val k.val l.val m.val w = true := by
  let n := 4096*i.val + 512*j.val + 64*k.val + 8*l.val + m.val
  obtain ⟨w, hw⟩ := allWords n (Nat.zero_le _) (by unfold n; omega)
  have hi : n / 4096 % 8 = i.val := by unfold n; omega
  have hj : n / 512 % 8 = j.val := by unfold n; omega
  have hk : n / 64 % 8 = k.val := by unfold n; omega
  have hl : n / 8 % 8 = l.val := by unfold n; omega
  have hm : n % 8 = m.val := by unfold n; omega
  rw [test, Bool.and_eq_true, hi, hj, hk, hl, hm] at hw
  exact ⟨w, hw⟩

#print axioms four_supports
end Four
