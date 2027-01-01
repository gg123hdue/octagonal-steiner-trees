import OctLatticeSecants

/-!
The cyclic order of three disjoint polygonal arcs from a common center.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind

variable {o a b c : Vec}

structure Branch (o a : Vec) where
  next : Vec
  tail : List Edge
  path : Chain next a tail

namespace Branch

def all (x : Branch o a) := (o,x.next)::x.tail
def ray (x : Branch o a) := x.next - o

theorem chain (x : Branch o a) : Chain o a x.all := .cons x.path

structure Free (x : Branch o a) (y : Branch o b) : Prop where
  start : OpenTurn (-x.ray) y.ray
  tail : Separate x.tail y.all
  front : Separate [(o,x.next)] y.tail
  atLeft : Visible a y.all
  atRight : Visible b x.all

theorem secant_entry (i j p : Vec) (h : OpenTurn (-(i-p)) (j-p)) :
    count (-(i-p)) (j-p) = see i (p,j) - see j (p,i) := by
  rw [← split_sum h,neg_sub,show p-i+(j-p)=j-i by abel]
  change _ = count (p-i) (j-i) - count (p-j) (i-j)
  rw [see_reverse p i j,antisymm (j-i) (j-p)]
  ring

theorem Free.identity {x : Branch o a} {y : Branch o b} (h : Free x y) :
    count (-x.ray) y.ray = count (o-a) (b-a) - count (o-b) (a-b) +
      view o x.tail - view o y.tail := by
  have e := x.path.grid y.chain h.tail
  have f := (Chain.cons (a:=o) (Chain.nil x.next)).grid y.path h.front
  rw [y.chain.visible h.atLeft] at e
  have g := x.chain.visible h.atRight
  rw [ray,ray,secant_entry _ _ _ h.start]
  simp only [all,view,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at e f g ⊢
  omega

end Branch

def Front (p a b c : Vec) : Prop :=
  ∃ t : Vec, 0 < det t (p-a) ∧ 0 < det t (b-a) ∧ 0 < det t (c-a)

theorem Front.reduce (h : Front o a b c) :
    count (o-a) (b-a) - count (o-a) (c-a) = count (c-a) (b-a) := by
  obtain ⟨_,x,y,z⟩ := h
  rw [semicircle x y,semicircle x z,semicircle z y]
  ring

variable {x : Branch o a} {y : Branch o b} {z : Branch o c}

theorem center (h : Branch.Free (o:=o) (a:=a) (b:=b) x y)
    (k : Branch.Free y (z : Branch o c)) (m : Branch.Free z x)
    (u : Front o a b c) (v : Front o b c a) (w : Front o c a b) :
    count (-x.ray) y.ray + count (-y.ray) z.ray + count (-z.ray) x.ray =
      count (c-a) (b-a) + count (a-b) (c-b) + count (b-c) (a-c) := by
  rw [h.identity,k.identity,m.identity,← u.reduce,← v.reduce,← w.reduce]
  ring

def orient (a b c : Vec) := count (-a) b + count (-b) c + count (-c) a

theorem orient_pos {a b c : Vec} (ab : 0 < det a b) (bc : 0 < det b c)
    (ca : 0 < det c a) : orient a b c = -1 := by
  rw [orient,count_opposite ab,count_opposite bc,count_opposite ca]
  have := circle ab bc ca
  omega

theorem oriented_triangle (h : 0 < det (b-a) (c-a)) :
    count (c-a) (b-a) + count (a-b) (c-b) + count (b-c) (a-c) = -1 := by
  have g := orient_pos (a:=b-a) (b:=c-b) (c:=a-c)
    (by unfold det at *; simp at *; linarith)
    (by unfold det at *; simp at *; linarith)
    (by unfold det at *; simp at *; linarith)
  simp only [orient,neg_sub] at g
  omega

theorem oriented_ends (h : Branch.Free x y) (k : Branch.Free y z) (m : Branch.Free z x)
    (u : Front o a b c) (v : Front o b c a) (w : Front o c a b)
    (localDir : orient x.ray y.ray z.ray = -1)
    (ne : det (b-a) (c-a) ≠ 0) : 0 < det (b-a) (c-a) := by
  have e := center h k m u v w
  by_contra! hx
  have ht := oriented_triangle (a:=a) (b:=c) (c:=b) (by rw [det_rev]; exact neg_pos.mpr (lt_of_le_of_ne hx ne))
  rw [antisymm (c-a) (b-a),antisymm (b-c) (a-c),antisymm (a-b) (c-b)] at ht
  unfold orient at localDir
  omega

end Wind

end
end Oct.Lattice
