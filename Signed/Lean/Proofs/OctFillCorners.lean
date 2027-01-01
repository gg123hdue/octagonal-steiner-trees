import OctFillHull
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}


def corners (a : Block) : Finset Plane := {a.place p₀,a.place p₁,a.place p₄,a.place p₅}

def middle (a : Block) (z : Plane) : Prop := z=a.place p₂ ∨ z=a.place p₃

theorem corner_sites : corners a ⊆ a.sites := by
  intro w hw
  simp only [corners,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> exact site _ (by simp [Model.six])

theorem middle_or_corner (hz : z ∈ a.sites) : middle a z ∨ z ∈ corners a := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [← check_terminals] at hp
  simp only [Model.six,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [middle,corners]

theorem small_corners (a : Block) : (corners a).card ≤ 4 := by
  unfold corners
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

def reach (F : V → V) (c : Finset Plane) (x : Plane) :=
  ∃ y ∈ c, (F x.pt).1 ≤ (F y.pt).1

theorem endpoints {u v : Plane} (hf : Move F) (mid : x.pt-u.pt = v.pt-x.pt)
    {c : Finset Plane} (hu : u ∈ c) (hv : v ∈ c) : reach F c x := by
  have eq := congrArg (fun y => y.1) (congrArg F mid)
  rw [hf.sub,hf.sub,Prod.fst_sub,Prod.fst_sub] at eq
  rcases le_total (F x.pt).1 (F u.pt).1 with h | h
  · exact ⟨u,hu,h⟩
  exact ⟨v,hv,by linarith only [eq,h]⟩

theorem placed_diff (a : Block) (x y : Plane) :
    (a.place x).pt-(a.place y).pt = a.scale • a.orient (x.pt-y.pt) := by
  simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,a.symmetry.sub]

theorem cover_corners (hf : Move F) (hx : x∈a.sites) : reach F (corners a) x := by
  rcases middle_or_corner hx with mid|tip
  · rcases mid with rfl|rfl
    · apply endpoints (u:=a.place p₀) (v:=a.place p₄) hf _ (by simp [corners]) (by simp [corners])
      rw [placed_diff,placed_diff];simp [p₀,p₂,p₄]
    apply endpoints (u:=a.place p₁) (v:=a.place p₅) hf _ (by simp [corners]) (by simp [corners])
    rw [placed_diff,placed_diff];simp [p₁,p₃,p₅]
  exact ⟨_,tip,le_rfl⟩

theorem representatives {c : Finset Plane} (alive : s.Nonempty)
    (inc : c ⊆ s) (proj : ∀ i : Fin 8, ∀ x∈s, reach (spin i.val) c x)
    (small : c.card < 8) : Outlet s := by
  apply narrow _ small
  intro i
  obtain ⟨x,mx,hi⟩ := s.exists_max_image (fun y => (spin i.val y.pt).1) alive
  obtain ⟨y,my,e⟩ := proj i x mx
  exact ⟨y,my,inc my,fun z hz => (hi z hz).trans e⟩

theorem block_outlet (a : Block) : Outlet a.sites := by
  apply representatives ⟨_,site _ (show p₀ ∈ Model.six by simp [Model.six])⟩ corner_sites
  · exact fun i x hx => cover_corners (spin_move i.val) hx
  exact lt_of_le_of_lt (small_corners _) (by decide)

end Oct.Fill
#print axioms Oct.Fill.block_outlet
