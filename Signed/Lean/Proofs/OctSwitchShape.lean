import OctSwitchLower

/-! Completeness of the two templates among all unit blocks on this lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Oct.Switch
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset Oct.Direct Oct.Model
open scoped Classical

def Shape (S : Finset Grid) : Prop := ∃ x y, S = rect x y ∨ S = tilt x y

variable {a : Block} {k : ℕ} {P : List Block} {A : Assembly.Matrix}

theorem unit_scale (lay : Layout (terminals k) A P) (ma : a ∈ P) : a.scale = 1 := by
  have std := (plan_pattern (List.replicate k false)).packet
  rw [List.length_replicate] at std
  have sub := sites_in_layout lay ma
  have ne : a.place p₀ ≠ a.place p₁ := a.inj.ne (by intro e;have h := d01;rw [e,dist_self] at h;norm_num at h)
  exact (lay.local_level ma a.mark0 a.mark1 ne).symm.trans
    ((std.levels (sub a.mark0) (sub a.mark1)).trans (ite_eq_right ne))

theorem rays (a : Block) (sc : a.scale = 1) (sub : a.sites ⊆ terminals k)
    (z : Plane) (hz : z ∈ Six.terminals) (d : dist p₀ z = 1) :
    ∃ i : Grid, a.orient z.pt = vector i ∧
      (i = (1,0) ∨ i = (-1,0) ∨ i = (0,1) ∨ i = (0,-1) ∨ i = (-1,1) ∨ i = (1,-1)) := by
  obtain ⟨i,_,e⟩ := mem_image.mp (sub a.mark0)
  obtain ⟨j,_,h⟩ := mem_image.mp (sub (mem_image_of_mem _ hz))
  have w : a.orient z.pt = vector (j-i) := by
    have v := congrArg Plane.pt h
    have u := congrArg Plane.pt e
    simp only [Block.place,p₀,a.symmetry.zero_eq,sc,one_smul,add_zero,pt] at u v
    rw [difference,u,v,add_sub_cancel_left]
  have price := a.lengths p₀ z
  rw [sc,d,← e,← h,dist_comm,distance,one_mul] at price
  exact ⟨_,w,short_list _ price.le (by intro bad;rw [bad] at price;simp [vector] at price)⟩

theorem horizontal (a : Block) (sc : a.scale = 1) (sub : a.sites ⊆ terminals k) :
    a.orient Model.b = Model.b ∨ a.orient Model.b = -Model.b := by
  obtain ⟨i,e,cases⟩ := rays a sc sub p₁ (by rw [← check_terminals];simp [Model.six]) d01
  change a.orient Model.b = _ at e
  have m := a.symmetry.euclidean Model.b
  rw [e] at m
  rw [e]
  rcases cases with h|h|h|h|h|h <;> rw [h] at m ⊢
  · left;simp [vector]
  · right;simp [vector]
  all_goals norm_num [sqLen,vector,Model.b,Model.c] at m;linarith only [m,r_sq,r_lo,r_hi]

theorem second_ray (a : Block) (sc : a.scale = 1) (sub : a.sites ⊆ terminals k)
    (east : a.orient Model.b = Model.b) :
    a.orient Model.c = Model.c ∨ a.orient Model.c = Model.b - Model.c := by
  obtain ⟨i,e,cases⟩ := rays a sc sub p₂ (by rw [← check_terminals];simp [Model.six]) d02
  change a.orient Model.c = _ at e
  have m := a.symmetry.euclidean Model.c
  have n := a.symmetry.euclidean (Model.c - Model.b)
  rw [a.symmetry.sub,e,east] at n
  rw [e] at m ⊢
  rcases cases with h|h|h|h|h|h <;> rw [h] at n m ⊢
  · norm_num [sqLen,vector,Model.b,Model.c] at m;linarith only [m,r_sq,r_lo,r_hi]
  · norm_num [sqLen,vector,Model.b,Model.c] at m;linarith only [m,r_sq,r_lo,r_hi]
  · left;simp [vector]
  · norm_num [sqLen,vector,Model.b,Model.c] at n;linarith only [n,r_sq,r_lo,r_hi]
  · norm_num [sqLen,vector,Model.b,Model.c] at n;linarith only [n,r_sq,r_lo,r_hi]
  right;simp [vector,sub_eq_add_neg]

theorem east_shape (a : Block) (sc : a.scale = 1) (sub : a.sites ⊆ terminals k)
    (east : a.orient Model.b = Model.b) :
    ∃ U : Finset Grid, Shape U ∧ a.sites = U.image pt := by
  obtain ⟨⟨x,y⟩,_,e⟩ := mem_image.mp (sub a.mark0)
  have base : a.base = vector (x,y) := by
    simpa [Block.place,p₀,a.symmetry.zero_eq,pt] using congrArg Plane.pt e.symm
  rcases second_ray a sc sub east with right|left
  · refine ⟨_,⟨x,y,.inl rfl⟩,?_⟩
    have eq : a.place = (I x y).place := by
      apply Block.agree (show a.scale = (I x y).scale from sc)
      all_goals apply Plane.ext;simp [Block.place,sc,base,I,shift,p₀,p₁,p₅,a.symmetry.add_eq,
        a.symmetry.zero_eq,east,right]
    rw [Block.sites,eq];exact I_sites _ _
  refine ⟨_,⟨x+2,y-2,.inr rfl⟩,?_⟩
  have put (i j : ℤ) (z : Plane) (v : z.pt = vector (i,j)) :
      a.place z = pt (x+i+j,y-j) := by
    apply Plane.ext
    simp only [Block.place,sc,one_smul,base,v,pt,vector,a.symmetry.add_eq,a.symmetry.scalar,
      east,left,Int.cast_add,Int.cast_sub]
    module
  have h0 := put 0 0 Model.p₀ (by simp [Model.p₀,vector])
  have h1 := put 1 0 Model.p₁ (by simp [Model.p₁,vector])
  have h2 := put 0 1 Model.p₂ (by simp [Model.p₂,vector])
  have h3 := put 1 1 Model.p₃ (by simp [Model.p₃,vector,add_comm])
  have h4 := put 0 2 Model.p₄ (by simp [Model.p₄,vector,two_smul])
  have h5 := put 1 2 Model.p₅ (by simp [Model.p₅,vector,two_smul,add_comm])
  simp only [Block.sites,← Model.check_terminals,Model.six,image_insert,image_singleton,
    h0,h1,h2,h3,h4,h5,tilt,add_zero,sub_zero]
  ext z
  simp only [mem_insert,mem_singleton]
  grind

theorem grid_shape (lay : Layout (terminals k) A P) (ma : a ∈ P) :
    ∃ U : Finset Grid, Shape U ∧ a.sites = U.image pt := by
  have sc := unit_scale lay ma
  have sub := sites_in_layout lay ma
  rcases horizontal a sc sub with east|west
  · exact east_shape a sc sub east
  rw [← a.opposite_sites] at sub ⊢
  exact east_shape _ sc sub (by simp [Block.opposite,west])

end Oct.Switch

#print axioms Oct.Switch.grid_shape
