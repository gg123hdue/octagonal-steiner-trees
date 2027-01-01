import OctFillLoopSpikes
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

namespace Loop
open Oct.Example

theorem acute {w : Plane} (mw : w∈Model.six) :
    ∃ F : V→V, Move F ∧ ∀ v∈({p₁,p₂}:Finset Plane), ∃ i∈Model.six, i.pt-w.pt=F v.pt := by
  let T (x : V) := cw (-x.1,x.2)
  have mt : Move T := cw_move.comp flipX_move
  have f : T Model.b=Model.b := by ext <;> simp [T,cw,Model.b,u] <;> linarith only [r_sq]
  have g : T Model.c=Model.b-Model.c := by ext <;> simp [T,cw,Model.b,Model.c,u] <;> linarith only [r_sq]
  have complement {i : Plane} (hi : i ∈ Model.six) :
      ∃ j∈Model.six,j.pt=p₅.pt-i.pt := by
    simp only [Model.six,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨p₅,by simp [Model.six],by simp [p₅,p₀]⟩
    · exact ⟨p₄,by simp [Model.six],by simp [p₅,p₁,p₄]⟩
    · exact ⟨p₃,by simp [Model.six],by simp [p₃,p₂,p₅];abel⟩
    · exact ⟨p₂,by simp [Model.six],by simp [p₃,p₂,p₅]⟩
    · exact ⟨p₁,by simp [Model.six],by simp [p₁,p₄,p₅]⟩
    exact ⟨p₀,by simp [Model.six],by simp [p₀]⟩
  have can (v : Plane) (m : v ∈ Model.six) :
      ∃ F : V→V, Move F ∧ ∀ a∈({p₁,p₂}:Finset Plane), ∃ i∈Model.six, i.pt-v.pt=F a.pt := by
    simp only [Model.six,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨_,.base,?_⟩
      intro i hi;exact ⟨i,by simp at hi;rcases hi with rfl|rfl <;> simp [Model.six],by simp [p₀]⟩
    · refine ⟨_,neg_move.comp mt,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨p₀,by simp [Model.six],by change _= -T Model.b;rw [f];simp [p₀,p₁]⟩
      obtain rfl := mem_singleton.mp h
      exact ⟨p₂,by simp [Model.six],by change _= -T Model.c;rw [g,neg_sub];rfl⟩
    · refine ⟨_,mt,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨p₃,by simp [Model.six],by change _=T Model.b;rw [f];simp [p₃,p₂]⟩
      obtain rfl := mem_singleton.mp h
      exact ⟨p₁,by simp [Model.six],g.symm⟩
    · refine ⟨_,neg_move.comp mt,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨p₂,by simp [Model.six],by change _= -T Model.b;rw [f];simp [p₂,p₃]⟩
      obtain rfl := mem_singleton.mp h
      exact ⟨p₄,by simp [Model.six],by change _= -T Model.c;rw [g,neg_sub];simp [p₃,p₄]⟩
    · refine ⟨_,mt,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨p₅,by simp [Model.six],by change _=T Model.b;rw [f];simp [p₅,p₄]⟩
      obtain rfl := mem_singleton.mp h
      exact ⟨p₃,by simp [Model.six],by change _=T Model.c;rw [g];simp [p₃,p₄]⟩
    refine ⟨_,neg_move,?_⟩
    intro i hi
    obtain ⟨j,hj,e⟩ := complement (i:=i) (by simp at hi;rcases hi with rfl|rfl <;> simp [Model.six])
    exact ⟨_,hj,by rw [e];simp⟩
  exact can w mw

theorem tiny {v w : V} (level1 : N v=1) (hit : N (v+(1/8:ℝ) • w)<1)
    (pos : 0<k) (bound : k≤1/8) : N (v+k • w)<1 := by
  have coords : v+k • w=(1-8*k) • v + (8*k) • (v+(1/8:ℝ) • w) := by module
  rw [coords]
  apply lt_of_le_of_lt (N_add_le ..)
  rw [N_smul,N_smul,abs_of_nonneg (by linarith : 0≤1-8*k),abs_of_pos (by positivity : 0<8*k),level1]
  linarith only [mul_lt_mul_of_pos_left hit (show 0<8*k by positivity)]

theorem collision (h : a.scale ≤ 1/8) (mx : x∈a.sites) {y z : Example.Pair}
    {v : Example.Pair} (eq : x=point16 v) (one : unitPair (v-y)) (two : unitPair (v-z)) (pair : snag (v-y) (v-z)) :
    ∃ i∈a.sites, dist i (point16 y)<1 ∧ unitPair (v-y) ∨ dist i (point16 z)<1 ∧ unitPair (v-z) := by
  obtain ⟨w,mw,rfl⟩ := mem_image.mp mx
  rw [← check_terminals] at mw
  obtain ⟨H,mH,pick⟩ := acute mw
  obtain ⟨G,mg,iv,_⟩ := (a.symmetry.comp mH).inverse
  obtain ⟨t,mt,vv⟩ := snag_ok mg pair
  obtain ⟨i,mi,old⟩ := pick t mt
  refine ⟨_,site a mi,?_⟩
  have pass (u : Example.Pair) (unit : unitPair (v-u))
      (risk : N (G ((1/16:ℝ) • Example.readV (v-u))+(1/8:ℝ) • t.pt)<1) :
      dist (a.place i) (point16 u)<1 := by
    have tight := unit_dist unit
    have step := tiny (v:=G ((1/16:ℝ) • Example.readV (v-u)))
      (by rw [mg.norm,N_smul,abs_of_pos (by norm_num)];exact (gap16 v u).symm.trans tight) risk a.pos h
    rw [Plane.dist_def,← mg.norm,← sub_add_sub_cancel (a.place i).pt (a.place w).pt (point16 u).pt,
      add_comm,mg.add_eq,placed_diff,old,mg.scalar,iv,eq]
    change N (G ((1/16:ℝ) • Example.readV v - (1/16:ℝ) • Example.readV u) + a.scale • t.pt)<1
    rw [← smul_sub,← Example.read_sub]
    exact step
  rcases vv with l|r
  · exact .inl ⟨pass y (by assumption) l,by assumption⟩
  exact .inr ⟨pass z (by assumption) r,by assumption⟩

end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.acute
