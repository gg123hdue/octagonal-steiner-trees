import OctRecoverFork
import OctOppositeFork

/-! At each junction, the principal ray has length one half and
the unique long ordinary edge goes to the paired junction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

open Oct.Model
def long (l : ℝ) := l*((1+r)/4)
theorem long_pos (h : 0 < l) : 0 < long l := by unfold long;exact mul_pos h (by linarith [r_lo])
theorem half_lt (h : 0 < l) : l/2 < long l := by
  unfold long;nlinarith only [h,r_lo]
theorem twice_long (h : 0 < l) : long (long l) < l/2 := by
  unfold long
  nlinarith only [h,mul_lt_mul_of_pos_left r_hi h,congrArg (fun t : ℝ => l*t) r_sq]
theorem long_inj : Function.Injective long :=
  fun _ _ e => mul_right_cancel₀ (by linarith [r_lo] : ((1+r)/4:ℝ) ≠ 0) e

structure Frame (a : Block) (x : Plane) (d f g : V) (k : ℝ) : Prop where
  point : hub a x
  geom : Fork d f g
  axis : Link a x (go x d (a.scale/2))
  rail : Link a x (go x f (long a.scale))
  arm : (go x g k,x) ∈ a.rods
  tip : Ordinary a (go x g k)
  kind : (k = a.scale/2 ∧ go x d (a.scale/2) ∈ a.sites) ∨
    (k = a.scale/4 ∧ hub a (go x d (a.scale/2)))
  cover : ∀ y, Link a x y → y=go x d (a.scale/2) ∨ y=go x f (long a.scale) ∨ y=go x g k

theorem Frame.pos (p : Frame a x d f g k) : 0 < k := by
  rcases p.kind with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> exact div_pos a.pos (by norm_num)
theorem Frame.low (p : Frame a x d f g k) : a.scale/4 ≤ k ∧ k ≤ a.scale/2 := by
  rcases p.kind with ⟨e,_⟩|⟨e,_⟩ <;> constructor <;> linarith [a.pos]
theorem Frame.base (p : Frame a x d f g k) : x ∈ part a := p.axis.here
theorem Frame.axisShot (p : Frame a x d f g k) (ma : a ∈ P) : Shot P x d (a.scale/2) :=
  ⟨_,ma,p.axis⟩
theorem Frame.railShot (p : Frame a x d f g k) (ma : a ∈ P) : Shot P x f (long a.scale) :=
  ⟨_,ma,p.rail⟩
theorem Frame.tipShot (p : Frame a x d f g k) (ma : a ∈ P) : Shot P x g k :=
  ⟨_,ma,.inr p.arm⟩

theorem site (a : Block) {z : Plane} (m : z ∈ Model.six) : a.place z ∈ a.sites :=
  mem_image.mpr ⟨_,check_terminals ▸ m,rfl⟩
theorem Ordinary.mark (p : Ordinary a x) : x ∈ a.sites := by
  rcases p with rfl|rfl|rfl|rfl <;> exact site _ (by simp [Model.six])

theorem copy_edge (a : Block) {i j : Plane} (e : (i,j) ∈ Model.arms) :
    (a.place i,a.place j) ∈ a.rods :=
  List.mem_map.mpr ⟨(i,j),check_arms ▸ e,rfl⟩

theorem direction (a : Block) (i j : Plane) (d : V) (k : ℝ) (e : j.pt-i.pt = k • d) :
    go (a.place i) (a.orient d) (a.scale*k) = a.place j := by
  symm;apply go_eq
  simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,← a.symmetry.sub,e,a.symmetry.scalar,mul_smul]

local macro "coord" : tactic => `(tactic|
  (ext <;> simp [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.b,Model.c,Model.w,u] <;>
    nlinarith only [r_sq]))

theorem view0 (a : Block) : Frame a (a.place J₀) (a.orient (0,-1)) (a.orient (-u,u))
    (a.orient (u,u)) (a.scale/2) := by
  have shape : Fork (a.orient (0,-1)) (a.orient (-u,u)) (a.orient (u,u)) :=
    fork_model a.symmetry
  have principal := direction a J₀ p₀ (0,-1) (1/2) (by coord)
  have diagonal := direction a J₀ J₁ (-u,u) ((1+r)/4) (by coord)
  have outer := direction a J₀ p₁ (u,u) (1/2) (by coord)
  rw [mul_one_div] at principal outer
  refine ⟨.inl rfl,shape,?_,?_,?_,?_,?_,?_⟩
  · rw [principal];exact .inr (copy_edge _ (by simp [Model.arms]))
  · rw [long,diagonal];exact .inl (copy_edge _ (by simp [Model.arms]))
  · rw [outer];exact copy_edge _ (by simp [Model.arms])
  · rw [outer];simp [Ordinary]
  · rw [principal];exact .inl ⟨rfl,site _ (by simp [Model.six])⟩
  rw [principal,long,diagonal,outer]
  exact fun _ e => hub_range tables.1 e

theorem view1 (a : Block) : Frame a (a.place J₁) (a.orient (-(0,-1))) (a.orient (-(-u,u)))
    (a.orient (-(u,u))) (a.scale/4) := by
  have shape : Fork (a.orient (-(0,-1))) (a.orient (-(-u,u))) (a.orient (-(u,u))) :=
    fork_model (a.symmetry.comp neg_move)
  have principal := direction a J₁ J₂ (-(0,-1)) (1/2) (by coord)
  have diagonal := direction a J₁ J₀ (-(-u,u)) ((1+r)/4) (by coord)
  have outer := direction a J₁ p₂ (-(u,u)) (1/4) (by coord)
  rw [mul_one_div] at principal outer
  refine ⟨.inr (.inl rfl),shape,?_,?_,?_,?_,?_,?_⟩
  · rw [principal];exact .inl (copy_edge _ (by simp [Model.arms]))
  · rw [long,diagonal];exact .inr (copy_edge _ (by simp [Model.arms]))
  · rw [outer];exact copy_edge _ (by simp [Model.arms])
  · rw [outer];simp [Ordinary]
  · rw [principal];exact .inr ⟨rfl,.inr (.inr (.inl rfl))⟩
  rw [principal,long,diagonal,outer]
  exact fun _ e => hub_range tables.2.1 e

theorem view2 (a : Block) : Frame a (a.place J₂) (a.orient (0,-1)) (a.orient (-u,u))
    (a.orient (u,u)) (a.scale/4) := by
  have shape : Fork (a.orient (0,-1)) (a.orient (-u,u)) (a.orient (u,u)) :=
    fork_model a.symmetry
  have principal := direction a J₂ J₁ (0,-1) (1/2) (by coord)
  have diagonal := direction a J₂ J₃ (-u,u) ((1+r)/4) (by coord)
  have outer := direction a J₂ p₃ (u,u) (1/4) (by coord)
  rw [mul_one_div] at principal outer
  refine ⟨.inr (.inr (.inl rfl)),shape,?_,?_,?_,?_,?_,?_⟩
  · rw [principal];exact .inr (copy_edge _ (by simp [Model.arms]))
  · rw [long,diagonal];exact .inl (copy_edge _ (by simp [Model.arms]))
  · rw [outer];exact copy_edge _ (by simp [Model.arms])
  · rw [outer];simp [Ordinary]
  · rw [principal];exact .inr ⟨rfl,.inr (.inl rfl)⟩
  rw [principal,long,diagonal,outer]
  exact fun _ e => hub_range tables.2.2.1 e

theorem view3 (a : Block) : Frame a (a.place J₃) (a.orient (-(0,-1))) (a.orient (-(-u,u)))
    (a.orient (-(u,u))) (a.scale/2) := by
  have shape : Fork (a.orient (-(0,-1))) (a.orient (-(-u,u))) (a.orient (-(u,u))) :=
    fork_model (a.symmetry.comp neg_move)
  have principal := direction a J₃ p₅ (-(0,-1)) (1/2) (by coord)
  have diagonal := direction a J₃ J₂ (-(-u,u)) ((1+r)/4) (by coord)
  have outer := direction a J₃ p₄ (-(u,u)) (1/2) (by coord)
  rw [mul_one_div] at principal outer
  refine ⟨.inr (.inr (.inr rfl)),shape,?_,?_,?_,?_,?_,?_⟩
  · rw [principal];exact .inr (copy_edge _ (by simp [Model.arms]))
  · rw [long,diagonal];exact .inr (copy_edge _ (by simp [Model.arms]))
  · rw [outer];exact copy_edge _ (by simp [Model.arms])
  · rw [outer];simp [Ordinary]
  · rw [principal];exact .inl ⟨rfl,site _ (by simp [Model.six])⟩
  rw [principal,long,diagonal,outer]
  exact fun _ e => hub_range tables.2.2.2 e

theorem hub.frame (j : hub a x) : ∃ d f g k, Frame a x d f g k := by
  rcases j with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,view0 a⟩
  · exact ⟨_,_,_,_,view1 a⟩
  · exact ⟨_,_,_,_,view2 a⟩
  · exact ⟨_,_,_,_,view3 a⟩

theorem Frame.beyond (m : Frame a x d f g k) :
    ∃ e v n, Frame a (go x f (long a.scale)) e (-f) v n := by
  have j := m.point
  have transfer {d' f' g' : V} {k' : ℝ} (p : Frame a x d' f' g' k') : f=f' := by
    rcases p.cover _ m.rail with q|q|q
    · exact False.elim ((half_lt a.pos).ne' (go_unique m.geom.nf p.geom.nd (long_pos a.pos) (half_pos a.pos) q).2)
    · exact (go_unique m.geom.nf p.geom.nf (long_pos a.pos) (long_pos a.pos) q).1
    exact False.elim ((p.low.2.trans_lt (half_lt a.pos)).ne'
      (go_unique m.geom.nf p.geom.ng (long_pos a.pos) p.pos q).2)
  rcases j with rfl|rfl|rfl|rfl
  · rw [transfer (view0 a)]
    have key := direction a J₀ J₁ (-u,u) ((1+r)/4) (by coord)
    rw [long,key,← a.symmetry.neg]
    exact ⟨_,_,_,view1 a⟩
  · rw [transfer (view1 a)]
    have key := direction a J₁ J₀ (-(-u,u)) ((1+r)/4) (by coord)
    rw [long,key,← a.symmetry.neg,neg_neg]
    exact ⟨_,_,_,view0 a⟩
  · rw [transfer (view2 a)]
    have key := direction a J₂ J₃ (-u,u) ((1+r)/4) (by coord)
    rw [long,key,← a.symmetry.neg]
    exact ⟨_,_,_,view3 a⟩
  · rw [transfer (view3 a)]
    have key := direction a J₃ J₂ (-(-u,u)) ((1+r)/4) (by coord)
    rw [long,key,← a.symmetry.neg,neg_neg]
    exact ⟨_,_,_,view2 a⟩

end Oct.Recover
#print axioms Oct.Recover.hub.frame
#print axioms Oct.Recover.Frame.beyond
