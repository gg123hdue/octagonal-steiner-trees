import OctLatticeSupportJoint

/-!
A calibrated block cannot move its junctions while preserving its six tips and length.
The argument uses the three linear forms x, x-y and x+y in model coordinates.
-/

set_option autoImplicit false
namespace Oct.Lattice.Assembly
noncomputable section
open Marked Finset Motion.PlaneLift Sector Model
open scoped Classical
namespace Joint

/-- The endpoint term is the negative sum of the six inward loads on the tip motions. -/
theorem block_bound (a : Block) (p : Plane → V) :
    length p - length (original a) ≥ boundary a (fun x => p x - original a x) := by
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact (perturbation a p).1)

theorem fixed_boundary (a : Block) (p : Plane → V)
    (fixed : ∀ x ∈ Six.terminals, p x = original a x) : boundary a p = length (original a) := by
  rw [← original_equality,boundary,boundary]
  apply congrArg Neg.neg
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have t : e.src ∈ Six.terminals := by
    rw [← check_terminals]
    simp only [tips,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Model.six]
  rw [fixed _ t]

private theorem pinned (d : Plane → V) (tip : ∀ x ∈ Six.terminals, d x = 0)
    (parallel : ∀ e ∈ rods, ∃ k : ℝ, delta d e = k • (e.dst.pt - e.src.pt)) :
    ∀ j ∈ [J₀,J₁,J₂,J₃], d j = 0 := by
  have tips_zero (x : Plane) (h : x ∈ Model.six) : d x = 0 := tip x (check_terminals ▸ h)
  have vertical_fix {e : Rod} (h : e ∈ rods) (s : d e.src = 0)
      (v : e.dst.pt.1 = e.src.pt.1) : (d e.dst).1 = 0 := by
    obtain ⟨k,hk⟩ := parallel _ h
    simpa [delta,s,v] using congrArg Prod.fst hk
  have diagonal_fix {e : Rod} (h : e ∈ rods) (s : d e.src = 0)
      (v : e.dst.pt.1-e.src.pt.1 = e.dst.pt.2-e.src.pt.2) :
      (d e.dst).1 = (d e.dst).2 := by
    obtain ⟨k,hk⟩ := parallel _ h
    rw [delta,s,sub_zero] at hk
    rw [hk]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub,v]
  have transverse_fix {e : Rod} (h : e ∈ rods)
      (v : e.dst.pt.1+e.dst.pt.2 = e.src.pt.1+e.src.pt.2) :
      (d e.dst).1+(d e.dst).2 = (d e.src).1+(d e.src).2 := by
    obtain ⟨k,hk⟩ := parallel _ h
    have m := congrArg (fun x : V => x.1+x.2) hk
    simp only [delta,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at m
    linarith only [m,congrArg (fun s : ℝ => k*s) v]
  have north0 := vertical_fix (e:=⟨p₀,J₀,vertical⟩) (by simp [rods,tips])
    (tips_zero _ (by simp [Model.six])) rfl
  have north3 := vertical_fix (e:=⟨p₅,J₃,-vertical⟩) (by simp [rods,tips])
    (tips_zero _ (by simp [Model.six])) (by simp [p₅,J₃,J₂,J₁,J₀,Model.c,Model.b,Model.w];ring)
  have diag (x y : Plane) (f : V) (rod : (⟨x,y,f⟩ : Rod) ∈ rods) (m : x ∈ Model.six)
      (v : y.pt.1-x.pt.1 = y.pt.2-x.pt.2) : (d y).1 = (d y).2 :=
    diagonal_fix rod (tips_zero _ m) v
  have t₀ := diag p₁ J₀ southwest (by simp [rods,tips]) (by simp [Model.six])
    (by simp [p₁,J₀,Model.b])
  have t₁ := diag p₂ J₁ (-southwest) (by simp [rods,tips]) (by simp [Model.six])
    (by simp [p₂,J₁,J₀,Model.c,Model.w];ring)
  have t₂ := diag p₃ J₂ southwest (by simp [rods,tips]) (by simp [Model.six])
    (by simp [p₃,J₂,J₁,J₀,Model.b,Model.c,Model.w];ring)
  have t₃ := diag p₄ J₃ (-southwest) (by simp [rods,tips]) (by simp [Model.six])
    (by simp [p₄,J₃,J₂,J₁,J₀,Model.c,Model.w];ring)
  have k₁ := transverse_fix (e:=⟨J₀,J₁,-southeast⟩) (by simp [rods,tips])
    (by simp [J₁,J₀,Model.w];ring)
  have k₂ := transverse_fix (e:=⟨J₂,J₃,-southeast⟩) (by simp [rods,tips])
    (by simp [J₃,J₂,J₁,J₀,Model.w];ring)
  dsimp only at north0 north3 k₁ k₂
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> apply Prod.ext <;>
    simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith only [north0,north3,k₁,k₂,t₀,t₁,t₂,t₃]

theorem rigid_block (a : Block) (p : Plane → V)
    (fixed : ∀ x ∈ Six.terminals, p x = original a x) (eq : length p = length (original a)) :
    ∀ j ∈ [J₀,J₁,J₂,J₃], p j = original a j := by
  obtain ⟨G,m,left,right⟩ := a.symmetry.inverse
  let d := fun x : Plane => G (p x - original a x)
  have h := ray_equality a p ((fixed_boundary a p fixed).trans eq.symm)
  have zero : ∀ x ∈ Six.terminals, d x = 0 := by
    intro x hx
    rw [show d x = G (p x - original a x) by rfl,fixed x hx,sub_self,m.zero_eq]
  have parallel (e : Rod) (he : e ∈ rods) :
      ∃ k : ℝ, delta d e = k • (e.dst.pt - e.src.pt) := by
    obtain ⟨t,_,v⟩ := h e he
    have diff : delta (original a) e = a.scale • a.orient (e.dst.pt-e.src.pt) := by
      simp only [delta,original,Block.place,add_sub_add_left_eq_sub,← smul_sub,a.symmetry.sub]
    refine ⟨(t-1)*a.scale,?_⟩
    change G (p e.dst - original a e.dst) - G (p e.src - original a e.src) = _
    rw [← m.sub,sub_sub_sub_comm]
    change G (delta p e - delta (original a) e) = _
    have scale (x : V) : t • x - x = (t-1) • x := by rw [sub_smul,one_smul]
    rw [v,scale,diff,smul_smul,m.scalar,left _]
  intro j hj
  have r := pinned d zero parallel j hj
  exact sub_eq_zero.mp (right.injective (r.trans m.zero_eq.symm))

theorem rigid_junction (a : Block) (p : Plane → V)
    (fixed : ∀ x ∈ Six.terminals, p x = original a x) (eq : length p = length (original a))
    {j : Plane} (hj : j = J₀ ∨ j = J₁ ∨ j = J₂ ∨ j = J₃) : p j = original a j :=
  rigid_block a p fixed eq j (by simpa using hj)

end Joint
end
end Oct.Lattice.Assembly

#print axioms Oct.Lattice.Assembly.Joint.block_bound
#print axioms Oct.Lattice.Assembly.Joint.rigid_block
#print axioms Oct.Lattice.Assembly.Joint.rigid_junction
