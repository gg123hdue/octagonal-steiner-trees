import OctRecoverMatch

/-! A local metric star in a length-minimal straight network. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace Oct.Proximity
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

local notation "Net" => List (Plane × Plane)
variable {K : Net} {e j : Plane × Plane}

def Inc (K : Net) (x y : Plane) := (x,y) ∈ K ∨ (y,x) ∈ K

theorem first_step (conn : Linked K x y) (ne : x ≠ y) :
    ∃ e ∈ K, (x=e.1 ∧ Linked (K.erase e) e.2 y) ∨ (x=e.2 ∧ Linked (K.erase e) e.1 y) := by
  let reach := fun v => v=x ∨ ∃ e ∈ K,
    (x=e.1 ∧ Linked (K.erase e) e.2 v) ∨ (x=e.2 ∧ Linked (K.erase e) e.1 v)
  have step (u v : Plane) (edge : Inc K u v) (past : reach u) : reach v := by
    by_cases hit : v=x
    · exact .inl hit
    right
    rcases past with rfl|⟨e,m,h⟩
    · rcases edge with e|e
      · exact ⟨(_,v),e,.inl ⟨rfl,fun _ _ => Iff.rfl⟩⟩
      exact ⟨(v,_),e,.inr ⟨rfl,fun _ _ => Iff.rfl⟩⟩
    have path : Linked (K.erase e) u v := by
      rcases edge with g|g
      · by_cases he : (u,v) = e
        · subst e
          rcases h with h|h
          · exact h.2.symm
          exact (hit h.1.symm).elim
        exact linked_edge ((List.mem_erase_of_ne he).mpr g)
      by_cases he : (v,u) = e
      · subst e
        rcases h with h|h
        · exact (hit h.1.symm).elim
        exact h.2.symm
      exact (linked_edge ((List.mem_erase_of_ne he).mpr g)).symm
    exact ⟨e,m,h.imp (fun c => ⟨c.1,c.2.trans path⟩) (fun c => ⟨c.1,c.2.trans path⟩)⟩
  have link := conn reach (fun e m => ⟨step _ _ (.inl m),step _ _ (.inr m)⟩)
  exact (link.mp (.inl rfl)).resolve_left ne.symm

theorem cheaper (h : Least dist s K) (m : e ∈ K) (link : Linked (K.erase e) e.2 y) :
    dist e.1 e.2 ≤ dist e.1 y := by
  have v := (h.perm (List.perm_cons_erase m)).substitute (L:=(e.1,y)::K.erase e)
    (fun _ i => List.mem_cons_of_mem _ i)
    ((linked_edge (x:=e.1) (y:=y) List.mem_cons_self).trans
      (link.symm.mono (fun _ i => List.mem_cons_of_mem _ i)))
  rw [weight_cons,weight_cons] at v
  exact le_of_add_le_add_right v

theorem shorter (h : Least dist s K) (m : e ∈ K) (link : Linked (K.erase e) e.1 y) :
    dist e.1 e.2 ≤ dist e.2 y := by
  have v := (h.perm (List.perm_cons_erase m)).substitute (L:=(y,e.2)::K.erase e)
    (fun _ i => List.mem_cons_of_mem _ i)
    ((link.mono (fun _ i => List.mem_cons_of_mem _ i)).trans
      (linked_edge (x:=y) (y:=e.2) List.mem_cons_self))
  rw [weight_cons,weight_cons] at v
  rw [dist_comm e.2 y]
  exact le_of_add_le_add_right v

theorem node_gap (h : Least dist s K) (conn : Linked K x y) (ne : x ≠ y) :
    ∃ b, Inc K x b ∧ dist x b ≤ dist x y := by
  obtain ⟨⟨i,j⟩,m,r⟩ := first_step conn ne
  change (x=i ∧ Linked (K.erase (i,j)) j y) ∨ (x=j ∧ Linked (K.erase (i,j)) i y) at r
  rcases r with ⟨rfl,l⟩|⟨rfl,l⟩
  · exact ⟨j,.inl m,cheaper (e:=(x,j)) h m l⟩
  exact ⟨i,.inr m,by rw [dist_comm];exact shorter (e:=(i,x)) h m l⟩

theorem subdivided_gap (h : Least dist s K) (m : e ∈ K)
    (pos : ∀ j ∈ K, 0 < dist j.1 j.2) (v : ∃ f ∈ K, x=f.1 ∨ x=f.2)
    (ne : x ≠ y) (hit : y ∈ Plane.chords.join e.1 e.2) :
    x=e.1 ∨ x=e.2 ∨ ∃ z, Inc K x z ∧ dist x z ≤ dist x y := by
  by_cases endpt : x=e.1 ∨ x=e.2
  · exact endpt.imp_right .inl
  let L := (e.1,y)::(y,e.2)::K.erase e
  have opt : Least dist s L := (h.perm (List.perm_cons_erase m)).subdivide (CutImage.along hit).le
  obtain ⟨f,mf,hf⟩ := v
  have ne' : f ≠ e := fun w => endpt (w ▸ hf)
  have mg : f ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne').mpr mf))
  obtain ⟨u,hu,lu⟩ := opt.support mg (pos _ mf)
  have vx : Linked L x u := by
    rcases hf with q|q
    · rw [q];exact lu
    rw [q];exact (linked_edge mg).symm.trans lu
  have vv : Linked L x y := by
    by_cases g : 0 < dist e.1 y
    · obtain ⟨w,hw,d⟩ := opt.support (e:=(e.1,y)) List.mem_cons_self g
      exact ((vx.trans (opt.covers _ hu _ hw)).trans d.symm).trans (linked_edge List.mem_cons_self)
    have jj : 0 < dist y e.2 := by linarith [pos e m,CutImage.along hit]
    obtain ⟨w,hw,d⟩ := opt.support (e:=(y,e.2)) (List.mem_cons_of_mem _ List.mem_cons_self) jj
    exact (vx.trans (opt.covers _ hu _ hw)).trans d.symm
  obtain ⟨z,zx,c⟩ := node_gap opt vv ne
  have keep (u : Plane × Plane) (uL : u ∈ L) (xu : u.1=x ∨ u.2=x) : u ∈ K := by
    rcases List.mem_cons.mp uL with rfl|uL
    · exact (endpt (.inl (xu.resolve_right ne.symm).symm)).elim
    rcases List.mem_cons.mp uL with rfl|uL
    · exact (endpt (.inr (xu.resolve_left ne.symm).symm)).elim
    exact List.mem_of_mem_erase uL
  exact .inr (.inr ⟨z,zx.imp (fun m => keep _ m (.inl rfl)) (fun m => keep _ m (.inr rfl)),c⟩)

end Oct.Proximity
#print axioms Oct.Proximity.node_gap
#print axioms Oct.Proximity.subdivided_gap
