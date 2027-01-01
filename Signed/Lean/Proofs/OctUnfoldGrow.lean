import OctUnfoldExtend

/-! The lift keeps a single chosen preimage at each original junction.
Later attachments preserve it even if more faces cover the same base point. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Lattice Oct.Smooth Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {T : Complex V} {p : V → Plane}
    {D B : Complex (Copy V)} {x y z : Plane} {a b c : Finset (Copy V)}

variable {P : List Plane} {K : List (Plane × Plane)}

structure Placed (T : Complex V) (p : V → Plane) (D : Complex (Copy V))
    (P : List Plane) (K : List (Plane × Plane)) (W : Plane → Finset (Copy V)) : Prop where
  sheet : Sheet T D
  site : ∀ x ∈ P, At T p D x (W x)
  edge : ∀ e ∈ K, Run T p D e.1 (W e.1) e.2 (W e.2)

theorem grow (g : TriMesh T) (emb : Embedded T p) (h : PlaneTree P K)
    (ds : P.Nodup) (loc : Marked.Located T p P K) :
    ∃ D W, Placed T p D P K W := by
  induction h with
  | root x =>
    obtain ⟨D,a,s,init⟩ := start g emb (loc.sites x (by simp))
    exact ⟨D,fun _ => a,s,by simpa using init,by simp⟩
  | @grow P K x prev hx y ih =>
    obtain ⟨fresh,ds⟩ := List.nodup_cons.mp ds
    obtain ⟨D,W,h⟩ := ih ds
      ⟨fun _ hz => loc.sites _ (List.mem_cons_of_mem _ hz),
       fun _ he => loc.segments _ (List.mem_cons_of_mem _ he),
       fun _ he => loc.clear _ (List.mem_cons_of_mem _ he)⟩
    obtain ⟨B,b,sub,s,nb,ed⟩ := extend g emb h.sheet (h.site x hx) (y:=y)
      ⟨loc.segments (x,y) List.mem_cons_self,loc.clear (x,y) List.mem_cons_self⟩
    have keep (v : Plane) (hv : v ∈ P) : Function.update W y b v = W v :=
      Function.update_of_ne (fun e : v = y => fresh (e ▸ hv)) _ _
    refine ⟨B,Function.update W y b,s,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · rw [Function.update_self];exact nb
      · rw [keep v hv];exact (h.site v hv).mono sub
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · simpa only [keep x hx,Function.update_self] using ed
      · obtain ⟨l,r⟩ := prev.endpoints _ he
        rw [keep _ l,keep _ r]
        exact (h.edge _ he).mono sub

end Oct.Unfold

#print axioms Oct.Unfold.grow
