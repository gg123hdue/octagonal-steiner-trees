import OctLatticeOrient

/-!
Consecutive entries in a linear fan, retaining the occurrence after relabelling.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

variable {V W : Type*} {x y z : V} {l : List V}

def Consec (l : List V) (a b : V) : Prop :=
  ∃ pre post, l = pre ++ a :: b :: post

theorem Consec.first (h : Consec l x y) : x ∈ l := by
  obtain ⟨p,q,rfl⟩ := h
  simp

theorem Consec.second (h : Consec l x y) : y ∈ l := by
  obtain ⟨p,q,rfl⟩ := h
  simp

theorem Consec.cons_iff :
    Consec (x::l) y z ↔ (x=y ∧ ∃ w, l=z::w) ∨ Consec l y z := by
  constructor
  · rintro ⟨(_|⟨a,p⟩),q,h⟩
    · exact Or.inl ⟨(List.cons.inj h).1,q,(List.cons.inj h).2⟩
    · exact Or.inr ⟨p,q,(List.cons.inj h).2⟩
  · rintro (⟨rfl,q,rfl⟩|⟨p,q,rfl⟩)
    · exact ⟨[],q,rfl⟩
    · exact ⟨x::p,q,rfl⟩

theorem Consec.reverse (h : Consec l y z) : Consec l.reverse z y := by
  obtain ⟨p,q,rfl⟩ := h
  exact ⟨q.reverse,p.reverse,by simp⟩

theorem Consec.reverse_iff : Consec l.reverse z y ↔ Consec l y z :=
  ⟨fun h => by simpa using h.reverse,Consec.reverse⟩

theorem Consec.snoc_iff :
    Consec (l ++ [x]) y z ↔ (x=z ∧ ∃ w, l=w++[y]) ∨ Consec l y z := by
  rw [← Consec.reverse_iff,List.reverse_append,List.reverse_singleton,List.singleton_append,
    Consec.cons_iff,Consec.reverse_iff]
  refine or_congr (and_congr_right fun _ => ?_) Iff.rfl
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w.reverse,by simpa using congrArg List.reverse h⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w.reverse,by simp⟩

theorem start_iff (h : l.Nodup) :
    (∃ w, l=x::w) ↔ x ∈ l ∧ ¬∃ y, Consec l y x := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨List.mem_cons_self,?_⟩
    rintro ⟨y,h'⟩
    apply (List.nodup_cons.mp h).1
    rcases Consec.cons_iff.mp h' with ⟨_,q,rfl⟩|k
    · exact List.mem_cons_self
    · exact k.second
  · rintro ⟨hx,hp⟩
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hx
    cases e : p.reverse with
    | nil =>
      have h₀ : p = [] := by simpa using congrArg List.reverse e
      exact ⟨q,by simp [h₀]⟩
    | cons y a =>
      have h₀ : p = a.reverse ++ [y] := by simpa using congrArg List.reverse e
      exact (hp ⟨y,a.reverse,q,by rw [h₀]; simp⟩).elim

theorem finish_iff (h : l.Nodup) :
    (∃ w, l=w++[x]) ↔ x ∈ l ∧ ¬∃ y, Consec l x y := by
  have he := start_iff (x:=x) (l:=l.reverse) (by simpa using h)
  simp only [List.mem_reverse,Consec.reverse_iff] at he
  rw [← he]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.reverse,by simp⟩
  · rintro ⟨w,hw⟩
    exact ⟨w.reverse,by simpa using congrArg List.reverse hw⟩

theorem Consec.map (h : Consec l x y) (f : V → W) :
    Consec (l.map f) (f x) (f y) := by
  obtain ⟨p,q,rfl⟩ := h
  exact ⟨p.map f,q.map f,by simp⟩

theorem Consec.lift {a b : W} {f : V → W} (h : Consec (l.map f) a b) :
    ∃ x y, Consec l x y ∧ f x = a ∧ f y = b := by
  induction l with
  | nil =>
    have := h.first
    simp at this
  | cons x l ih =>
    rw [List.map_cons,Consec.cons_iff] at h
    rcases h with ⟨e,q,g⟩|h
    · cases l with
      | nil => simp at g
      | cons y l =>
        exact ⟨x,y,⟨[],l,rfl⟩,e,(List.cons.inj g).1⟩
    · obtain ⟨u,v,hu,ha,hb⟩ := ih h
      exact ⟨u,v,Consec.cons_iff.mpr (Or.inr hu),ha,hb⟩

theorem Consec.pair_iff {a b : V} :
    Consec [a,b] x y ↔ a=x ∧ b=y := by
  simp [Consec.cons_iff,show ¬ Consec [] x y from fun h => by simpa using h.first]

end
end Oct.Lattice
