import MarkedTrim

/-!
First entry into the leading triangle leaves an entire itinerary in the
tail, followed by cost at least the developed chord. No nested topological
separators or simple-path assumptions are needed.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D F : Complex V} {p : V → Plane}
  {q a b z : V} {d : ℝ}

theorem Route.enter {t : Finset V} (sub : D ⊆ insert t F) {x y : Point D}
    {l : List (Face D)} {c : ℝ} (h : Route (panel D) (develop D p) x y l c)
    (hx : x.val ∈ realization F) (hy : y.val ∈ simplex t) :
    ∃ w : Point F, w.val ∈ simplex t ∧ ∃ k e,
      Route (panel F) (develop F p) ⟨x.val,hx⟩ w k e ∧
      e + dist (develop F p w) (develop D p y) ≤ c := by
  induction h with
  | nil x =>
    let w : Point F := ⟨x.val,hx⟩
    refine ⟨w,hy,_,_,.nil _,?_⟩
    rw [same_development (x:=w) (y:=x) p rfl,dist_self,zero_add]
  | @step x r y l c i k m h ih =>
    let w : Point F := ⟨x.val,hx⟩
    have eq : develop F p w = develop D p x := same_development p rfl
    rcases mem_insert.mp (sub i.property) with e|u
    · have xt : x.val ∈ simplex t := by rw [← e];exact k
      refine ⟨w,xt,_,_,.nil _,?_⟩
      rw [zero_add,eq]
      exact (Route.step i k m h).chord
    · have hr : r.val ∈ realization F := ⟨_,u,m⟩
      obtain ⟨v,hv,l',e,s,j⟩ := ih hr hy
      let r' : Point F := ⟨r.val,hr⟩
      have er : develop F p r' = develop D p r := same_development p rfl
      have first := Route.one (x:=w) (y:=r') (face:=panel F) (dev:=develop F p)
        ⟨_,u⟩ k m
      refine ⟨v,hv,_,_,first.append s,?_⟩
      rw [eq,er,add_assoc]
      exact add_le_add le_rfl j

namespace Fan

theorem head (s : Fan p q F a b z d) : Ray F p q a b := by
  cases s with
  | one k => exact ⟨mem_singleton_self _,k⟩
  | more k _ _ _ => exact ⟨mem_insert_self _ _,k⟩

theorem terminal (s : Fan p q F a b z d) : z ∈ vertices F := by
  induction s with
  | one k => exact mem_vertices.mpr ⟨_,mem_singleton_self _,by simp [tri]⟩
  | more _ _ _ _ ih => exact vertex_mono (subset_insert _ _) ih

theorem start_point (s : Fan p q F a b z d) :
    dirac a ∈ realization F := dirac_hits a |>.mpr s.head.labels.2.1

theorem end_point (s : Fan p q F a b z d) : dirac z ∈ realization F :=
  (dirac_hits z).mpr s.terminal

theorem spoke (s : Fan p q F b z a d) {i : V} (fresh : i ∉ vertices F)
    {x : Point F} (hx : x.val ∈ simplex (tri q i b)) :
    ∃ t : ℝ, 0 ≤ t ∧ (develop F p x).pt - (p b).pt = t • ((p q).pt-(p b).pt) := by
  have ne := (turn_ne p s.head.area).1
  have hs : x.val ∈ simplex {q,b} := by
    have sub : ({q,b} : Finset V) ⊆ tri q i b := by rw [tri_tail,← tri_ends];exact subset_insert _ _
    refine simplex_restrict hx sub ?_
    intro k hk no
    have e : k=i := by simp only [tri,mem_insert,mem_singleton] at hk no;grind
    exact (simplex_point x).2.1 k (by rw [e];exact fresh)
  have inc : ({q,b} : Finset V) ⊆ vertices F :=
    insert_subset s.head.labels.1 (singleton_subset_iff.mpr s.head.labels.2.1)
  refine ⟨x.val q,hs.1 _,?_⟩
  rw [develop,← evaluate_subset p inc hs]
  have sum := hs.2.2
  simp [ne] at sum
  have eq : x.val b = 1-x.val q := by linarith
  simp [evaluate,ne,eq,sub_smul,smul_sub]
  abel

end Fan
end Oct.Marked
