import OctFineAdvance
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof.Fine
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric


variable {X : Set Plane} {S : Finset Grid}

def active (X : Set Plane) (i : Grid) := ∃ x ∈ X,
  |row x-(i.1:ℝ)/2| ≤ 1/2 ∧ |col x-(i.2:ℝ)/2| ≤ 1/2

def tour (X : Set Plane) (C : Finset Grid) :=
  ∃ (S : Finset Grid) (P : List Block), Patch C S P ∧
    ∀ b ∈ P, ∃ i, b=atGrid i ∧ active X i

theorem twice_live (h : x ∈ X) (c : box x i) : active X (twice i) := by
  refine ⟨x,h,?_⟩
  simpa [twice,box] using c

theorem midpoint_live (h : x ∈ X) (a : box x i) (b : box x j) : active X (i+j) := by
  refine ⟨x,h,?_⟩
  simp only [box,abs_le,Prod.fst_add,Prod.snd_add,Int.cast_add] at a b ⊢
  constructor <;> constructor <;> linarith only [a,b]

theorem adjoin {S : Finset Grid} (h : Patch C S P)
    (mi : i ∈ C) (e : Adj i j) (out : j ∉ C) : ∃ T, Patch (insert j C) T ((P++[atGrid (i+j)])++[atGrid (twice j)]) := by
  have one : Adj (twice i) (i+j) := by
    simp only [Adj,twice,Prod.fst_add,Prod.snd_add] at e ⊢
    omega
  have two : Adj (i+j) (twice j) := by
    simp only [Adj,twice,Prod.fst_add,Prod.snd_add] at e ⊢
    omega
  obtain ⟨z,hz⟩ := joined_tiles one
  have joint : S ∩ tile (i+j) = {z} := by
    rw [← hz];ext u
    rw [mem_inter,mem_inter]
    refine ⟨fun ⟨m,v⟩ => ?_,fun ⟨m,t⟩ => ⟨h.rectangles (h.includes _ mi) m,t⟩⟩
    obtain ⟨j',present,hit⟩ := h.has_origin _ m
    rw [only_parent e mi out present hit v] at hit
    exact ⟨hit,v⟩
  obtain ⟨w,hw⟩ := joined_tiles two
  have joint' : (S ∪ tile (i+j)) ∩ tile (twice j) = {w} := by
    rw [← hw];ext u
    rw [mem_inter,mem_inter,mem_union]
    refine ⟨fun ⟨m,n⟩ => ⟨m.resolve_left ?_,n⟩,fun ⟨m,n⟩ => ⟨.inr m,n⟩⟩
    intro g
    obtain ⟨v,hv,hit⟩ := h.has_origin _ g
    exact misses_old out hv hit n
  refine ⟨_,(h.plan.join (patch_single _) joint).join (patch_single _) joint',?_,?_,?_⟩
  · intro k mk
    rcases mem_insert.mp mk with rfl|k0
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    exact List.mem_append_left _ (List.mem_append_left _ (h.includes _ k0))
  · intro b mb
    have inc : C ⊆ insert j C := subset_insert ..
    rcases List.mem_append.mp mb with m|m
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨v,eq,val⟩ := h.control _ m
        exact ⟨_,eq,val.mono inc⟩
      exact ⟨_,List.mem_singleton.mp m,i,inc mi,.inr ⟨j,mem_insert_self ..,e,rfl⟩⟩
    exact ⟨_,List.mem_singleton.mp m,j,mem_insert_self ..,.inl rfl⟩
  rw [card_insert_of_notMem out,List.length_append,List.length_append]
  simp only [List.length_cons,List.length_nil]
  have length0 := h.size
  omega


theorem initial (h : x ∈ X) : tour X {snap x} := by
  refine ⟨_,_,seed _,?_⟩
  intro b hb
  exact ⟨_,List.mem_singleton.mp hb,twice_live h (snap_fits x)⟩

theorem walk (H : tour X C) (mi : i ∈ C) (h : x ∈ X) (a : box x i) (b : box x j)
    (adj : Adj i j) : tour X (insert j C) := by
  by_cases present : j ∈ C
  · rwa [insert_eq_of_mem present]
  obtain ⟨S,P,g,c⟩ := H
  obtain ⟨T,t⟩ := adjoin g mi adj present
  refine ⟨T,_,t,?_⟩
  intro f mf
  rcases List.mem_append.mp mf with old|last
  · rcases List.mem_append.mp old with p|mid
    · exact c f p
    exact ⟨_,List.mem_singleton.mp mid,midpoint_live h a b⟩
  exact ⟨_,List.mem_singleton.mp last,twice_live h b⟩

def rest (x y : Plane) (c : ℝ) : Set Plane := Plane.segmentMap x y '' Set.Icc c 1

theorem rest_eq {c : ℝ} (h : c ∈ Set.Icc (0:ℝ) 1) (x y : Plane) :
    rest x y c = Plane.chords.join (Plane.segmentMap x y c) y := by
  have eq (t : ℝ) : Plane.segmentMap (Plane.segmentMap x y c) y t =
      Plane.segmentMap x y (c+t*(1-c)) := by
    apply Plane.ext
    ext <;> simp [Plane.segmentMap] <;> ring
  ext z
  rcases h with ⟨lo,hi⟩
  constructor
  · rintro ⟨u,⟨a,b⟩,rfl⟩
    rcases hi.eq_or_lt with one|lt
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [eq,zero_mul,add_zero,show c=u by linarith]⟩
    have pos := sub_pos.mpr lt
    refine ⟨(u-c)/(1-c),⟨div_nonneg (sub_nonneg.mpr a) pos.le,
      (div_le_one pos).mpr (by linarith)⟩,?_⟩
    rw [eq,div_mul_cancel₀ _ pos.ne',show c+(u-c)=u by ring]
  rintro ⟨t,⟨a,b⟩,rfl⟩
  refine ⟨c+t*(1-c),?_,(eq _).symm⟩
  constructor <;> linarith [mul_nonneg a (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hi)]

theorem rest_inside {c : ℝ} (h : c ∈ Set.Icc (0:ℝ) 1) (x y : Plane) :
    Plane.chords.join (Plane.segmentMap x y c) y ⊆ Plane.chords.join x y := by
  rw [← rest_eq h]
  rintro z ⟨t,⟨a,b⟩,rfl⟩
  exact ⟨t,⟨h.1.trans a,b⟩,rfl⟩

end Oct.GridProof.Fine
