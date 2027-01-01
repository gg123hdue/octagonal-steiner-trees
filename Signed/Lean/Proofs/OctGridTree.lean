import OctSwitchPieces
import OctProximitySharpLocal
import OctNearDiameter
/-! A tree of selected centres on the doubled square grid. Each step
adds two blocks. The parity test avoids any unintended contact. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}


def start (i : Grid) : Grid := (i.1+i.2,2*(i.1-i.2))
def tile (i : Grid) := rect (start i).1 (start i).2
def atGrid (i : Grid) := shift (start i)
def twice (i : Grid) : Grid := (2*i.1,2*i.2)
def Adj (i j : Grid) : Prop :=
  (i.1=j.1 ∧ (i.2=j.2+1 ∨ j.2=i.2+1)) ∨
    (i.2=j.2 ∧ (i.1=j.1+1 ∨ j.1=i.1+1))

theorem Adj.flip (h : Adj i j) : Adj j i := by unfold Adj at *;omega

theorem tile_coord (z i : Grid) :
    z ∈ tile i ↔ (i.1+i.2 ≤ z.1 ∧ z.1 ≤ i.1+i.2+1 ∧
    2*(i.1-i.2) ≤ z.2 ∧ z.2 ≤ 2*(i.1-i.2)+2) := by
  simp only [tile,start,rect,mem_insert,mem_singleton,Prod.ext_iff]
  omega

theorem tile_impact {z : Grid} (hi : z ∈ tile i) (hj : z ∈ tile j) : i=j ∨ Adj i j := by
  simp only [tile_coord] at hi hj
  rw [Prod.ext_iff];unfold Adj;omega

theorem joined_tiles (h : Adj i j) : ∃ z : Grid, tile i ∩ tile j = {z} := by
  refine ⟨(max (start i).1 (start j).1,max (start i).2 (start j).2),?_⟩
  ext w
  simp only [mem_inter,mem_singleton,tile_coord,Prod.ext_iff,start]
  unfold Adj at h;omega

theorem patch_single (i : Grid) : Plan (tile i) [atGrid i] := plan_I _ _

def admissible (C : Finset Grid) (v : Grid) :=
  ∃ i ∈ C, v=twice i ∨ ∃ j ∈ C, Adj i j ∧ v=i+j

structure Patch (C S : Finset Grid) (P : List Block) : Prop where
  plan : Plan S P
  includes : ∀ i ∈ C, atGrid (twice i) ∈ P
  control : ∀ a ∈ P, ∃ v, a=atGrid v ∧ admissible C v
  size : P.length+1=2*C.card

theorem admissible.mono (h : admissible C v) (sub : C ⊆ U) : admissible U v := by
  obtain ⟨i,mi,e⟩ := h
  refine ⟨_,sub mi,e.imp_right ?_⟩
  rintro ⟨j,mj,g⟩;exact ⟨_,sub mj,g⟩

theorem only_parent (h : Adj i j) (_mi : i ∈ C) (out : j ∉ C)
    (v0 : admissible C v) {z : Grid} (one : z ∈ tile v) (two : z ∈ tile (i+j)) :
    v=twice i := by
  have touch := tile_impact one two
  obtain ⟨p,mp,val⟩ := v0
  have ne : p.1 ≠ j.1 ∨ p.2 ≠ j.2 := by
    by_contra! bad;exact out ((Prod.ext bad.1 bad.2 : p=j) ▸ mp)
  simp only [twice,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Adj] at h ne touch val ⊢
  rcases val with val|⟨q,mq,l,eq⟩
  · omega
  have ne' : q.1 ≠ j.1 ∨ q.2 ≠ j.2 := by
    by_contra! bad;exact out ((Prod.ext bad.1 bad.2 : q=j) ▸ mq)
  omega

theorem misses_old (out : j ∉ C) (v0 : admissible C v) {z : Grid}
    (one : z ∈ tile v) (two : z ∈ tile (twice j)) : False := by
  have touch := tile_impact one two
  obtain ⟨p,mp,val⟩ := v0
  have ne : p.1 ≠ j.1 ∨ p.2 ≠ j.2 := by
    by_contra! bad;exact out ((Prod.ext bad.1 bad.2 : p=j) ▸ mp)
  simp only [twice,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Adj] at ne touch val
  rcases val with val|⟨q,mq,l,eq⟩
  · omega
  have ne' : q.1 ≠ j.1 ∨ q.2 ≠ j.2 := by
    by_contra! bad;exact out ((Prod.ext bad.1 bad.2 : q=j) ▸ mq)
  omega

theorem Patch.rectangles {S : Finset Grid} (h : Patch C S P) {v : Grid}
    (member : atGrid v ∈ P) : tile v ⊆ S := by
  obtain ⟨⟨A,p⟩,_⟩ := h.plan.packet
  intro z mz
  have hi : Switch.pt z ∈ (atGrid v).sites := by
    rw [show (atGrid v).sites=(tile v).image Switch.pt from I_sites ..]
    exact mem_image_of_mem _ mz
  obtain ⟨w,mw,e⟩ := mem_image.mp (p.tree.cover.member member hi)
  exact pt_inj e ▸ mw

theorem Patch.has_origin {S : Finset Grid} (h : Patch C S P) (z : Grid) (m : z ∈ S) :
    ∃ v, admissible C v ∧ z ∈ tile v := by
  obtain ⟨⟨A,p⟩,_⟩ := h.plan.packet
  obtain ⟨b,mb,hit⟩ := (p.tree.cover _).mp (mem_image_of_mem Switch.pt m)
  obtain ⟨v,rfl,e⟩ := h.control _ mb
  rw [show (atGrid v).sites=(tile v).image Switch.pt from I_sites ..] at hit
  obtain ⟨w,mw,eq⟩ := mem_image.mp hit
  exact ⟨_,e,pt_inj eq ▸ mw⟩

theorem Patch.step {S : Finset Grid} (h : Patch C S P)
    (mi : i ∈ C) (e : Adj i j) (out : j ∉ C) : ∃ T Q, Patch (insert j C) T Q := by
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
  refine ⟨_,_,(h.plan.join (patch_single _) joint).join (patch_single _) joint',?_,?_,?_⟩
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

theorem seed (i : Grid) : Patch {i} (tile (twice i)) [atGrid (twice i)] := by
  refine ⟨patch_single _,by simp,?_,by simp⟩
  intro a ha;obtain rfl := List.mem_singleton.mp ha
  exact ⟨_,rfl,_,mem_singleton_self i,.inl rfl⟩

theorem spanning (U : Finset Grid) (b : Grid) (hb : b ∈ U) :
    ∃ C : Finset Grid, ∃ S P, Patch C S P ∧ b ∈ C ∧ C ⊆ U ∧
      ∀ i ∈ C, ∀ j ∈ U, Adj i j → j ∈ C := by
  have grow (C : Finset Grid) (inc : C ⊆ U) (alive : b ∈ C) {S P} (m : Patch C S P) :
      ∃ R : Finset Grid, ∃ T Q, Patch R T Q ∧ b ∈ R ∧ R ⊆ U ∧
        ∀ i ∈ R, ∀ j ∈ U, Adj i j → j ∈ R := by
    induction h : U.card-C.card generalizing C S P with
    | zero =>
      have same := eq_of_subset_of_card_le inc (by omega)
      refine ⟨C,S,P,m,alive,inc,?_⟩
      exact fun _ _ _ mj _ => same.symm ▸ mj
    | succ n ih =>
      by_cases done : ∀ i ∈ C, ∀ j ∈ U, Adj i j → j ∈ C
      · exact ⟨_,_,_,m,alive,inc,done⟩
      push Not at done
      obtain ⟨i,mi,j,mj,e,no⟩ := done
      obtain ⟨T,Q,w⟩ := m.step mi e no
      exact ih _ (insert_subset mj inc) (mem_insert_of_mem alive) w
        (by rw [card_insert_of_notMem no];omega)
  exact grow _ (singleton_subset_iff.mpr hb) (mem_singleton_self _) (seed b)

end Oct.GridProof
#print axioms Oct.GridProof.spanning
